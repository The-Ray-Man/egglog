use std::iter;

use egglog_reports::ReportLevel;
use rand::{Rng, SeedableRng, rngs::StdRng};

use super::{ColumnIndexes, QueryShape, ROW_BUDGET, Search};
use crate::{
    action::QueryEntry,
    common::Value,
    free_join::{AtomId, Database, TableId, Variable},
    numeric_id::NumericId,
    query::CachedPlan,
    table::{MergeFn, SortedWritesTable},
    table_shortcuts::v,
    table_spec::{ColumnId, Constraint},
    uf::DisplacedTable,
};

/// The timestamp column of the tables here, whose rows are `(key, key, value, ts)`.
const TS: ColumnId = ColumnId::new_const(3);

fn since(ts: usize) -> Constraint {
    Constraint::GeConst {
        col: TS,
        val: v(ts),
    }
}

fn before(ts: usize) -> Constraint {
    Constraint::LtConst {
        col: TS,
        val: v(ts),
    }
}

/// Adds a table whose rows take the value and timestamp written last.
fn add_table(db: &mut Database) -> TableId {
    let overwrite: Box<MergeFn> = Box::new(|_, _, new, out| {
        out.extend_from_slice(new);
        true
    });
    db.add_table(
        SortedWritesTable::new(2, 4, TS, vec![], overwrite),
        iter::empty(),
        iter::empty(),
    )
}

fn insert(db: &mut Database, table: TableId, rows: impl IntoIterator<Item = [usize; 4]>) {
    let mut buffer = db.new_buffer(table);
    for row in rows {
        buffer.stage_insert(&row.map(v));
    }
    drop(buffer);
    db.merge_all();
}

/// One column of an atom.
#[derive(Clone, Copy, Debug)]
enum Col {
    Var(usize),
    Const(usize),
    /// A variable of its own.
    Any,
}
use Col::{Any, Const, Var};

/// A query over some atoms, as a shape and as the plan of a rule.
struct Planned {
    shape: QueryShape,
    plan: CachedPlan,
    atoms: Vec<AtomId>,
    /// Where the rule puts the values of `Var(0)` to `Var(3)`, 0 for one it does not have.
    out: TableId,
}

impl Planned {
    fn new(db: &mut Database, atoms: &[(TableId, Vec<Col>)]) -> Self {
        let out = db.add_table(
            SortedWritesTable::new(4, 5, ColumnId::new(4), vec![], Box::new(|_, _, _, _| false)),
            iter::empty(),
            iter::empty(),
        );
        let has = |i| {
            let mut cols = atoms.iter().flat_map(|(_, cols)| cols);
            cols.any(|col| matches!(col, Var(j) if *j == i))
        };
        let has = [0, 1, 2, 3].map(has);
        let mut builder = db.new_rule_set();
        let mut query = builder.new_rule();
        let vars: Vec<Variable> = (0..8).map(|_| query.new_var()).collect();
        let atoms: Vec<(TableId, Vec<QueryEntry>)> = atoms
            .iter()
            .map(|(table, cols)| {
                let entries = cols.iter().map(|col| match col {
                    Var(i) => vars[*i].into(),
                    Const(c) => v(*c).into(),
                    Any => query.new_var().into(),
                });
                (*table, entries.collect())
            })
            .collect();
        let ids = atoms
            .iter()
            .map(|(table, entries)| query.add_atom(*table, entries, &[]).unwrap())
            .collect();
        let mut row = [QueryEntry::Const(v(0)); 5];
        for i in (0..4).filter(|i| has[*i]) {
            row[i] = vars[i].into();
        }
        let mut rule = query.build();
        rule.insert(out, &row).unwrap();
        let id = rule.build_with_description("query");
        Planned {
            shape: QueryShape::new(atoms),
            plan: builder.build().build_cached_plan(id),
            atoms: ids,
            out,
        }
    }

    /// How many matches the plan finds.
    fn matches(&self, db: &mut Database, extra: &[(usize, Constraint)]) -> usize {
        let extra: Vec<_> = extra
            .iter()
            .map(|(atom, c)| (self.atoms[*atom], c.clone()))
            .collect();
        let mut builder = db.new_rule_set();
        builder.add_rule_from_cached_plan(&self.plan, &extra);
        let rules = builder.build();
        db.run_rule_set(&rules, ReportLevel::TimeOnly, None)
            .num_matches("query")
    }

    fn search(&self, db: &Database, extra: &[(usize, Constraint)], row_budget: usize) -> Search {
        let indexes = &mut ColumnIndexes::default();
        self.shape.search(db, indexes, extra, row_budget)
    }

    fn may_match(&self, db: &Database, extra: &[(usize, Constraint)], row_budget: usize) -> bool {
        !matches!(self.search(db, extra, row_budget), Search::Empty)
    }

    /// The rows that the rule adds to its output, once run with the plan and once with the
    /// matches of a search, which has to finish.
    fn outputs(&self, db: &Database, extra: &[(usize, Constraint)]) -> [Vec<Vec<Value>>; 2] {
        let planned: Vec<_> = extra
            .iter()
            .map(|(atom, c)| (self.atoms[*atom], c.clone()))
            .collect();
        [false, true].map(|by_search| {
            let mut db = db.clone();
            // `matches` may have run the rule already.
            db.clear_table(self.out);
            let mut builder = db.new_rule_set();
            if by_search {
                match self.search(builder.db, extra, usize::MAX) {
                    Search::Empty => {}
                    Search::All(matches) => builder.add_matches(&self.plan, matches),
                    Search::Unfinished => panic!("a search without a limit gave up"),
                }
            } else {
                builder.add_rule_from_cached_plan(&self.plan, &planned);
            }
            let rules = builder.build();
            db.run_rule_set(&rules, ReportLevel::TimeOnly, None);
            let out = db.get_table(self.out);
            let rows = out.scan(out.all().as_ref());
            let mut rows: Vec<_> = rows.iter().map(|(_, row)| row.to_vec()).collect();
            rows.sort_unstable();
            rows
        })
    }
}

/// Random joins over tables with stale rows. Without a limit the search finds the same
/// matches as the plan, and with any limit it never rejects a query that has one.
#[test]
fn search_agrees_with_the_plan() {
    let mut rng = StdRng::seed_from_u64(11);
    let (mut empty, mut nonempty, mut gave_up) = (0, 0, 0);
    for _ in 0..300 {
        let mut db = Database::default();
        let tables: Vec<_> = (0..3).map(|_| add_table(&mut db)).collect();
        for ts in 0..4 {
            for &table in &tables {
                let rows: Vec<_> = (0..rng.random_range(0..6))
                    .map(|_| [0, 0, 0].map(|_: usize| rng.random_range(0..5usize)))
                    .map(|[a, b, c]| [a, b, c, ts])
                    .collect();
                let mut buffer = db.new_buffer(table);
                if rng.random_bool(0.5) {
                    buffer.stage_remove(&[v(rng.random_range(0..5)), v(rng.random_range(0..5))]);
                }
                drop(buffer);
                insert(&mut db, table, rows);
            }
        }
        for _ in 0..4 {
            let n_atoms = rng.random_range(1..5);
            let atoms: Vec<_> = (0..n_atoms)
                .map(|_| {
                    let mut cols: Vec<_> = (0..3)
                        .map(|_| match rng.random_range(0..10) {
                            0..2 => Const(rng.random_range(0..5)),
                            2 => Any,
                            _ => Var(rng.random_range(0..4)),
                        })
                        .collect();
                    // Timestamps can be constrained by the query as well.
                    cols.push(match rng.random_range(0..10) {
                        0 => Const(rng.random_range(0..4)),
                        1 => Var(rng.random_range(0..4)),
                        _ => Any,
                    });
                    (tables[rng.random_range(0..3)], cols)
                })
                .collect();
            let query = Planned::new(&mut db, &atoms);
            let mid = rng.random_range(0..5);
            // Every atom as the focus, with and without the earlier ones restricted
            // to old rows, and the query as it is.
            let mut variants = vec![vec![]];
            for focus in 0..n_atoms {
                let mut extra = vec![(focus, since(mid))];
                variants.push(extra.clone());
                extra.extend((0..focus).map(|atom| (atom, before(mid))));
                variants.push(extra);
            }
            for extra in variants {
                let expected = query.matches(&mut db, &extra) > 0;
                let found = query.may_match(&db, &extra, usize::MAX);
                assert_eq!(found, expected, "{atoms:?} {extra:?}");
                let [by_plan, by_search] = query.outputs(&db, &extra);
                assert_eq!(by_plan, by_search, "{atoms:?} {extra:?}");
                assert_eq!(by_plan.is_empty(), !expected);
                if let Some((focus, new)) = extra.first() {
                    let mut builder = db.new_rule_set();
                    let may = builder.may_have_row(&query.shape, *focus, new);
                    assert!(may || !expected, "{atoms:?} {extra:?}");
                }
                for budget in [0, 1, 3, 10] {
                    let may = query.may_match(&db, &extra, budget);
                    assert!(may || !expected, "{atoms:?} {extra:?} {budget}");
                    gave_up += usize::from(may && !expected);
                }
                *(if expected { &mut nonempty } else { &mut empty }) += 1;
            }
        }
    }
    assert!(empty > 500 && nonempty > 500 && gave_up > 500);
}

/// Each row of the first table joins with the second on one column but not on both.
/// The search rejects that while it can afford to visit the rows, and then leaves
/// it to the plan, which finds nothing either.
#[test]
fn large_empty_join_is_left_to_the_plan() {
    for (n, rejected) in [(ROW_BUDGET, true), (ROW_BUDGET + 1, false)] {
        let mut db = Database::default();
        let [left, right] = [0, 1].map(|_| add_table(&mut db));
        insert(&mut db, left, (0..n).map(|i| [i, 0, 0, 1]));
        insert(&mut db, right, (0..n).map(|i| [i, 1, 0, 1]));
        let query = Planned::new(
            &mut db,
            &[
                (left, vec![Var(0), Var(1), Any, Any]),
                (right, vec![Var(0), Any, Var(1), Any]),
                (right, vec![Var(0), Var(1), Any, Any]),
            ],
        );
        let extra = [(0, since(1))];
        assert_eq!(query.may_match(&db, &extra, ROW_BUDGET), !rejected);
        assert_eq!(query.matches(&mut db, &extra), 0);
    }
}

/// An atom over another kind of table is left out of the search, so that only the
/// other atoms can lead to a rejection.
#[test]
fn atoms_over_other_tables_do_not_reject() {
    let mut db = Database::default();
    let table = add_table(&mut db);
    let uf = db.add_table(DisplacedTable::default(), iter::empty(), iter::empty());
    insert(&mut db, table, [[7, 2, 3, 0]]);
    db.new_buffer(uf).stage_insert(&[v(7), v(1), v(0)]);
    db.merge_all();
    for (key, expected) in [(2, true), (3, false)] {
        let query = Planned::new(
            &mut db,
            &[
                (uf, vec![Var(0), Any, Any]),
                (table, vec![Var(0), Const(key), Any, Any]),
            ],
        );
        let new = |ts| {
            let (col, val) = (ColumnId::new(2), v(ts));
            [(0, Constraint::GeConst { col, val })]
        };
        // What it finds is no match, as an atom is missing.
        let found = query.search(&db, &new(0), ROW_BUDGET);
        assert!(!matches!(found, Search::All(_)));
        assert_eq!(query.may_match(&db, &new(0), ROW_BUDGET), expected);
        assert_eq!(query.matches(&mut db, &new(0)), usize::from(expected));
        assert!(!query.may_match(&db, &new(1), ROW_BUDGET));
    }
}
