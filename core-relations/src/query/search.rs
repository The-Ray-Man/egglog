//! Answering a query without a plan when it has few matches or none.
//!
//! Seminaive evaluation runs one variant of a rule per atom, restricted to the
//! new rows of that atom, and most variants match nothing. A plan pays for its
//! headers, its indexes and its execution state before it finds that out, which
//! is far more than the few rows involved are worth. [`MatchSearch`] looks for the
//! matches directly, by backtracking over the column indexes of the tables. If it
//! gets through all of them within its budget, the query is answered: only the
//! action of the rule is left to run ([`RuleSetBuilder::add_matches`]).

use std::ops::ControlFlow;

use smallvec::SmallVec;

use super::RuleSetBuilder;
use crate::{
    action::QueryEntry,
    common::Value,
    free_join::{Database, HashColumnIndex, TableId, Variable, get_column_index_from_tableinfo},
    numeric_id::{DenseIdMap, NumericId},
    offsets::{OffsetRange, RowId, Subset, SubsetRef},
    table::SortedWritesTable,
    table_spec::{ColumnId, Constraint, Table},
};

#[cfg(test)]
mod tests;

/// How many rows a search visits before it gives up and leaves the query to its
/// plan. This affects time only, never which matches are found.
///
/// To find all matches, a search has to go through every partial match, and there can be
/// far more of them than the plan's join needs to look at. So a search may only
/// spend about what it can save. To assemble a plan and run it on a single row takes
/// 10 us, and to visit a row, with the index lookups that follow, 0.3 us. With this
/// limit a search in vain costs about as much as two plans, however large the tables
/// are, and it gets to the end for nearly all variants with few matches or none.
const ROW_BUDGET: usize = 64;

/// The column indexes searches have used, refreshed. Valid while no table changes.
#[derive(Default)]
pub(super) struct ColumnIndexes(DenseIdMap<TableId, SmallVec<[(ColumnId, HashColumnIndex); 2]>>);

impl ColumnIndexes {
    fn get(&mut self, db: &Database, table: TableId, col: ColumnId) -> HashColumnIndex {
        let indexes = self.0.get_or_insert(table, SmallVec::new);
        if let Some((_, index)) = indexes.iter().find(|(c, _)| *c == col) {
            return index.clone();
        }
        let index = get_column_index_from_tableinfo(&db.tables[table], col, &[]);
        indexes.push((col, index.clone()));
        index
    }
}

/// The atoms of a query and the variables they share, without a plan.
pub struct QueryShape {
    atoms: Vec<ShapeAtom>,
    /// Every variable of the query has an id below this.
    n_vars: usize,
}

struct ShapeAtom {
    table: TableId,
    vars: SmallVec<[(ColumnId, Variable); 6]>,
    /// An `EqConst` for every constant.
    constants: SmallVec<[Constraint; 2]>,
}

impl QueryShape {
    /// The query with these atoms, each with an entry for every column of its table.
    pub fn new(atoms: impl IntoIterator<Item = (TableId, Vec<QueryEntry>)>) -> Self {
        let mut n_vars = 0;
        let atoms = atoms
            .into_iter()
            .map(|(table, entries)| {
                let mut atom = ShapeAtom {
                    table,
                    vars: SmallVec::new(),
                    constants: SmallVec::new(),
                };
                for (i, entry) in entries.into_iter().enumerate() {
                    let col = ColumnId::from_usize(i);
                    match entry {
                        QueryEntry::Var(var) if var == Variable::placeholder() => {}
                        QueryEntry::Var(var) => {
                            n_vars = n_vars.max(var.index() + 1);
                            atom.vars.push((col, var));
                        }
                        QueryEntry::Const(val) => {
                            atom.constants.push(Constraint::EqConst { col, val });
                        }
                    }
                }
                atom
            })
            .collect();
        QueryShape { atoms, n_vars }
    }

    fn search(
        &self,
        db: &Database,
        indexes: &mut ColumnIndexes,
        extra: &[(usize, Constraint)],
        row_budget: usize,
    ) -> Search {
        let mut search = MatchSearch {
            db,
            indexes,
            atoms: SmallVec::new(),
            bindings: SmallVec::from_elem(None, self.n_vars),
            rows_left: row_budget,
            exact: true,
            matches: Matches::default(),
        };
        for (i, atom) in self.atoms.iter().enumerate() {
            let extra = extra.iter().filter(|(a, _)| *a == i).map(|(_, c)| c);
            if search.add_atom(atom, extra).is_none() {
                return Search::Empty;
            }
        }
        if search.complete(0).is_break() {
            Search::Unfinished
        } else if search.matches.n == 0 {
            Search::Empty
        } else if search.exact {
            Search::All(search.matches)
        } else {
            Search::Unfinished
        }
    }
}

/// What [`RuleSetBuilder::search`] found out about a query.
pub enum Search {
    /// It has no match.
    Empty,
    /// These are all its matches.
    All(Matches),
    /// Nothing for certain. The query needs a plan.
    Unfinished,
}

/// Matches of a [`QueryShape`], one for every choice of rows that agree.
#[derive(Default)]
pub struct Matches {
    pub(crate) n: usize,
    /// How many values there are for each match.
    pub(crate) n_vars: usize,
    /// For one match after the other, the value of every variable by its index, stale
    /// for a variable that no atom has.
    pub(crate) vals: Vec<Value>,
}

impl RuleSetBuilder<'_> {
    /// Whether the table of the atom of `query` at `position` may have a row that
    /// satisfies `constraint` and has the constants of the atom, each looked at on its
    /// own. `false` is exact.
    ///
    /// Cheaper than [`RuleSetBuilder::search`], for a constraint that many queries
    /// add: the rows with the last one on each table, and the values in their columns,
    /// are kept.
    pub fn may_have_row(
        &mut self,
        query: &QueryShape,
        position: usize,
        constraint: &Constraint,
    ) -> bool {
        let atom = &query.atoms[position];
        let info = &self.db.tables[atom.table];
        let new = self.last_row_check.get(atom.table);
        if new.is_none_or(|new| new.constraint != *constraint) {
            let range = info.table.fast_subset(constraint);
            let few = match (&range, info.table.as_any().is::<SortedWritesTable>()) {
                (Some(Subset::Dense(rows)), true) if rows.size() <= ROW_BUDGET => Some(*rows),
                _ => None,
            };
            let new = NewRows {
                constraint: constraint.clone(),
                empty: range.is_some_and(|rows| rows.size() == 0),
                few,
                values: SmallVec::new(),
            };
            self.last_row_check.insert(atom.table, new);
        }
        let new = self.last_row_check.get_mut(atom.table).unwrap();
        if new.empty {
            return false;
        }
        let Some(rows) = new.few else { return true };
        let table = info
            .table
            .as_any()
            .downcast_ref::<SortedWritesTable>()
            .unwrap();
        atom.constants.iter().all(|c| {
            let Constraint::EqConst { col, val } = c else {
                return true;
            };
            let known = new.values.iter().position(|(c, _)| c == col);
            let known = known.unwrap_or_else(|| {
                let mut vals: Vec<Value> = (rows.start.index()..rows.end.index())
                    .filter_map(|row| table.get_if(&[], RowId::from_usize(row)))
                    .map(|row| row[col.index()])
                    .collect();
                vals.sort_unstable();
                vals.dedup();
                new.values.push((*col, vals));
                new.values.len() - 1
            });
            new.values[known].1.binary_search(val).is_ok()
        })
    }

    /// Look for all choices of a row for each atom of `query` that agree with its
    /// constants and variables and satisfy the `extra` constraints on the atoms at
    /// those positions.
    ///
    /// The search has a budget, and it only looks at atoms over a
    /// [`SortedWritesTable`], whose rows it can read by id. So it may not finish.
    pub fn search(&mut self, query: &QueryShape, extra: &[(usize, Constraint)]) -> Search {
        query.search(self.db, &mut self.column_indexes, extra, ROW_BUDGET)
    }
}

/// The rows of a table that satisfy a constraint, for [`RuleSetBuilder::may_have_row`].
pub(super) struct NewRows {
    constraint: Constraint,
    empty: bool,
    /// Their range, if there are at most [`ROW_BUDGET`] and they can be read by id.
    /// The values of more rows would take longer to collect than a search may run.
    few: Option<OffsetRange>,
    /// The values in the columns asked for so far, sorted.
    values: SmallVec<[(ColumnId, Vec<Value>); 2]>,
}

struct MatchSearch<'a> {
    db: &'a Database,
    indexes: &'a mut ColumnIndexes,
    /// The atoms with a row chosen come first.
    atoms: SmallVec<[SearchAtom<'a>; 8]>,
    /// The values the chosen rows give the variables.
    bindings: SmallVec<[Option<Value>; 16]>,
    rows_left: usize,
    /// Whether the search looks at all atoms and constraints of the query. If not, it can
    /// find that there is no match, but not what the matches are.
    exact: bool,
    matches: Matches,
}

struct SearchAtom<'a> {
    atom: &'a ShapeAtom,
    table: &'a SortedWritesTable,
    /// The rows left by the constraints that the sort order of the table answers.
    range: OffsetRange,
}

/// Rows of the atom at a position in [`MatchSearch::atoms`] that include all that
/// agree with the bindings.
struct Candidates {
    atom: usize,
    size: usize,
    /// The rows with this value in the index, or all those in the atom's range.
    key: Option<(HashColumnIndex, Value)>,
}

/// Up to this many rows are compared with the constants of their atom directly,
/// which is cheaper than to find the rows with a constant in an index.
const FEW_ROWS: usize = 4;

impl<'a> MatchSearch<'a> {
    /// `None` if no row satisfies the constraints that the sort order answers.
    fn add_atom(
        &mut self,
        atom: &'a ShapeAtom,
        extra: impl Iterator<Item = &'a Constraint>,
    ) -> Option<()> {
        let table = &self.db.tables[atom.table].table;
        let Some(table) = table.as_any().downcast_ref::<SortedWritesTable>() else {
            // Its rows cannot be read by id. Without the atom there can only be more
            // matches, so leave it out unless a constraint has no rows at all.
            self.exact = false;
            let mut rows = extra.filter_map(|c| table.fast_subset(c));
            return rows.all(|rows| rows.size() != 0).then_some(());
        };
        let Subset::Dense(mut range) = table.all() else {
            unreachable!("all rows of a table are a range")
        };
        for c in &atom.constants {
            if let Some(Subset::Dense(rows)) = table.fast_subset(c) {
                range = intersect(range, rows)?;
            }
        }
        for c in extra {
            match table.fast_subset(c) {
                Some(Subset::Dense(rows)) => range = intersect(range, rows)?,
                _ => self.exact = false,
            }
        }
        if range.size() == 0 {
            return None;
        }
        self.atoms.push(SearchAtom { atom, table, range });
        Some(())
    }

    /// Make the rows of the atom at position `i` with `val` in column `col` the
    /// `best` candidates if there are fewer of them. `None` if there are none.
    fn consider(
        &mut self,
        best: &mut Option<Candidates>,
        i: usize,
        col: ColumnId,
        val: Value,
    ) -> Option<()> {
        let SearchAtom { atom, range, .. } = self.atoms[i];
        let index = self.indexes.get(self.db, atom.table, col);
        let rows = index.get().expect("index was just refreshed");
        let size = clip(rows.get_subset(&val)?, range)?.size();
        if best.as_ref().is_none_or(|best| size < best.size) {
            let key = Some((index, val));
            *best = Some(Candidates { atom: i, size, key });
        }
        Some(())
    }

    /// The fewest candidates found for one of the atoms from `chosen` on, or `None`
    /// if one of the atoms has no candidates.
    fn candidates(&mut self, chosen: usize) -> Option<Candidates> {
        let mut best = None;
        for i in chosen..self.atoms.len() {
            for &(col, var) in &self.atoms[i].atom.vars {
                if let Some(val) = self.bindings[var.index()] {
                    self.consider(&mut best, i, col, val)?;
                }
            }
        }
        if best.is_some() {
            return best;
        }
        // No atom joins with the chosen rows, so this one starts a new join.
        let size = |i: &usize| self.atoms[*i].range.size();
        let atom = (chosen..self.atoms.len()).min_by_key(size)?;
        let size = size(&atom);
        let key = None;
        best = Some(Candidates { atom, size, key });
        if size > FEW_ROWS {
            for i in chosen..self.atoms.len() {
                let SearchAtom { atom, table, .. } = self.atoms[i];
                for c in &atom.constants {
                    if let Constraint::EqConst { col, val } = c
                        && table.fast_subset(c).is_none()
                    {
                        self.consider(&mut best, i, *col, *val)?;
                    }
                }
            }
        }
        best
    }

    /// Record every choice of rows for the atoms from `chosen` on that agrees with the
    /// bindings. Breaks when the budget is used up.
    fn complete(&mut self, chosen: usize) -> ControlFlow<()> {
        if chosen == self.atoms.len() {
            self.matches.n += 1;
            self.matches.n_vars = self.bindings.len();
            let vals = self.bindings.iter().map(|v| v.unwrap_or(Value::stale()));
            self.matches.vals.extend(vals);
            return ControlFlow::Continue(());
        }
        let Some(Candidates { atom, key, .. }) = self.candidates(chosen) else {
            return ControlFlow::Continue(());
        };
        self.atoms.swap(chosen, atom);
        let range = self.atoms[chosen].range;
        let Some((index, val)) = key else {
            return self.try_rows(chosen, SubsetRef::Dense(range));
        };
        let index = index
            .get()
            .expect("index was refreshed when it was looked up");
        let rows = index.get_subset(&val).and_then(|rows| clip(rows, range));
        self.try_rows(chosen, rows.expect("candidates are not empty"))
    }

    /// [`Self::complete`] with each of `rows` for the atom `chosen`.
    fn try_rows(&mut self, chosen: usize, rows: SubsetRef<'_>) -> ControlFlow<()> {
        match rows {
            SubsetRef::Dense(rows) => (rows.start.index()..rows.end.index())
                .try_for_each(|row| self.try_row(chosen, RowId::from_usize(row))),
            SubsetRef::Sparse(rows) => rows.iter().try_for_each(|row| self.try_row(chosen, row)),
        }
    }

    fn try_row(&mut self, chosen: usize, row: RowId) -> ControlFlow<()> {
        if self.rows_left == 0 {
            return ControlFlow::Break(());
        }
        self.rows_left -= 1;
        let SearchAtom { atom, table, .. } = self.atoms[chosen];
        // Indexes and ranges can contain rows that are no longer live.
        let Some(vals) = table.get_if(&atom.constants, row) else {
            return ControlFlow::Continue(());
        };
        let mut bound: SmallVec<[Variable; 8]> = SmallVec::new();
        let agrees = atom.vars.iter().all(|&(col, var)| {
            let val = vals[col.index()];
            match self.bindings[var.index()] {
                Some(known) => known == val,
                None => {
                    self.bindings[var.index()] = Some(val);
                    bound.push(var);
                    true
                }
            }
        });
        let found = if agrees {
            self.complete(chosen + 1)
        } else {
            ControlFlow::Continue(())
        };
        for var in bound {
            self.bindings[var.index()] = None;
        }
        found
    }
}

/// The rows in both ranges, or `None` if there are none.
fn intersect(a: OffsetRange, b: OffsetRange) -> Option<OffsetRange> {
    let (start, end) = (a.start.max(b.start), a.end.min(b.end));
    (start < end).then(|| OffsetRange::new(start, end))
}

/// The part of `rows` in `range`, or `None` if it is empty.
fn clip(rows: SubsetRef<'_>, range: OffsetRange) -> Option<SubsetRef<'_>> {
    match rows {
        SubsetRef::Dense(rows) => intersect(rows, range).map(SubsetRef::Dense),
        SubsetRef::Sparse(rows) => {
            let start = rows.binary_search_by_id(range.start);
            let end = rows.binary_search_from(start, range.end);
            (start < end).then(|| SubsetRef::Sparse(rows.subslice(start, end)))
        }
    }
}
