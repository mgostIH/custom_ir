//! Standalone LRAT refutation checker (§4c.11).
//!
//! Independently verifies that a sequence of RUP additions, RAT additions (with
//! complete coverage of every active opposite-pivot clause via literal
//! occurrence lists), and exact clause-ID deletions derives the empty clause
//! from an externally supplied original CNF.
//!
//! Uses sparse `BTreeMap` clause storage keyed by 1-based `u32` IDs so sparse
//! valid IDs cannot trigger dense allocation blowups.
use std::collections::{BTreeMap, BTreeSet};

use crate::CheckerBudget;
use crate::error::{ErrorLocation, Result};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RatHint {
    pub clause_id: u32,
    pub hints: Vec<u32>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LratStep {
    AddRup {
        id: u32,
        clause: Vec<i32>,
        hints: Vec<u32>,
    },
    AddRat {
        id: u32,
        clause: Vec<i32>,
        pivot: i32,
        /// Optional RUP hints; if empty, RAT checks resolvents against `-pivot`.
        rup_hints: Vec<u32>,
        rat_hints: Vec<RatHint>,
    },
    Delete {
        ids: Vec<u32>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LratProof {
    pub num_vars: u32,
    pub steps: Vec<LratStep>,
}

fn lit_var(lit: i32, num_vars: u32, at: ErrorLocation) -> Result<usize> {
    if lit == 0 || lit == i32::MIN {
        return Err(at.malformed("zero or overflowing DIMACS literal"));
    }
    let var = lit.unsigned_abs();
    if var > num_vars {
        return Err(at.malformed("literal variable exceeds declared num_vars"));
    }
    Ok(var as usize)
}

fn lit_sign(lit: i32) -> i8 {
    if lit > 0 { 1 } else { -1 }
}

/// Active occurrence membership only. Distinct clause IDs survive equal
/// contents; repeated literals in one clause have just one membership.
#[derive(Default)]
pub(crate) struct Occurrences {
    entries: BTreeSet<(i32, u64)>,
    removed: usize,
}

impl Occurrences {
    pub(crate) fn insert(
        &mut self,
        lit: i32,
        id: u64,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        let n = self.entries.len();
        budget.charge(btree_height(n), at)?;
        let node = 11 * size_of::<(i32, u64)>() + 12 * size_of::<usize>() + 64;
        let bytes = if self.removed != 0 {
            self.removed -= 1;
            node * (btree_height(n) + 1)
        } else if n.is_multiple_of(5) {
            node
        } else {
            0
        };
        budget.account_bytes(bytes, at)?;
        self.entries.insert((lit, id));
        Ok(())
    }

    pub(crate) fn remove(
        &mut self,
        clause: &[i32],
        id: u64,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        budget.charge(
            clause
                .len()
                .saturating_mul(btree_height(self.entries.len())),
            at,
        )?;
        for &lit in clause {
            if self.entries.remove(&(lit, id)) {
                self.removed = self.removed.saturating_add(1);
            }
        }
        Ok(())
    }

    pub(crate) fn ids(&self, lit: i32) -> impl Iterator<Item = u64> + '_ {
        self.entries
            .range((lit, 0)..=(lit, u64::MAX))
            .map(|&(_, id)| id)
    }
}

/// Monotone partial assignment with O(|trail|) rollback.
pub(crate) struct Assignment {
    /// `0` = unassigned, `1` = positive lit true, `-1` = negative lit true.
    marks: Vec<i8>,
    trail: Vec<usize>,
}

impl Assignment {
    pub(crate) fn new(
        num_vars: u32,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<Self> {
        let len = (num_vars as usize)
            .checked_add(1)
            .ok_or_else(|| at.exceeded("variable count overflow"))?;
        let marks = budget.filled(len, 0, at)?;
        let trail = budget.reserve(num_vars as usize, at)?;
        Ok(Self { marks, trail })
    }

    /// Extension variables are bounded first. Grow geometrically, not once
    /// per new ID; assignments have no lifetime across RUP chains.
    pub(crate) fn ensure(
        &mut self,
        bound: u32,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<()> {
        if bound as usize >= self.marks.len() {
            let doubled = u32::try_from(self.marks.len())
                .unwrap_or(u32::MAX)
                .saturating_mul(2);
            *self = Self::new(
                bound.max(doubled.min(budget.limits.max_lrat_vars)),
                budget,
                at,
            )?;
        }
        Ok(())
    }

    pub(crate) fn clear(&mut self) {
        for var in self.trail.drain(..) {
            self.marks[var] = 0;
        }
    }

    pub(crate) fn truth(&self, lit: i32) -> i8 {
        self.marks[lit.unsigned_abs() as usize] * lit_sign(lit)
    }

    /// Assigns `lit = true`. Returns `true` if a contradiction occurred.
    pub(crate) fn assign_true(&mut self, lit: i32) -> bool {
        let var = lit.unsigned_abs() as usize;
        let want = lit_sign(lit);
        match self.marks[var] {
            0 => {
                self.marks[var] = want;
                self.trail.push(var);
                false
            }
            cur => cur != want,
        }
    }
}

struct ClauseEntry {
    lits: Vec<i32>,
    tautology: bool,
}

/// Conservative upper bound on a `std::collections::BTreeMap` node allocation
/// (CAPACITY = 11 keys/values + 12 child pointers + metadata).
const BTREEMAP_LEAF_BYTES: usize =
    11 * (size_of::<u32>() + size_of::<ClauseEntry>()) + 12 * size_of::<usize>() + 64;
fn btree_height(len: usize) -> usize {
    let mut h = 1usize;
    let mut cap = 11usize;
    while cap < len {
        cap = cap.saturating_mul(6);
        h = h.saturating_add(1);
    }
    h
}

/// Conservative upper bound on a `std::collections::BTreeSet` node allocation.
const BTREESET_LEAF_BYTES: usize = 11 * size_of::<u32>() + 12 * size_of::<usize>() + 64;

fn charge_db_insert(
    len: usize,
    pending_split_credits: &mut usize,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<()> {
    // Charge worst-case full-height cascading split + new root whenever a prior
    // deletion could have left adversarial full-leaf boundaries; otherwise charge
    // a full leaf every 5 inserts (total nodes in a B-tree of size N is <= 1 + N/5).
    let bytes = if *pending_split_credits > 0 {
        *pending_split_credits -= 1;
        btree_height(len)
            .saturating_add(1)
            .saturating_mul(BTREEMAP_LEAF_BYTES)
    } else if len.is_multiple_of(5) {
        BTREEMAP_LEAF_BYTES
    } else {
        size_of::<u32>() + size_of::<ClauseEntry>() + 16
    };
    budget.account_bytes(bytes, at)
}

fn charge_set_insert(len: usize, budget: &mut CheckerBudget, at: ErrorLocation) -> Result<()> {
    let bytes = if len.is_multiple_of(5) {
        BTREESET_LEAF_BYTES
    } else {
        size_of::<u32>() + 16
    };
    budget.account_bytes(bytes, at)
}

fn charge_sort(len: usize, budget: &mut CheckerBudget, at: ErrorLocation) -> Result<()> {
    let factor = usize::BITS as usize - len.max(1).leading_zeros() as usize;
    budget.charge(len.saturating_mul(factor).max(1), at)
}

/// Verifies `proof` derives the empty clause from `original_clauses`
/// (1-based IDs `1..=original_clauses.len()`).
pub fn verify_unsat(
    original_clauses: &[Vec<i32>],
    proof: &LratProof,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<()> {
    let limits = budget.limits;
    if proof.num_vars > limits.max_lrat_vars {
        return Err(at.exceeded("LRAT variable limit"));
    }
    budget.originals(original_clauses.len(), at)?;
    budget.steps(proof.steps.len(), at)?;
    let mut occ = Occurrences::default();
    let mut db: BTreeMap<u32, ClauseEntry> = BTreeMap::new();
    let mut pending_split_credits: usize = 0;
    let mut assign = Assignment::new(proof.num_vars, budget, at)?;
    let mut has_empty = false;
    let mut next_max_id =
        u32::try_from(original_clauses.len()).map_err(|_| at.exceeded("clause ID overflow"))?;
    let mut seen_rat: BTreeSet<u32> = BTreeSet::new();

    for (idx, clause) in original_clauses.iter().enumerate() {
        let id = u32::try_from(
            idx.checked_add(1)
                .ok_or_else(|| at.exceeded("clause ID overflow"))?,
        )
        .map_err(|_| at.exceeded("clause ID overflow"))?;
        charge_sort(clause.len(), budget, at)?;
        // Pre-charge conservative BTreeMap node allocation before inserting.
        charge_db_insert(db.len(), &mut pending_split_credits, budget, at)?;
        if clause.is_empty() {
            has_empty = true;
        }
        let mut owned = budget.reserve(clause.len(), at)?;
        for &lit in clause {
            let _ = lit_var(lit, proof.num_vars, at)?;
            owned.push(lit);
        }
        owned.sort_unstable();
        owned.dedup();
        assign.clear();
        let mut tautology = false;
        for &lit in &owned {
            if assign.assign_true(lit) {
                tautology = true;
                break;
            }
        }
        assign.clear();
        // Keep tautological originals in `db` for direct lookup, but omit from
        // `occ` so solvers skipping tautological originals remain accepted.
        if !tautology {
            for &lit in &owned {
                occ.insert(lit, u64::from(id), budget, at)?;
            }
        }
        db.insert(
            id,
            ClauseEntry {
                lits: owned,
                tautology,
            },
        );
    }

    if has_empty && proof.steps.is_empty() {
        return Ok(());
    }

    let normalize_added_clause = |clause: &[i32],
                                  assign: &mut Assignment,
                                  budget: &mut CheckerBudget|
     -> Result<(Vec<i32>, bool)> {
        budget.charge(clause.len().max(1), at)?;
        assign.clear();
        let mut dedup = budget.reserve(clause.len(), at)?;
        let mut tautology = false;
        for &lit in clause {
            let _ = lit_var(lit, proof.num_vars, at)?;
            match assign.truth(lit) {
                1 => {}
                -1 => {
                    tautology = true;
                    dedup.push(lit);
                }
                _ => {
                    let _ = assign.assign_true(lit);
                    dedup.push(lit);
                }
            }
        }
        assign.clear();
        Ok((dedup, tautology))
    };

    let check_rup = |negate_lits: &[i32],
                     hints: &[u32],
                     db: &BTreeMap<u32, ClauseEntry>,
                     assign: &mut Assignment,
                     budget: &mut CheckerBudget|
     -> Result<bool> {
        budget.hints(hints.len(), at)?;
        budget.charge(negate_lits.len(), at)?;
        assign.clear();
        let mut conflict = false;
        for &lit in negate_lits {
            if assign.assign_true(-lit) {
                conflict = true;
                break;
            }
        }
        if conflict {
            assign.clear();
            return Ok(true);
        }
        let mut iter = hints.iter();
        while let Some(&hid) = iter.next() {
            let Some(entry) = db.get(&hid) else {
                assign.clear();
                return Err(at.invalid("LRAT hint references unknown or deleted clause ID"));
            };
            budget.charge(entry.lits.len().max(1), at)?;
            let mut unit: Option<i32> = None;
            let mut multiple = false;
            let mut satisfied = false;
            for &lit in &entry.lits {
                match assign.truth(lit) {
                    1 => {
                        satisfied = true;
                        break;
                    }
                    -1 => {}
                    _ => match unit {
                        None => unit = Some(lit),
                        Some(prev) if prev == lit => {}
                        Some(_) => {
                            multiple = true;
                            break;
                        }
                    },
                }
            }
            if satisfied || multiple {
                assign.clear();
                return Err(at.invalid("LRAT hint clause is satisfied or not unit"));
            }
            match unit {
                None => {
                    conflict = true;
                    if iter.next().is_some() {
                        assign.clear();
                        return Err(at.invalid("trailing LRAT hint after conflict"));
                    }
                    break;
                }
                Some(u) => {
                    if assign.assign_true(u) {
                        conflict = true;
                        if iter.next().is_some() {
                            assign.clear();
                            return Err(at.invalid("trailing LRAT hint after conflict"));
                        }
                        break;
                    }
                }
            }
        }
        assign.clear();
        Ok(conflict)
    };

    let mut derived_empty = has_empty;
    let mut resolvent: Vec<i32> = Vec::new();
    for step in &proof.steps {
        match step {
            LratStep::AddRup { id, clause, hints } => {
                if *id <= next_max_id {
                    return Err(at.invalid("LRAT clause IDs must strictly increase"));
                }
                if db.len() >= limits.max_cnf_clauses {
                    return Err(at.exceeded("active CNF clause limit"));
                }
                let (dedup, tautology) = normalize_added_clause(clause, &mut assign, budget)?;
                if tautology {
                    if !hints.is_empty() {
                        return Err(at.invalid("trailing LRAT hint after tautological conflict"));
                    }
                } else if !check_rup(&dedup, hints, &db, &mut assign, budget)? {
                    return Err(at.invalid("RUP hint sequence does not reach contradiction"));
                }
                if dedup.is_empty() {
                    derived_empty = true;
                }
                insert_clause(
                    *id,
                    &dedup,
                    tautology,
                    &mut db,
                    &mut pending_split_credits,
                    &mut occ,
                    budget,
                    at,
                )?;
                next_max_id = *id;
            }
            LratStep::AddRat {
                id,
                clause,
                pivot,
                rup_hints,
                rat_hints,
            } => {
                if *id <= next_max_id {
                    return Err(at.invalid("LRAT clause IDs must strictly increase"));
                }
                if db.len() >= limits.max_cnf_clauses {
                    return Err(at.exceeded("active CNF clause limit"));
                }
                if clause.first() != Some(pivot) {
                    return Err(at.invalid("RAT pivot must be the first literal of the clause"));
                }
                let (dedup, tautology) = normalize_added_clause(clause, &mut assign, budget)?;
                if !rup_hints.is_empty() {
                    if !rat_hints.is_empty() {
                        return Err(at.invalid("RAT step cannot carry both RUP and RAT hints"));
                    }
                    if tautology {
                        return Err(at.invalid("trailing LRAT hint after tautological conflict"));
                    }
                    if !check_rup(&dedup, rup_hints, &db, &mut assign, budget)? {
                        return Err(at.invalid("RAT RUP fallback hints failed"));
                    }
                } else {
                    seen_rat.clear();
                    let neg_pivot = -*pivot;
                    let mut covered_nontaut = 0usize;
                    for rh in rat_hints {
                        let Some(entry) = db.get(&rh.clause_id) else {
                            return Err(at.invalid("RAT references unknown or deleted clause ID"));
                        };
                        if seen_rat.contains(&rh.clause_id) {
                            return Err(at.invalid("duplicate RAT resolvent clause ID"));
                        }
                        charge_set_insert(seen_rat.len(), budget, at)?;
                        seen_rat.insert(rh.clause_id);
                        budget.charge(clause.len().saturating_add(entry.lits.len()).max(1), at)?;
                        if !entry.lits.contains(&neg_pivot) {
                            return Err(at.invalid("RAT clause does not contain opposite pivot"));
                        }
                        if !entry.tautology {
                            covered_nontaut += 1;
                        }

                        // Always evaluate the actual resolvent `(clause \ {pivot}) U (entry \ {-pivot})`,
                        // even when `entry` itself contains complementary literals (e.g. `[p, -p, q]`).
                        resolvent.clear();
                        assign.clear();
                        let mut res_tautology = false;
                        for &lit in dedup.iter().skip(1) {
                            if assign.assign_true(lit) {
                                res_tautology = true;
                                break;
                            }
                            budget.push(&mut resolvent, lit, at)?;
                        }
                        if !res_tautology {
                            for &lit in &entry.lits {
                                if lit == neg_pivot {
                                    continue;
                                }
                                match assign.truth(lit) {
                                    1 => {}
                                    -1 => {
                                        res_tautology = true;
                                        break;
                                    }
                                    _ => {
                                        let _ = assign.assign_true(lit);
                                        budget.push(&mut resolvent, lit, at)?;
                                    }
                                }
                            }
                        }
                        assign.clear();
                        if res_tautology {
                            if !rh.hints.is_empty() {
                                return Err(
                                    at.invalid("tautological RAT resolvent must have empty hints")
                                );
                            }
                        } else if !check_rup(&resolvent, &rh.hints, &db, &mut assign, budget)? {
                            return Err(
                                at.invalid("RAT resolvent hints do not reach contradiction")
                            );
                        }
                    }

                    let mut required_active = 0usize;
                    for cid in occ.ids(neg_pivot) {
                        budget.occurrences(1, at)?;
                        if !seen_rat.contains(&(cid as u32)) {
                            return Err(at.invalid("RAT omits required opposite-pivot clause"));
                        }
                        required_active += 1;
                    }
                    if covered_nontaut != required_active {
                        return Err(at.invalid("RAT coverage count mismatch"));
                    }
                }
                insert_clause(
                    *id,
                    &dedup,
                    tautology,
                    &mut db,
                    &mut pending_split_credits,
                    &mut occ,
                    budget,
                    at,
                )?;
                next_max_id = *id;
            }
            LratStep::Delete { ids } => {
                budget.charge(ids.len().max(1), at)?;
                for &did in ids {
                    let removed = db.remove(&did).ok_or_else(|| {
                        at.invalid("LRAT deletion references unknown or deleted clause ID")
                    })?;
                    if !removed.tautology {
                        occ.remove(&removed.lits, u64::from(did), budget, at)?;
                    }
                    pending_split_credits = pending_split_credits.saturating_add(1);
                }
            }
        }
    }

    if !derived_empty {
        return Err(at.invalid("LRAT proof did not derive the empty clause"));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn insert_clause(
    id: u32,
    clause: &[i32],
    tautology: bool,
    db: &mut BTreeMap<u32, ClauseEntry>,
    pending_split_credits: &mut usize,
    occ: &mut Occurrences,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<()> {
    charge_db_insert(db.len(), pending_split_credits, budget, at)?;
    let mut owned = budget.reserve(clause.len(), at)?;
    owned.extend_from_slice(clause);
    if !tautology {
        for &lit in &owned {
            occ.insert(lit, u64::from(id), budget, at)?;
        }
    }
    db.insert(
        id,
        ClauseEntry {
            lits: owned,
            tautology,
        },
    );
    Ok(())
}
