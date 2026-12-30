//! Strict SLR1, distinct from the legacy sparse-ID LRAT profile. Read hints
//! directly from the packet. Only active clauses and propagation scratch live
//! across steps; the regenerated original clauses are borrowed, not copied.
use crate::CheckerBudget;
use crate::circuit::CanonicalCnf;
use crate::error::{ErrorLocation, Result, Section};
use crate::lrat::{Assignment, Occurrences};
use crate::sha256::Sha256;
use std::borrow::Cow;
use std::io::Write;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LratProfile {
    RupOnly,
    RupRat,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Verified {
    pub original_num_vars: u32,
    /// Greatest variable in an addition (zero when all additions are empty).
    pub proof_max_var: u32,
}

/// The exact DIMACS image includes the original order, duplicate literals,
/// duplicate clauses and tautologies. No preprocessing or renumbering.
pub(crate) fn identity(
    cnf: &CanonicalCnf,
    b: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<[u8; 32]> {
    let mut sha = Sha256::new();
    let failed = |_| at.malformed("DIMACS identity encoding");
    writeln!(sha, "p cnf {} {}", cnf.num_vars, cnf.clauses.len()).map_err(failed)?;
    for clause in &cnf.clauses {
        b.charge(clause.len(), at)?;
        for &lit in clause {
            if lit == 0 || lit == i32::MIN || lit.unsigned_abs() > cnf.num_vars {
                return Err(at.malformed("invalid original literal"));
            }
            write!(sha, "{lit} ").map_err(failed)?;
        }
        sha.write_all(b"0\n").map_err(failed)?;
    }
    Ok(sha.finish())
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: ErrorLocation,
}

fn index(id: u64, at: ErrorLocation) -> Result<usize> {
    usize::try_from(id)
        .ok()
        .and_then(|i| i.checked_sub(1))
        .ok_or_else(|| at.invalid("invalid SLR1 clause ID"))
}

type Clause<'a> = Option<Cow<'a, [i32]>>;
fn active<'a>(db: &'a [Clause<'_>], id: u64, at: ErrorLocation) -> Result<&'a [i32]> {
    db.get(index(id, at)?)
        .and_then(Option::as_deref)
        .ok_or_else(|| at.invalid("inactive SLR1 clause"))
}

impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N]> {
        let (data, tail) = self
            .bytes
            .split_first_chunk()
            .ok_or_else(|| self.at.malformed("truncated SLR1"))?;
        self.bytes = tail;
        Ok(*data)
    }
    fn id(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take()?))
    }
    fn count(&mut self, size: usize) -> Result<usize> {
        let n =
            usize::try_from(self.id()?).map_err(|_| self.at.malformed("SLR1 length overflow"))?;
        if n > self.bytes.len() / size {
            return Err(self.at.malformed("impossible SLR1 length"));
        }
        Ok(n)
    }

    fn rup(
        &mut self,
        db: &[Clause<'_>],
        a: &mut Assignment,
        lits: impl Iterator<Item = i32>,
        b: &mut CheckerBudget,
    ) -> Result<()> {
        let n = self.count(8)?;
        b.hints(n, self.at)?;
        a.clear();
        let mut conflict = false;
        for lit in lits {
            b.charge(1, self.at)?;
            if a.assign_true(-lit) {
                conflict = true;
                break;
            }
        }
        for _ in 0..n {
            if conflict {
                return Err(self.at.invalid("hint after SLR1 conflict"));
            }
            let clause = active(db, self.id()?, self.at)?;
            b.charge(clause.len(), self.at)?;
            let mut unit = None;
            for &lit in clause {
                match a.truth(lit) {
                    -1 => (),
                    0 if unit.is_none_or(|u| u == lit) => unit = Some(lit),
                    _ => return Err(self.at.invalid("satisfied or non-unit SLR1 hint")),
                }
            }
            conflict = unit.is_none_or(|lit| a.assign_true(lit));
        }
        if !conflict {
            return Err(self.at.invalid("SLR1 chain lacks conflict"));
        }
        Ok(())
    }
}

/// Replay a standalone chunk against the caller's original CNF. Reuse the
/// same budget across all chunks of a theorem, including failed attempts.
pub fn verify(
    cnf: &CanonicalCnf,
    bytes: &[u8],
    profile: LratProfile,
    budget: &mut CheckerBudget,
) -> Result<Verified> {
    let at = ErrorLocation::new(Section::Proofs);
    budget.input(bytes.len(), at)?;
    replay(cnf, bytes, profile, budget, at)
}

pub(crate) fn replay(
    cnf: &CanonicalCnf,
    bytes: &[u8],
    profile: LratProfile,
    b: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<Verified> {
    let mut r = Reader { bytes, at };
    if r.take()? != *b"SLR1" {
        return Err(at.malformed("SLR1 magic"));
    }
    let digest = r.take::<32>()?;
    let original_num_vars = u32::from_le_bytes(r.take()?);
    let mut last_id = r.id()?;
    if original_num_vars != cnf.num_vars
        || usize::try_from(last_id) != Ok(cnf.clauses.len())
        || original_num_vars > i32::MAX as u32
    {
        return Err(at.invalid("SLR1 original CNF bounds"));
    }
    if original_num_vars > b.limits.max_lrat_vars || original_num_vars > b.limits.max_circuit_vars {
        return Err(at.exceeded("original variable limit"));
    }
    b.originals(cnf.clauses.len(), at)?;
    if digest != identity(cnf, b, at)? {
        return Err(at.invalid("SLR1 original DIMACS digest"));
    }
    let mut occ = (profile == LratProfile::RupRat).then(Occurrences::default);
    let mut db: Vec<Clause<'_>> = b.reserve(cnf.clauses.len(), at)?;
    for (i, clause) in cnf.clauses.iter().enumerate() {
        if let Some(occ) = &mut occ {
            let id = u64::try_from(i + 1).map_err(|_| at.exceeded("SLR1 clause ID"))?;
            for &lit in clause {
                occ.insert(lit, id, b, at)?;
            }
        }
        db.push(Some(Cow::Borrowed(clause)));
    }
    let mut live = db.len();
    let mut proof_max_var = 0;
    let mut a = Assignment::new(original_num_vars, b, at)?;
    while !r.bytes.is_empty() {
        b.steps(1, at)?;
        let [tag] = r.take()?;
        if tag == 2 && profile == LratProfile::RupOnly {
            return Err(at.invalid("RAT disabled by SLR1 profile"));
        }
        let id = r.id()?;
        if tag == 0 {
            let clause = db
                .get_mut(index(id, at)?)
                .and_then(Option::take)
                .ok_or_else(|| at.invalid("SLR1 deletion of inactive clause"))?;
            if let Some(occ) = &mut occ {
                occ.remove(&clause, id, b, at)?;
            }
            live -= 1;
            continue;
        }
        if !matches!(tag, 1 | 2) {
            return Err(at.malformed("SLR1 step tag"));
        }
        last_id = last_id
            .checked_add(1)
            .ok_or_else(|| at.exceeded("SLR1 clause ID overflow"))?;
        if id != last_id {
            return Err(at.invalid("nonconsecutive SLR1 ID"));
        }
        if live >= b.limits.max_cnf_clauses {
            return Err(at.exceeded("active CNF clause limit"));
        }
        let n = r.count(4)?;
        b.charge(n, at)?;
        let mut clause = b.reserve(n, at)?;
        for _ in 0..n {
            let lit = i32::from_le_bytes(r.take()?);
            if lit == 0 || lit == i32::MIN {
                return Err(at.malformed("invalid SLR1 literal"));
            }
            proof_max_var = proof_max_var.max(lit.unsigned_abs());
            if proof_max_var > b.limits.max_lrat_vars {
                return Err(at.exceeded("proof variable limit"));
            }
            clause.push(lit);
        }
        a.ensure(proof_max_var, b, at)?;
        if tag == 1 {
            r.rup(&db, &mut a, clause.iter().copied(), b)?;
            if clause.is_empty() {
                if !r.bytes.is_empty() {
                    return Err(at.malformed("data after empty SLR1 RUP"));
                }
                return Ok(Verified {
                    original_num_vars,
                    proof_max_var,
                });
            }
        } else {
            let &pivot = clause
                .first()
                .ok_or_else(|| at.invalid("empty RAT clause"))?;
            let blocks = r.count(16)?;
            b.occurrences(blocks, at)?;
            let mut expected = occ.as_ref().expect("RAT enabled").ids(-pivot);
            for _ in 0..blocks {
                let other = r.id()?;
                if expected.next() != Some(other) {
                    return Err(at.invalid("incorrect SLR1 RAT order or coverage"));
                }
                let opposite = active(&db, other, at)?;
                b.charge(clause.len().saturating_add(opposite.len()), at)?;
                let resolvent = clause
                    .iter()
                    .copied()
                    .filter(|&x| x != pivot)
                    .chain(opposite.iter().copied().filter(|&x| x != -pivot));
                r.rup(&db, &mut a, resolvent, b)?;
            }
            if expected.next().is_some() {
                return Err(at.invalid("missing SLR1 RAT block"));
            }
        }
        if let Some(occ) = &mut occ {
            for &lit in &clause {
                occ.insert(lit, id, b, at)?;
            }
        }
        b.push(&mut db, Some(Cow::Owned(clause)), at)?;
        live += 1;
    }
    Err(at.invalid("missing terminal empty SLR1 RUP"))
}
