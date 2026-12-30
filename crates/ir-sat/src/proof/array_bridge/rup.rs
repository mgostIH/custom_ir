//! Compact RUP-only production for large symbolic VCs. The generic elaborator
//! emits every propagated unit on every addition. A 64-bit layout VC alone
//! can exceed 16 million such hints. Keep the root trail across additions,
//! slice each implication graph back from its conflict and finally retain
//! only additions in the cone of the empty clause. No verifier extension:
//! these are ordinary SLR1 chains against the exact, unsimplified DIMACS.
use super::{CanonicalCnf, ElaborationLimits, Error, ProofQuery};
use sat_cdcl::{Config, ProofFormat, Solver};
use sat_smt::proof::{LratArtifact, LratStep};
use sat_types::{Lit, Model, Status};
use std::{
    io::{self, Write},
    sync::{Arc, Mutex},
};

type Result<T> = std::result::Result<T, Error>;
const NONE: usize = usize::MAX;
fn failure(what: impl std::fmt::Debug) -> Error {
    Error::Unsupported(format!("canonical RUP: {what:?}"))
}
struct Capture(Arc<Mutex<Vec<u8>>>, usize);
impl Write for Capture {
    fn write(&mut self, src: &[u8]) -> io::Result<usize> {
        let mut dst = self
            .0
            .lock()
            .map_err(|_| io::Error::other("proof capture"))?;
        if src.len() > self.1 - dst.len() {
            return Err(io::ErrorKind::FileTooLarge.into());
        }
        dst.extend_from_slice(src);
        Ok(src.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub(super) enum Outcome {
    Sat(Model),
    Unsat(Vec<u8>),
}
pub(super) fn prove(query: &ProofQuery, limits: ElaborationLimits) -> Result<Outcome> {
    let canonical = query.canonical_cnf().map_err(failure)?;
    let cnf = canonical.cnf();
    if cnf.num_vars() as usize > limits.max_variables
        || cnf.num_clauses() > limits.max_clauses
        || cnf.num_lits() > limits.max_active_occurrences
    {
        return Err(failure("original size"));
    }
    let bytes = Arc::new(Mutex::new(Vec::new()));
    let mut solver = Solver::new(Config {
        factor: false,
        ..Config::default()
    });
    solver.set_tick_limit(Some(query.profile().max_proof_ticks));
    solver.set_proof(
        Box::new(Capture(bytes.clone(), limits.max_input_bytes)),
        ProofFormat::Binary,
    );
    let mut solver = solver.load_cnf_bounded(cnf).map_err(failure)?;
    let status = solver.solve();
    solver.finish_proof().map_err(failure)?;
    match status {
        Status::Sat => {
            let model = solver.model().ok_or(Error::InvalidTerm)?;
            sat_types::check_model(cnf, &model).map_err(failure)?;
            return Ok(Outcome::Sat(model));
        }
        Status::Unknown => return Err(failure("proof tick limit")),
        Status::Unsat => (),
    }
    drop(solver);
    let bytes = Arc::into_inner(bytes)
        .ok_or(Error::InvalidTerm)?
        .into_inner()
        .map_err(failure)?;
    let mut db = Database::new(&canonical, limits);
    db.elaborate(&canonical, &bytes)?;
    Ok(Outcome::Unsat(db.finish(&canonical)?))
}

struct Database {
    clauses: Vec<Vec<Lit>>,
    reasons: Vec<Vec<usize>>,
    occurrences: Vec<Vec<usize>>,
    trail: Vec<Lit>,
    value: Vec<Option<Lit>>,
    position: Vec<usize>,
    cause: Vec<usize>,
    marked: Vec<bool>,
    budget: ElaborationLimits,
}
impl Database {
    fn new(c: &CanonicalCnf, budget: ElaborationLimits) -> Self {
        let n = c.cnf().num_vars() as usize;
        Self {
            clauses: Vec::with_capacity(c.cnf().num_clauses()),
            reasons: vec![],
            occurrences: vec![vec![]; 2 * n],
            trail: vec![],
            value: vec![None; n],
            position: vec![0; n],
            cause: vec![NONE; n],
            marked: vec![false; n],
            budget,
        }
    }
    fn assign(&mut self, lit: Lit, reason: usize) {
        let i = lit.var().index();
        self.value[i] = Some(lit);
        self.position[i] = self.trail.len();
        self.cause[i] = reason;
        self.trail.push(lit);
    }
    /// The first two entries are the current watches. They need no undo
    /// when rolling back assumptions: removing assignments only makes more
    /// literals free. Clause permutations do not affect a RUP antecedent.
    fn propagate(&mut self, mut head: usize) -> Result<Option<usize>> {
        while let Some(&v) = self.trail.get(head) {
            head += 1;
            let lost = !v;
            let key = lost.code();
            let mut j = 0;
            while j < self.occurrences[key].len() {
                let id = self.occurrences[key][j];
                let c = &mut self.clauses[id];
                if c[0] == lost {
                    c.swap(0, 1)
                }
                let other = c[0];
                if self.value[other.var().index()] == Some(other) {
                    j += 1;
                    continue;
                }
                self.budget.max_literal_visits = self
                    .budget
                    .max_literal_visits
                    .checked_sub(c.len())
                    .ok_or_else(|| failure(("watched literals", self.reasons.len(), id)))?;
                if let Some(i) = c[2..]
                    .iter()
                    .position(|&p| self.value[p.var().index()] != Some(!p))
                {
                    c.swap(1, i + 2);
                    self.occurrences[key].swap_remove(j);
                    self.occurrences[c[1].code()].push(id);
                    continue;
                }
                if self.value[other.var().index()].is_some() {
                    return Ok(Some(id));
                }
                self.assign(other, id);
                j += 1;
            }
        }
        Ok(None)
    }
    /// A reason appears after the reasons for all its false literals.
    /// Assumptions (including root assignments repeated by the clause) are
    /// already on the checker's trail, so *never* emit reasons for those.
    fn chain(&mut self, conflict: usize, clause: &[Lit]) -> Result<Vec<usize>> {
        for lit in clause {
            self.marked[lit.var().index()] = true
        }
        let mut pending = vec![conflict];
        let mut positions = vec![];
        while let Some(id) = pending.pop() {
            for p in &self.clauses[id] {
                let i = p.var().index();
                if self.marked[i] {
                    continue;
                }
                if self.cause[i] == NONE {
                    return Err(failure("missing propagation reason"));
                }
                self.marked[i] = true;
                positions.push(self.position[i]);
                pending.push(self.cause[i]);
            }
        }
        positions.sort_unstable();
        for entry in &mut positions {
            let i = self.trail[*entry].var().index();
            self.marked[i] = false;
            *entry = self.cause[i];
        }
        for p in clause {
            self.marked[p.var().index()] = false
        }
        positions.push(conflict);
        self.budget.max_emitted_hints = self
            .budget
            .max_emitted_hints
            .checked_sub(positions.len())
            .ok_or_else(|| failure("untrimmed hint count"))?;
        Ok(positions)
    }
    fn insert(&mut self, clause: Vec<Lit>) -> Result<Option<usize>> {
        let id = self.clauses.len();
        if id >= self.budget.max_clauses {
            return Err(failure("clauses"));
        }
        self.budget.max_active_occurrences = self
            .budget
            .max_active_occurrences
            .checked_sub(clause.len())
            .ok_or_else(|| failure("occurrences"))?;
        self.clauses.push(clause);
        let c = &mut self.clauses[id];
        let mut free = 0;
        for i in 0..c.len() {
            let p = c[i];
            if self.value[p.var().index()] == Some(p) {
                return Ok(None);
            }
            if self.value[p.var().index()].is_none() && (free == 0 || c[0] != p) {
                c.swap(i, free);
                free += 1;
                if free == 2 {
                    self.occurrences[c[0].code()].push(id);
                    self.occurrences[c[1].code()].push(id);
                    return Ok(None);
                }
            }
        }
        if free == 0 {
            return Ok(Some(id));
        }
        let lit = c[0];
        let root = self.trail.len();
        self.assign(lit, id);
        self.propagate(root)
    }
    fn learned(&mut self, clause: Vec<Lit>) -> Result<Option<usize>> {
        let root = self.trail.len();
        let mut satisfied = false;
        for &p in &clause {
            match self.value[p.var().index()] {
                Some(v) if v == p => {
                    satisfied = true;
                    break;
                }
                Some(_) => (),
                None => self.assign(!p, NONE),
            }
        }
        if !satisfied {
            let id = self
                .propagate(root)?
                .ok_or_else(|| failure(("non-RUP addition", self.clauses.len())))?;
            let hints = self.chain(id, &clause)?;
            self.reasons.push(hints);
        }
        for lit in self.trail.drain(root..) {
            self.value[lit.var().index()] = None;
        }
        if satisfied {
            return Ok(None);
        }
        self.insert(clause)
    }
    fn close(&mut self, conflict: usize) -> Result<()> {
        let hints = self.chain(conflict, &[])?;
        self.reasons.push(hints);
        self.clauses.push(vec![]);
        Ok(())
    }
    fn elaborate(&mut self, c: &CanonicalCnf, mut bytes: &[u8]) -> Result<()> {
        let n = c.cnf().num_clauses();
        for clause in c.cnf().clauses() {
            if let Some(conflict) = self.insert(clause.to_vec())? {
                self.clauses.resize_with(n, Vec::new);
                return self.close(conflict);
            }
        }
        while let Some((&tag, rest)) = bytes.split_first() {
            if !matches!(tag, b'a' | b'd') {
                return Err(failure("binary DRAT tag"));
            }
            bytes = rest;
            let mut clause = vec![];
            while let Some(lit) = decode(&mut bytes)? {
                if lit.var().index() >= self.value.len() {
                    return Err(failure("extension in RUP-only proof"));
                }
                if tag == b'a' {
                    clause.push(lit)
                }
            }
            // RUP is monotone. Keeping old clauses creates no new premise and
            // avoids renumbering duplicate clauses across deletions.
            if tag == b'a'
                && let Some(conflict) = self.learned(clause)?
            {
                return self.close(conflict);
            }
        }
        Err(failure("no conflict"))
    }
    fn finish(mut self, c: &CanonicalCnf) -> Result<Vec<u8>> {
        let n = c.cnf().num_clauses();
        let mut needed = vec![false; self.reasons.len()];
        *needed.last_mut().ok_or(Error::InvalidTerm)? = true;
        for i in (0..needed.len()).rev() {
            if needed[i] {
                for &id in &self.reasons[i] {
                    if id >= n {
                        needed[id - n] = true
                    }
                }
            }
        }
        let mut ids = vec![0; needed.len()];
        let mut steps = vec![];
        for (i, hints) in self.reasons.into_iter().enumerate() {
            if !needed[i] {
                continue;
            }
            let id = (n + steps.len() + 1) as u64;
            ids[i] = id;
            let hints = hints
                .into_iter()
                .map(|j| if j < n { j as u64 + 1 } else { ids[j - n] })
                .collect();
            steps.push(LratStep::Rup {
                id,
                clause: std::mem::take(&mut self.clauses[n + i]),
                hints,
            });
        }
        // Serialization charges the final cone separately from search.
        let limits = ElaborationLimits {
            max_emitted_hints: self.budget.max_output_bytes / 8,
            ..self.budget
        };
        LratArtifact {
            original: c.original(),
            steps,
        }
        .to_bytes(limits)
        .map_err(failure)
    }
}
fn decode(bytes: &mut &[u8]) -> Result<Option<Lit>> {
    let mut code = 0u32;
    for shift in (0..=28).step_by(7) {
        let (&b, rest) = bytes
            .split_first()
            .ok_or_else(|| failure("truncated binary DRAT"))?;
        *bytes = rest;
        if b == 0 && shift == 0 {
            return Ok(None);
        }
        if b == 0 || (shift == 28 && b > 15) {
            return Err(failure("invalid DRAT literal"));
        }
        code |= u32::from(b & 127) << shift;
        if b & 128 == 0 {
            return code
                .checked_sub(2)
                .map(Lit::from_code)
                .map(Some)
                .ok_or(Error::InvalidTerm);
        }
    }
    Err(failure("oversize DRAT literal"))
}
