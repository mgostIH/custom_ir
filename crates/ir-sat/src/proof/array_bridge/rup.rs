//! Compact RUP-only production for large symbolic VCs. The generic elaborator
//! emits every propagated unit on every addition. A 64-bit layout VC alone
//! can exceed 16 million such hints. Keep the root trail across additions,
//! slice each implication graph back from its conflict and finally retain
//! only additions in the cone of the empty clause. No verifier extension:
//! these are ordinary SLR1 chains against the exact, unsimplified DIMACS.
use super::{ElaborationLimits, Error, ProofQuery};
use sat_cdcl::{Config, ProofFormat, Solver};
use sat_smt::proof::{LratArtifact, LratStep};
use sat_types::{Cnf, Lit, Model, Status};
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
    let ticks = canonical.remaining_ticks();
    if ticks == 0 {
        return Err(failure("proof tick limit"));
    }
    let remaining_bytes = canonical.remaining_bytes();
    let capture_limit = remaining_bytes.min(limits.max_input_bytes);
    let bytes = Arc::new(Mutex::new(Vec::new()));
    let mut solver = Solver::new(Config {
        factor: false,
        ..Config::default()
    });
    solver.set_tick_limit(Some(ticks));
    solver.set_proof(
        Box::new(Capture(bytes.clone(), capture_limit)),
        ProofFormat::Binary,
    );
    let mut solver = solver.load_cnf_bounded(cnf).map_err(failure)?;
    let status = solver.solve();
    solver.finish_proof().map_err(failure)?;
    if status == Status::Unknown || solver.stats().work_ticks() > ticks {
        return Err(failure("proof tick limit"));
    }
    match status {
        Status::Sat => {
            let model = solver.model().ok_or(Error::InvalidTerm)?;
            sat_types::check_model(cnf, &model).map_err(failure)?;
            return Ok(Outcome::Sat(model));
        }
        Status::Unknown => unreachable!("handled above"),
        Status::Unsat => (),
    }
    drop(solver);
    let bytes = Arc::into_inner(bytes)
        .ok_or(Error::InvalidTerm)?
        .into_inner()
        .map_err(failure)?;
    let max_output_bytes = remaining_bytes
        .checked_sub(bytes.len())
        .ok_or_else(|| failure("evidence bytes"))?
        .min(limits.max_output_bytes);
    let mut db = Database::new(cnf, limits);
    db.elaborate(cnf, &bytes)?;
    // Serialize the final cone under the remaining aggregate byte budget and
    // the original structural limits (not the depleted search counters).
    let proof = LratArtifact {
        original: canonical.original(),
        steps: db.finish(cnf.num_clauses())?,
    };
    let out_limits = ElaborationLimits {
        max_output_bytes,
        ..limits
    };
    Ok(Outcome::Unsat(proof.to_bytes(out_limits).map_err(failure)?))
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
    fn new(c: &Cnf, budget: ElaborationLimits) -> Self {
        let n = c.num_vars() as usize;
        Self {
            clauses: Vec::with_capacity(c.num_clauses()),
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
    fn visit(&mut self, count: usize) -> Result<()> {
        self.budget.max_literal_visits = self
            .budget
            .max_literal_visits
            .checked_sub(count)
            .ok_or_else(|| failure("literal visits"))?;
        Ok(())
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
        let root = head;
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
                let satisfied = self.value[other.var().index()] == Some(other);
                self.budget.max_propagation_steps = self
                    .budget
                    .max_propagation_steps
                    .checked_sub(1)
                    .ok_or_else(|| failure("propagation steps"))?;
                let visits = &mut self.budget.max_literal_visits;
                *visits = visits
                    .checked_sub(if satisfied { 1 } else { 2 })
                    .ok_or_else(|| failure("watched literals"))?;
                if satisfied {
                    // A true root watch survives every assumptions rollback.
                    if self.position[other.var().index()] < root {
                        self.occurrences[key].swap_remove(j);
                    } else {
                        j += 1;
                    }
                    continue;
                }
                // Count the inspected prefix, not every unvisited literal
                // of a long learned clause after a successful short scan.
                let tail = &c[2..];
                let replacement = tail
                    .iter()
                    .take(*visits)
                    .position(|&p| p != other && self.value[p.var().index()] != Some(!p));
                *visits = visits
                    .checked_sub(replacement.map_or(tail.len(), |i| i + 1))
                    .ok_or_else(|| failure("watched literals"))?;
                // A second occurrence of the remaining watch does not
                // prevent this clause from being unit.
                if let Some(i) = replacement {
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
        self.visit(clause.len())?;
        for lit in clause {
            self.marked[lit.var().index()] = true
        }
        let mut pending = vec![conflict];
        let mut positions = vec![];
        while let Some(id) = pending.pop() {
            self.visit(self.clauses[id].len())?;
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
        self.visit(positions.len())?;
        for entry in &mut positions {
            let i = self.trail[*entry].var().index();
            self.marked[i] = false;
            *entry = self.cause[i];
        }
        self.visit(clause.len())?;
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
        self.visit(clause.len())?;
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
        self.visit(clause.len())?;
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
        if self.clauses.len() >= self.budget.max_clauses {
            return Err(failure("clauses"));
        }
        let hints = self.chain(conflict, &[])?;
        self.reasons.push(hints);
        self.clauses.push(vec![]);
        Ok(())
    }
    fn elaborate(&mut self, c: &Cnf, mut bytes: &[u8]) -> Result<()> {
        let n = c.num_clauses();
        for clause in c.clauses() {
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
                self.visit(1)?;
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
    fn finish(mut self, n: usize) -> Result<Vec<LratStep>> {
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
        Ok(steps)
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

#[cfg(test)]
mod tests {
    use super::*;
    fn cnf(clauses: &[&[i32]]) -> Cnf {
        let mut c = Cnf::new();
        for clause in clauses {
            c.add_dimacs_clause(clause);
        }
        c
    }
    fn run(c: &Cnf, drat: &[u8], limits: ElaborationLimits) -> Result<Vec<LratStep>> {
        let mut db = Database::new(c, limits);
        db.elaborate(c, drat)?;
        db.finish(c.num_clauses())
    }
    #[test]
    fn duplicate_tail_is_not_a_second_watch() {
        let c = cnf(&[&[1, 2, 1], &[-2], &[-1]]);
        let mut db = Database::new(&c, ElaborationLimits::default());
        for clause in c.clauses().take(2) {
            assert_eq!(db.insert(clause.to_vec()).expect("propagate"), None);
        }
        assert_eq!(db.value[0], Some(Lit::from_dimacs(1).expect("positive")));
        assert_eq!(db.cause[0], 0);
        let steps = run(&c, &[], ElaborationLimits::default()).expect("root contradiction");
        assert!(
            matches!(steps.as_slice(),[LratStep::Rup{id:4,clause,hints}] if clause.is_empty() && hints==&[2,1,3])
        );
    }
    #[test]
    fn early_conflicts_preserve_original_clause_numbers() {
        for (c, expected) in [
            (cnf(&[&[], &[1]]), vec![1]),
            (cnf(&[&[1], &[-1], &[2]]), vec![1, 2]),
        ] {
            let steps = run(&c, &[], ElaborationLimits::default()).expect("close");
            assert!(
                matches!(steps.as_slice(),[LratStep::Rup{id,clause,hints}] if *id==c.num_clauses() as u64+1 && clause.is_empty() && *hints==expected)
            );
        }
    }
    #[test]
    fn trim_tautologies_deletions_and_unreferenced_additions() {
        let c = cnf(&[&[1, 2], &[1, -2], &[-1, 2], &[-1, -2], &[3, 4], &[-3, 4]]);
        // Tautology, independent learned unit 4, deletion, then unit 1.
        let steps = run(
            &c,
            &[b'a', 2, 3, 0, b'a', 8, 0, b'd', 8, 0, b'a', 2, 0],
            ElaborationLimits::default(),
        )
        .expect("proof cone");
        assert!(
            matches!(steps.as_slice(),[LratStep::Rup{id:7,clause,hints},LratStep::Rup{id:8,clause:last,hints:end}]
            if clause==&[Lit::from_dimacs(1).expect("positive")] && hints==&[1,2] && last.is_empty() && end==&[7,3,4])
        );
    }
    #[test]
    fn binary_drat_rejects_malformed_and_extended_literals() {
        for mut bytes in [&[1][..], &[128], &[130, 0], &[255, 255, 255, 255, 16]] {
            assert!(decode(&mut bytes).is_err());
        }
        let c = Cnf::with_vars(1);
        for tag in *b"ad" {
            let error =
                run(&c, &[tag, 4, 0], ElaborationLimits::default()).expect_err("variable 2");
            assert!(matches!(error,Error::Unsupported(message) if message.contains("extension")));
        }
    }
    #[test]
    fn limits_include_satisfied_watches_and_final_empty_clause() {
        let c = cnf(&[&[1, 2], &[1], &[-2], &[-1]]);
        // Original indexing (5) + satisfied root watch (1) + chain scans
        // of conflict/reason (2) + mark clear (1) = 9 literal visits.
        let full = ElaborationLimits {
            max_clauses: 5,
            max_active_occurrences: 5,
            max_propagation_steps: 1,
            max_literal_visits: 9,
            max_emitted_hints: 2,
            ..ElaborationLimits::default()
        };
        let steps = run(&c, &[], full).expect("inclusive limits");
        assert!(matches!(steps.as_slice(),[LratStep::Rup{id:5,hints,..}] if hints==&[2,4]));
        for limits in [
            ElaborationLimits {
                max_clauses: 4,
                ..full
            },
            ElaborationLimits {
                max_propagation_steps: 0,
                ..full
            },
            ElaborationLimits {
                max_literal_visits: 8,
                ..full
            },
            ElaborationLimits {
                max_active_occurrences: 4,
                ..full
            },
            ElaborationLimits {
                max_emitted_hints: 1,
                ..full
            },
        ] {
            assert!(run(&c, &[], limits).is_err());
        }
        // DRAT decoding and assumption scans charge literal visits: verify the
        // exact inclusive/exclusive threshold (pass at exact, fail with
        // "literal visits" at exact - 1).
        let drat = [b'a', 2, 0];
        let c2 = cnf(&[&[1, 2], &[-1, 2], &[1, -2], &[-1, -2]]);
        let exact = 33;
        assert!(
            run(
                &c2,
                &drat,
                ElaborationLimits {
                    max_literal_visits: exact,
                    ..ElaborationLimits::default()
                },
            )
            .is_ok(),
            "exact literal visits"
        );
        assert!(matches!(
            run(
                &c2,
                &drat,
                ElaborationLimits {
                    max_literal_visits: exact - 1,
                    ..ElaborationLimits::default()
                },
            ),
            Err(Error::Unsupported(m)) if m.contains("literal visits")
        ));
    }
    #[test]
    fn prove_enforces_exact_canonical_remaining_ticks_and_bytes() {
        use sat_smt::proof::{ProofProfile, RawDeclaration, RawNode, RawOp};
        use sat_smt::{Kind, Sort};
        let x = RawNode {
            sort: Sort::BitVec(64),
            op: RawOp::Variable(0),
            args: Box::default(),
        };
        let eq = RawNode {
            sort: Sort::Bool,
            op: RawOp::Builtin(Kind::Eq),
            args: Box::new([0, 0]),
        };
        let not_eq = RawNode {
            sort: Sort::Bool,
            op: RawOp::Builtin(Kind::Not),
            args: Box::new([1]),
        };
        // canonical_cnf() spends 73 structural + 128 simplified XOR/AND = 201 ticks.
        let at_201 = ProofQuery::from_raw(
            vec![RawDeclaration {
                id: 0,
                name: Some("x".into()),
                sort: Sort::BitVec(64),
            }],
            vec![x.clone(), eq.clone(), not_eq.clone()],
            &[2],
            &[],
            &[],
            ProofProfile {
                max_proof_ticks: 201,
                ..ProofProfile::default()
            },
        )
        .expect("query");
        let canonical = at_201.canonical_cnf().expect("canonical fits in 201 ticks");
        assert_eq!(canonical.remaining_ticks(), 0);
        assert!(matches!(
            prove(&at_201, ElaborationLimits::default()),
            Err(Error::Unsupported(m)) if m.contains("proof tick limit")
        ));
        let generous = ProofQuery::from_raw(
            vec![RawDeclaration {
                id: 0,
                name: Some("x".into()),
                sort: Sort::BitVec(64),
            }],
            vec![x.clone(), eq.clone(), not_eq.clone()],
            &[2],
            &[],
            &[],
            ProofProfile::default(),
        )
        .expect("query");
        let used_bytes =
            ProofProfile::default().max_evidence_bytes - generous.canonical_cnf().expect("ok").remaining_bytes();
        let tight_bytes = ProofQuery::from_raw(
            vec![RawDeclaration {
                id: 0,
                name: Some("x".into()),
                sort: Sort::BitVec(64),
            }],
            vec![x, eq, not_eq],
            &[2],
            &[],
            &[],
            ProofProfile {
                max_evidence_bytes: used_bytes,
                ..ProofProfile::default()
            },
        )
        .expect("query");
        assert_eq!(tight_bytes.canonical_cnf().expect("fits").remaining_bytes(), 0);
        assert!(prove(&tight_bytes, ElaborationLimits::default()).is_err());
        assert!(matches!(
            prove(&generous, ElaborationLimits::default()),
            Ok(Outcome::Unsat(_))
        ));
    }
}
