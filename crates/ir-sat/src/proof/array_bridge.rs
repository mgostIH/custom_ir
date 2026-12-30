//! Path 1: reduce a raw VC before bit blasting. No optimized SMT term, SAT
//! variable, model or theory unit is trusted by the standalone verifier.
//! SAT of an abstraction is only a request for further read consistency.
use super::{BvVal, Error, ExprId, RawExprArena, RawKind, RawOp, RawSort};
use sat_smt::proof::{
    ArrayRead, BooleanProofMode, BooleanProofOutcome, CanonicalCnf, ElaborationLimits, LratProfile,
    ProofProfile, ProofQuery, ReadIndex, TheoryReductionEvidence, TheoryRule,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

mod lower;
mod rup;
mod wire;
use lower::Lowered;

/// The externally chosen, unoptimized statement. Freeze `expected()` before
/// solving. All declarations of this closed raw arena are immutable formals.
#[derive(Debug)]
pub struct Statement {
    arena: RawExprArena,
    left: ExprId,
    right: ExprId,
    formula: ExprId,
    profile: LratProfile,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArrayRule {
    ReadOverWrite,
    Constant,
    Conditional,
    ReadConsistency,
    EqInstantiation,
}

#[derive(Clone, Copy, Debug)]
pub struct Lemma {
    pub rule: ArrayRule,
    /// Equality operands or implication premise/conclusion.
    pub left: ExprId,
    pub right: ExprId,
}

impl Lemma {
    fn op(self) -> RawOp {
        match self.rule {
            ArrayRule::ReadOverWrite | ArrayRule::Constant | ArrayRule::Conditional => RawOp::Eq,
            ArrayRule::ReadConsistency | ArrayRule::EqInstantiation => RawOp::Implies,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Witness {
    pub from: ExprId,
    pub to: ExprId,
    pub left: ExprId,
    pub right: ExprId,
    pub fresh: ExprId,
}

#[derive(Debug)]
pub struct Abstraction {
    pub from: ExprId,
    pub to: ExprId,
    pub replacements: Vec<(ExprId, ExprId)>,
}

/// Untrusted, serializable proposal. The solver's original theory CNF is
/// intentionally absent. Only `residual` is discharged by `slr1`.
#[derive(Debug)]
pub struct Proof {
    statement: Statement,
    prefix: usize,
    pub witnesses: Vec<Witness>,
    pub lemmas: Vec<Lemma>,
    pub abstraction: Option<Abstraction>,
    pub residual: ExprId,
    pub split_top_and: bool,
    pub slr1: Vec<u8>,
}

impl Proof {
    pub(super) fn arena(&self) -> &RawExprArena {
        &self.statement.arena
    }
}

impl Statement {
    /// Establish the equation `formula = false` by refuting exactly `formula`.
    pub fn refutation(
        mut arena: RawExprArena,
        formula: ExprId,
        profile: LratProfile,
    ) -> Result<Self, Error> {
        if arena.sort(formula)? != RawSort::Bool {
            return Err(Error::InvalidTerm);
        }
        let right = arena.boolean(false);
        Self::new(arena, formula, right, formula, profile)
    }

    pub fn equation(
        mut arena: RawExprArena,
        left: ExprId,
        right: ExprId,
        profile: LratProfile,
    ) -> Result<Self, Error> {
        let equal = arena.apply(RawOp::Eq, &[left, right])?;
        let formula = arena.apply(RawOp::Not, &[equal])?;
        Self::new(arena, left, right, formula, profile)
    }

    fn new(
        arena: RawExprArena,
        left: ExprId,
        right: ExprId,
        formula: ExprId,
        profile: LratProfile,
    ) -> Result<Self, Error> {
        for (_, n) in arena.nodes() {
            if matches!(n.kind, RawKind::Bound(_)) {
                return Err(Error::InvalidContext);
            }
            if matches!(n.kind, RawKind::Apply(RawOp::Rol | RawOp::Ror)) {
                return Err(Error::Unsupported(
                    "rotation needs a checked core expansion".into(),
                ));
            }
        }
        Ok(Self {
            arena,
            left,
            right,
            formula,
            profile,
        })
    }

    /// Optional raw solver query for obtaining theory hints. `prove(None)`
    /// needs no array solve or global pair enumeration, even for large RAMs.
    pub fn query(&self) -> Result<ProofQuery, Error> {
        Ok(Lowered::new(&self.arena, &[self.formula], false)?.query)
    }

    /// Accept theory proposals only from the identical raw query. Recover
    /// typed indices, not DIMACS ranges; discharge the BV residue from scratch.
    pub fn prove(self, hints: Option<&CanonicalCnf>) -> Result<Proof, Error> {
        let lowered = if let Some(cnf) = hints {
            let raw = Lowered::new(&self.arena, &[self.formula], false)?;
            if &raw.query != cnf.query() {
                return Err(Error::InvalidTerm);
            }
            Some((raw, cnf.theory()))
        } else {
            None
        };
        let mut builder = Bridge::new(self, ProofProfile::default().max_origin_nodes);
        builder.collect(lowered.as_ref().map(|(raw, theory)| (raw, *theory)))?;
        if let Some((raw, hints)) = lowered {
            builder.translate(&raw, hints)?;
        }
        builder.finish()
    }
}

#[derive(Clone, Copy, Debug)]
struct Read {
    array: ExprId,
    index: ExprId,
    term: ExprId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
enum Demand {
    Read(ExprId, ExprId),
    Instantiate(ExprId, ExprId),
    Consistency(ExprId, ExprId),
}

struct Bridge {
    statement: Statement,
    prefix: usize,
    from: ExprId,
    names: HashSet<String>,
    next: usize,
    witnesses: Vec<Witness>,
    indices: HashMap<ExprId, ExprId>,
    max_reads: usize,
    reads: BTreeMap<(ExprId, ExprId), ExprId>,
    pending: VecDeque<Read>,
    demands: Vec<Demand>,
    outstanding: HashSet<Demand>,
    bases: Vec<Read>,
    lemmas: Vec<Lemma>,
    abstracted: BTreeSet<ExprId>,
}

impl Bridge {
    fn new(statement: Statement, max_reads: usize) -> Self {
        let names = statement
            .arena
            .nodes()
            .filter_map(|(_, n)| {
                if let RawKind::Declaration(name) = &n.kind {
                    Some(name.clone())
                } else {
                    None
                }
            })
            .collect();
        let prefix = statement.arena.nodes().len();
        Self {
            prefix,
            from: statement.formula,
            statement,
            names,
            next: 0,
            witnesses: vec![],
            indices: HashMap::new(),
            max_reads,
            reads: BTreeMap::new(),
            pending: VecDeque::new(),
            demands: vec![],
            outstanding: HashSet::new(),
            bases: vec![],
            lemmas: vec![],
            abstracted: BTreeSet::new(),
        }
    }

    fn fresh(&mut self, sort: RawSort) -> ExprId {
        loop {
            let name = format!("$path1.{}", self.next);
            self.next += 1;
            if self.names.insert(name.clone()) {
                return self.statement.arena.declare(name, sort).expr();
            }
        }
    }

    fn apply(&mut self, op: RawOp, args: &[ExprId]) -> Result<ExprId, Error> {
        self.statement.arena.apply(op, args)
    }

    fn demand(&mut self, d: Demand) -> Result<(), Error> {
        if self.outstanding.insert(d) {
            if self.demands.len() >= self.max_reads {
                return Err(Error::Unsupported("array demand limit".into()));
            }
            self.demands.push(d);
        }
        Ok(())
    }

    fn read(&mut self, array: ExprId, index: ExprId) -> Result<ExprId, Error> {
        if let Some(&id) = self.reads.get(&(array, index)) {
            return Ok(id);
        }
        // Every source of reads, including the initial store-chain walk,
        // pays before allocating a Select or enlarging the pending queue.
        if self.reads.len() >= self.max_reads {
            return Err(Error::Unsupported("array demand limit".into()));
        }
        let term = self.apply(RawOp::Select, &[array, index])?;
        self.reads.insert((array, index), term);
        self.pending.push_back(Read { array, index, term });
        self.abstracted.insert(term);
        Ok(term)
    }

    fn witness(&mut self, eq: ExprId, left: ExprId, right: ExprId) -> Result<(), Error> {
        let RawSort::Array { index, .. } = self.statement.arena.sort(left)? else {
            return Err(Error::InvalidTerm);
        };
        let fresh = self.fresh(RawSort::bv(index.get())?);
        self.indices.insert(eq, fresh);
        let a = self.read(left, fresh)?;
        let b = self.read(right, fresh)?;
        let equal = self.apply(RawOp::Eq, &[a, b])?;
        let differs = self.apply(RawOp::Not, &[equal])?;
        let ext = self.apply(RawOp::Or, &[eq, differs])?;
        let to = self.apply(RawOp::And, &[self.from, ext])?;
        self.witnesses.push(Witness {
            from: self.from,
            to,
            left,
            right,
            fresh,
        });
        self.from = to;
        Ok(())
    }

    /// Propagate demanded indices only through incident equalities and
    /// constructors. A positive equality needs no extensional witness.
    fn collect(
        &mut self,
        hints: Option<(&Lowered, &TheoryReductionEvidence)>,
    ) -> Result<(), Error> {
        use RawOp::*;
        let mut incident: HashMap<_, Vec<_>> = HashMap::new();
        let mut equality_arrays = BTreeSet::new();
        let mut disequalities = BTreeMap::new();
        let original = self.statement.formula;
        let mut polarity = vec![0u8; self.prefix];
        polarity[original.index() as usize] = 1;
        for id in self
            .statement
            .arena
            .topological(&[original])?
            .into_iter()
            .rev()
        {
            let n = self.statement.arena.node(id)?;
            let RawKind::Apply(op) = n.kind else { continue };
            let args = n.args();
            let sign = polarity[id.index() as usize];
            for (i, &x) in args.iter().enumerate() {
                let child = if op == Not || (op == Implies && i == 0) {
                    ((sign & 1) << 1) | (sign >> 1)
                } else if matches!(op, And | Or | Implies) || (op == Ite && i != 0) {
                    sign
                } else {
                    3
                };
                polarity[x.index() as usize] |= child;
            }
            if op == Select {
                self.read(args[0], args[1])?;
            } else if op == Eq
                && matches!(self.statement.arena.sort(args[0])?, RawSort::Array { .. })
            {
                let (l, r) = (args[0], args[1]);
                self.abstracted.insert(id);
                if sign & 1 != 0 {
                    equality_arrays.extend([l, r]);
                    incident.entry(l).or_default().push((id, r));
                    incident.entry(r).or_default().push((id, l));
                }
                if sign & 2 != 0 {
                    disequalities.insert(id, (l, r));
                }
            }
        }
        // Translate existential hints before interpreting any private read
        // indices. Irrelevant positive-only equalities need no witness.
        if let Some((raw, theory)) = hints {
            for lemma in &theory.lemmas {
                if let TheoryRule::ExtensionalityWitness { equality } = lemma.rule {
                    let eq = raw.source(equality)?;
                    if let Some((l, r)) = disequalities.remove(&eq) {
                        self.witness(eq, l, r)?;
                    }
                }
            }
        }
        for (eq, (l, r)) in disequalities {
            self.witness(eq, l, r)?;
        }
        // Observe changed keys at the equality endpoint, not merely at
        // the inner store that wrote them. Do not mix unrelated chains.
        for &endpoint in &equality_arrays {
            let mut work = vec![endpoint];
            let mut seen = HashSet::new();
            while let Some(array) = work.pop() {
                if !seen.insert(array) {
                    continue;
                }
                let n = self.statement.arena.node(array)?;
                let args = n.args();
                if n.kind == RawKind::Apply(Store) {
                    work.push(args[0]);
                    self.read(endpoint, args[1])?;
                } else if n.kind == RawKind::Apply(Ite) {
                    work.extend_from_slice(&args[1..]);
                }
            }
        }
        let mut previous = HashMap::new();
        let mut multiple = HashSet::new();
        loop {
            let Some(read @ Read { array, index, term }) = self.pending.pop_front() else {
                // All natural keys have propagated. One zero probe per
                // unobserved positive component suffices to expose unequal
                // defaults, without instantiating unrelated index pairs.
                let Some(&endpoint) = equality_arrays.first() else {
                    break;
                };
                let RawSort::Array { index, .. } = self.statement.arena.sort(endpoint)? else {
                    return Err(Error::InvalidTerm);
                };
                let zero = self.statement.arena.bv(BvVal::zero(index.get().into()));
                self.read(endpoint, zero)?;
                continue;
            };
            equality_arrays.remove(&array);
            if let Some(edges) = incident.get(&array) {
                for &(eq, other) in edges {
                    self.read(other, index)?;
                    self.demand(Demand::Instantiate(eq, index))?;
                }
            }
            let n = self.statement.arena.node(array)?;
            let args = n.args();
            if matches!(n.kind, RawKind::Declaration(_)) {
                if let Some(old) = previous.insert(array, term) {
                    self.demand(Demand::Consistency(old, term))?;
                    multiple.insert(array);
                }
                self.bases.push(read);
                continue;
            }
            if n.kind == RawKind::Apply(Store) {
                self.read(args[0], index)?;
            } else if n.kind == RawKind::Apply(Ite) {
                let (l, r) = (args[1], args[2]);
                self.read(l, index)?;
                self.read(r, index)?;
            } else if !matches!(n.kind, RawKind::Apply(ConstArray(_))) {
                return Err(Error::InvalidTerm);
            }
            self.demand(Demand::Read(array, index))?;
        }
        // A linear chain keeps each relevant address visible in SAT models.
        // Nonadjacent consistency constraints are added only on collision.
        self.bases.retain(|r| multiple.contains(&r.array));
        Ok(())
    }

    /// Translate the producer's typed origins, discarding Boolean units and
    /// irrelevant all-pairs hints. Two guarded store cases become one ITE.
    fn translate(&mut self, raw: &Lowered, theory: &TheoryReductionEvidence) -> Result<(), Error> {
        for lemma in &theory.lemmas {
            let index = |i| -> Result<Option<ExprId>, Error> {
                Ok(match i {
                    ReadIndex::Term(id) => Some(raw.source(id)?),
                    ReadIndex::Witness(id) => self.indices.get(&raw.source(id)?).copied(),
                })
            };
            let read = |r: ArrayRead| -> Result<Option<ExprId>, Error> {
                let Some(i) = index(r.index)? else {
                    return Ok(None);
                };
                Ok(self.reads.get(&(raw.source(r.array)?, i)).copied())
            };
            let d = match lemma.rule {
                TheoryRule::ReadOverWrite { read: r, .. }
                | TheoryRule::ConstArray(r)
                | TheoryRule::ArrayIte(r) => {
                    let Some(i) = index(r.index)? else { continue };
                    Demand::Read(raw.source(r.array)?, i)
                }
                TheoryRule::EqInstantiation { equality, index: i } => {
                    let Some(i) = index(i)? else { continue };
                    Demand::Instantiate(raw.source(equality)?, i)
                }
                TheoryRule::ReadConsistency { earlier, later } => {
                    let (Some(a), Some(b)) = (read(earlier)?, read(later)?) else {
                        continue;
                    };
                    if self.outstanding.contains(&Demand::Consistency(b, a)) {
                        Demand::Consistency(b, a)
                    } else {
                        Demand::Consistency(a, b)
                    }
                }
                TheoryRule::ExtensionalityWitness { .. } => continue, // processed in collect
                TheoryRule::Congruence { .. } => {
                    return Err(Error::Unsupported("UF proof rule".into()));
                }
            };
            if self.outstanding.remove(&d) {
                self.emit(d)?;
            }
        }
        Ok(())
    }

    fn emit(&mut self, d: Demand) -> Result<(), Error> {
        use RawOp::*;
        let (rule, left, right) = match d {
            Demand::Read(array, i) => {
                let n = self.statement.arena.node(array)?;
                let args = n.args();
                let term = self.reads[&(array, i)];
                if n.kind == RawKind::Apply(Store) {
                    let (base, key, value) = (args[0], args[1], args[2]);
                    let guard = self.apply(Eq, &[key, i])?;
                    let rhs = self.apply(Ite, &[guard, value, self.reads[&(base, i)]])?;
                    (ArrayRule::ReadOverWrite, term, rhs)
                } else if n.kind == RawKind::Apply(Ite) {
                    let parts = [
                        args[0],
                        self.reads[&(args[1], i)],
                        self.reads[&(args[2], i)],
                    ];
                    (ArrayRule::Conditional, term, self.apply(Ite, &parts)?)
                } else {
                    (ArrayRule::Constant, term, args[0])
                }
            }
            Demand::Instantiate(eq, i) => {
                let args = self.statement.arena.node(eq)?.args();
                let reads = [self.reads[&(args[0], i)], self.reads[&(args[1], i)]];
                (ArrayRule::EqInstantiation, eq, self.apply(Eq, &reads)?)
            }
            Demand::Consistency(a, b) => {
                let indices = [
                    self.statement.arena.node(a)?.args()[1],
                    self.statement.arena.node(b)?.args()[1],
                ];
                (
                    ArrayRule::ReadConsistency,
                    self.apply(Eq, &indices)?,
                    self.apply(Eq, &[a, b])?,
                )
            }
        };
        self.lemmas.push(Lemma { rule, left, right });
        Ok(())
    }

    fn residual(&mut self, images: &mut HashMap<ExprId, ExprId>) -> Result<ExprId, Error> {
        let mut roots = vec![self.from];
        for l in &self.lemmas {
            roots.extend([l.left, l.right]);
        }
        for id in self.statement.arena.topological(&roots)? {
            if images.contains_key(&id) {
                continue;
            }
            let n = self.statement.arena.node(id)?;
            if matches!(n.sort, RawSort::Array { .. }) {
                continue;
            }
            let image = if let RawKind::Apply(op) = n.kind {
                if n.args().len() > 3 {
                    let args: Vec<_> = n.args().iter().map(|a| images[a]).collect();
                    self.statement.arena.frame(op, &args)?
                } else {
                    let mut args = [id; 3];
                    for (slot, arg) in args.iter_mut().zip(n.args()) {
                        *slot = images[arg];
                    }
                    let arity = n.args().len();
                    self.statement.arena.frame(op, &args[..arity])?
                }
            } else {
                id
            };
            images.insert(id, image);
        }
        let mut to = images[&self.from];
        for &l in &self.lemmas {
            let fact = self
                .statement
                .arena
                .apply(l.op(), &[images[&l.left], images[&l.right]])?;
            to = self.statement.arena.apply(RawOp::And, &[to, fact])?;
        }
        Ok(to)
    }

    fn finish(mut self) -> Result<Proof, Error> {
        for d in std::mem::take(&mut self.demands) {
            if self.outstanding.remove(&d) {
                self.emit(d)?;
            }
        }
        let mut images = HashMap::new();
        let mut replacements = Vec::new();
        for id in std::mem::take(&mut self.abstracted) {
            let fresh = self.fresh(self.statement.arena.sort(id)?);
            images.insert(id, fresh);
            replacements.push((id, fresh));
        }
        let limits = ElaborationLimits {
            profile: self.statement.profile,
            max_input_bytes: 96 << 20,
            max_output_bytes: 128 << 20,
            max_emitted_hints: 1 << 25,
            max_literal_visits: (1usize << 30).saturating_mul(8),
            // The compact propagator counts every watch visit, including
            // satisfied watches, not just emitted implication reasons.
            // Keep a separate finite cap at half the literal allowance.
            max_propagation_steps: match self.statement.profile {
                LratProfile::RupOnly => (1usize << 30).saturating_mul(4),
                LratProfile::RupRat => 1 << 27,
            },
            ..ElaborationLimits::default()
        };
        let mut refinements = HashSet::new();
        loop {
            let residual = self.residual(&mut images)?;
            let split_top_and = !self.lemmas.is_empty();
            let roots = if split_top_and {
                self.statement.arena.node(residual)?.args()
            } else {
                std::slice::from_ref(&residual)
            };
            let raw = Lowered::new(&self.statement.arena, roots, true)?;
            let outcome = match limits.profile {
                LratProfile::RupOnly => rup::prove(&raw.query, limits)?,
                LratProfile::RupRat => {
                    match raw.query.prove_boolean(BooleanProofMode::General, limits) {
                        BooleanProofOutcome::Unsat(proof) => rup::Outcome::Unsat(
                            proof
                                .lrat
                                .to_bytes(limits)
                                .map_err(|e| Error::Unsupported(format!("SLR1: {e:?}")))?,
                        ),
                        BooleanProofOutcome::Sat(model) => rup::Outcome::Sat(model),
                        BooleanProofOutcome::AbstractionSat(_) => return Err(Error::InvalidTerm),
                        BooleanProofOutcome::Incomplete(e)
                        | BooleanProofOutcome::UnsatWithoutProof(e) => {
                            return Err(Error::Unsupported(format!("canonical refutation: {e:?}")));
                        }
                    }
                }
            };
            match outcome {
                rup::Outcome::Unsat(slr1) => {
                    let abstraction = (!replacements.is_empty()).then_some(Abstraction {
                        from: self.from,
                        to: residual,
                        replacements,
                    });
                    return Ok(Proof {
                        statement: self.statement,
                        prefix: self.prefix,
                        witnesses: self.witnesses,
                        lemmas: self.lemmas,
                        abstraction,
                        residual,
                        split_top_and,
                        slr1,
                    });
                }
                rup::Outcome::Sat(model) => {
                    let before = refinements.len();
                    if !self.bases.is_empty() {
                        for (a, b) in raw.collisions(&model, &self.bases, &images)? {
                            if refinements.insert((a.term, b.term)) {
                                self.emit(Demand::Consistency(a.term, b.term))?;
                            }
                        }
                    }
                    if refinements.len() == before {
                        return Err(Error::Unsupported(
                            "satisfiable residual is not a source verdict".into(),
                        ));
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::NonZeroU16;

    #[test]
    fn prefix_equalities_stop_before_allocating_the_next_select() -> Result<(), Error> {
        let mut raw = RawExprArena::new();
        let byte = NonZeroU16::new(8).expect("byte");
        let sort = RawSort::Array {
            index: byte.try_into()?,
            value: byte,
        };
        let initial = raw.declare("ram", sort).expr();
        let mut array = initial;
        let mut vc = raw.boolean(true);
        // Every store prefix is an equality endpoint. The initial walk
        // alone would enqueue 1+...+8 reads before reaching the drain.
        for n in 0..8 {
            let key = raw.bv(BvVal::from_u64(n, 8));
            array = raw.apply(RawOp::Store, &[array, key, key])?;
            let eq = raw.apply(RawOp::Eq, &[array, initial])?;
            vc = raw.apply(RawOp::And, &[vc, eq])?;
        }
        let statement = Statement::refutation(raw, vc, LratProfile::RupOnly)?;
        let mut bridge = Bridge::new(statement, 6);
        assert!(
            matches!(bridge.collect(None), Err(Error::Unsupported(reason)) if reason == "array demand limit")
        );
        assert_eq!(bridge.statement.arena.nodes().len(), bridge.prefix + 6);
        assert_eq!(bridge.reads.len(), 6);
        assert_eq!(bridge.pending.len(), 6);
        let (&(array, index), &term) = bridge.reads.first_key_value().expect("prior demand");
        assert_eq!(bridge.read(array, index)?, term, "memo hit at the cap");
        Ok(())
    }
}
