//! A single lexical binder, never a quantified SMT assertion. Every extra
//! assumption that crosses a sequent boundary has a checked introduction.
use super::{BlockDerivation, Environment, Induction, Procedure, Unsigned};
use crate::call::{Application, Relation, ReturnProof};
use crate::error::Result;
use crate::machine::Source;
use crate::monitor::{StreamAdvance, StreamMonitor, StreamPoint};
use crate::theorem_v2::{Evidence, Kernel};
use crate::{DeclId, ExprId, Op, Ownership, Sort};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Forall {
    pub index_sort: Sort,
    pub binder: DeclId,
    pub guard: ExprId,
    pub body: ExprId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Predicate {
    pub scalar: ExprId,
    pub universal: Vec<Forall>,
}

/// The requested scalar is Procedure::domain. The seed belongs to the proof,
/// not the external domain and never the body of an induction hypothesis.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractPlan {
    pub requested: Vec<Forall>,
    pub required: Predicate,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GhostUpdate {
    pub block: u32,
    pub ordinal: u16,
    pub slot: u32,
    pub parameters: Vec<(DeclId, Source)>,
    pub value: ExprId,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Contract {
    pub plan: Option<ContractPlan>,
    pub updates: Vec<GhostUpdate>,
    pub relation: Option<Relation>,
    pub stream: Option<StreamMonitor>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Fact {
    pub term: ExprId,
    pub evidence: Evidence,
}

/// The implication itself, including the range guard, must be the exact
/// image. Opening its consequent also requires proving that guard.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Instance {
    pub premise: u32,
    pub index: ExprId,
    pub implication: ExprId,
    pub guard: Evidence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Generalization {
    pub eigen: ExprId,
    pub guard: ExprId,
    pub instances: Vec<Instance>,
    pub body: Fact,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Entailment {
    pub scalar: Fact,
    pub universal: Vec<Generalization>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WitnessKind {
    Entry,
    GroundCut,
    SampledCut,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Inhabitation {
    pub kind: WitnessKind,
    pub seed: ExprId,
    pub scalar: Evidence,
    pub requested: Vec<Generalization>,
    pub instances: Vec<Instance>,
    pub required: Entailment,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CutSample {
    pub kind: WitnessKind,
    pub assignment: Vec<(DeclId, ExprId)>,
    pub instances: Vec<Instance>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Derivation {
    pub inhabitation: Option<Inhabitation>,
    pub phases: Vec<PhaseProof>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PhaseProof {
    pub universal: Vec<Forall>,
    pub instances: Vec<Instance>,
    pub sample: Option<CutSample>,
    pub rank: Vec<Unsigned>,
    pub stream: Option<StreamPoint>,
    pub arms: Vec<ArmProof>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ArmProof {
    pub universal: Vec<Generalization>,
    pub call: Option<Application>,
    pub returned: Option<ReturnProof>,
    pub ensures: Option<Entailment>,
    pub frame: Option<Generalization>,
    pub rank: Vec<ExprId>,
    pub stream: Option<StreamAdvance>,
}

pub(crate) type Bindings = [(DeclId, ExprId)];

impl<'a> Kernel<'a> {
    pub(crate) fn spec(&self) -> Option<&'a Contract> {
        self.profile?.contracts.get(self.subject)
    }

    pub(crate) fn derivation(&self) -> Option<&'a Derivation> {
        self.profile?.derivations.get(self.subject)
    }

    pub(crate) fn parameter(&self, d: DeclId, sort: Sort) -> Result<()> {
        if !self
            .core
            .declarations
            .get(d.0 as usize)
            .is_some_and(|decl| decl.ownership == Ownership::Mutable && decl.sort == sort)
        {
            return Err(self.at.invalid("wrong symbolic parameter owner or sort"));
        }
        Ok(())
    }

    pub(crate) fn fact(&mut self, fact: Fact, facts: &[ExprId]) -> Result<()> {
        let e = self.expr(fact.term)?;
        if e.sort != Sort::Bool {
            return Err(self.at.invalid("non-Boolean obligation"));
        }
        if fact.evidence == Evidence::Direct {
            self.budget.charge(facts.len() + 1, self.at)?;
            if facts.contains(&fact.term)
                || e.op == Op::Bool(true)
                || (e.op == Op::Eq && self.same(e.args[0], e.args[1])?)
            {
                return Ok(());
            }
            for &premise in facts {
                let p = self.expr(premise)?;
                if p.op == Op::And {
                    self.budget.charge(p.args.len(), self.at)?;
                    if p.args.contains(&fact.term) {
                        return Ok(());
                    }
                }
            }
            // No model or open variable can turn a closed computation into
            // a proof. In particular a concrete seed is never used here.
            if self.evaluate(fact.term, &[])?.little_endian() == [1] {
                return Ok(());
            }
            return Err(self.at.invalid("false closed obligation"));
        }
        self.establish(fact.term, fact.evidence, facts)
    }

    pub(crate) fn bindings(
        &mut self,
        mut pairs: Vec<(DeclId, ExprId)>,
    ) -> Result<Vec<(DeclId, ExprId)>> {
        self.budget
            .charge(pairs.len().saturating_mul(32), self.at)?;
        pairs.sort_unstable_by_key(|x| x.0);
        if !pairs.is_sorted_by(|a, b| a.0 < b.0) {
            return Err(self.at.invalid("capturing or duplicate substitution"));
        }
        Ok(pairs)
    }
}

impl Forall {
    pub(crate) fn check(&self, k: &mut Kernel<'_>, locals: &[DeclId]) -> Result<()> {
        k.parameter(self.binder, self.index_sort)?;
        if !matches!(self.index_sort, Sort::Bv(_))
            || locals.contains(&self.binder)
            || k.expr(self.guard)?.sort != Sort::Bool
            || k.expr(self.body)?.sort != Sort::Bool
        {
            return Err(k.at.invalid("capture or ill-typed universal"));
        }
        let mut scope = k.budget.reserve(locals.len() + 1, k.at)?;
        scope.extend_from_slice(locals);
        scope.push(self.binder);
        k.scoped([self.guard, self.body], &scope, true)
    }

    fn image(
        &self,
        k: &mut Kernel<'_>,
        map: &Bindings,
        index: ExprId,
        guard: ExprId,
        body: ExprId,
    ) -> Result<()> {
        if k.expr(index)?.sort != self.index_sort {
            return Err(k.at.invalid("ill-typed index"));
        }
        let mut pairs = k.budget.reserve(map.len() + 1, k.at)?;
        pairs.extend_from_slice(map);
        pairs.push((self.binder, index));
        let pairs = k.bindings(pairs)?;
        k.instance(self.guard, guard, &pairs)?;
        k.instance(self.body, body, &pairs)
    }
}

/// Maps are retained by the caller so all premises of one application share
/// the same pre-state and existential witnesses, even under a fresh index.
#[derive(Default)]
pub(crate) struct Sequent<'a> {
    pub facts: Vec<ExprId>,
    pub visible: Vec<DeclId>,
    pub universal: Vec<(&'a Forall, &'a Bindings)>,
}

impl<'a> Sequent<'a> {
    pub(crate) fn branch(&self, k: &mut Kernel<'_>) -> Result<Self> {
        let mut out = Self {
            facts: k.budget.reserve(self.facts.len() + 1, k.at)?,
            visible: k.budget.reserve(self.visible.len(), k.at)?,
            universal: k.budget.reserve(self.universal.len(), k.at)?,
        };
        out.facts.extend_from_slice(&self.facts);
        out.visible.extend_from_slice(&self.visible);
        out.universal.extend_from_slice(&self.universal);
        Ok(out)
    }

    pub(crate) fn add(&mut self, k: &mut Kernel<'_>, x: ExprId) -> Result<()> {
        k.budget.push(&mut self.facts, x, k.at)
    }

    pub(crate) fn premises(
        &mut self,
        k: &mut Kernel<'_>,
        list: &'a [Forall],
        map: &'a Bindings,
    ) -> Result<()> {
        for u in list {
            k.budget.push(&mut self.universal, (u, map), k.at)?;
        }
        Ok(())
    }

    pub(crate) fn instantiate(&mut self, k: &mut Kernel<'_>, instances: &[Instance]) -> Result<()> {
        for i in instances {
            let &(u, map) = self
                .universal
                .get(i.premise as usize)
                .ok_or_else(|| k.at.invalid("foreign universal"))?;
            k.scoped([i.index], &self.visible, true)?;
            let term = k.expr(i.implication)?;
            if term.op != Op::Implies {
                return Err(k.at.invalid("missing instance guard"));
            }
            let (guard, body) = (term.args[0], term.args[1]);
            u.image(k, map, i.index, guard, body)?;
            k.fact(
                Fact {
                    term: guard,
                    evidence: i.guard,
                },
                &self.facts,
            )?;
            self.add(k, i.implication)?;
            self.add(k, guard)?;
            self.add(k, body)?;
        }
        Ok(())
    }

    pub(crate) fn generalize(
        &mut self,
        k: &mut Kernel<'_>,
        u: &Forall,
        map: &Bindings,
        proof: &Generalization,
    ) -> Result<()> {
        let n = self.facts.len();
        let eigen = k.fresh_symbol(proof.eigen, u.index_sort)?;
        u.image(k, map, proof.eigen, proof.guard, proof.body.term)?;
        k.budget.push(&mut self.visible, eigen, k.at)?;
        self.add(k, proof.guard)?;
        self.instantiate(k, &proof.instances)?;
        k.fact(proof.body, &self.facts)?;
        self.facts.truncate(n);
        self.visible.pop();
        Ok(())
    }

    pub(crate) fn prove(
        &mut self,
        k: &mut Kernel<'_>,
        list: &[Forall],
        map: &Bindings,
        proofs: &[Generalization],
    ) -> Result<()> {
        if list.len() != proofs.len() {
            return Err(k.at.invalid("incomplete universal obligations"));
        }
        for (u, proof) in list.iter().zip(proofs) {
            self.generalize(k, u, map, proof)?;
        }
        Ok(())
    }

    pub(crate) fn entails(
        &mut self,
        k: &mut Kernel<'_>,
        pred: &Predicate,
        map: &Bindings,
        proof: &Entailment,
    ) -> Result<()> {
        k.instance(pred.scalar, proof.scalar.term, map)?;
        k.fact(proof.scalar, &self.facts)?;
        self.prove(k, &pred.universal, map, &proof.universal)
    }
}

pub(super) fn contract(k: &mut Kernel<'_>, p: &Procedure, d: &Induction) -> Result<bool> {
    let Some(spec) = k.spec() else {
        return Ok(false);
    };
    let trace = k
        .derivation()
        .ok_or_else(|| k.at.invalid("missing scoped derivation"))?;
    if trace.phases.len() != d.phases.len() || (spec.relation.is_some() && d.summary.is_some()) {
        return Err(k
            .at
            .invalid("wrong symbolic phase count or mixed summaries"));
    }
    if let Some(relation) = &spec.relation {
        relation.check(k, p)?;
    }
    if let Some(stream) = &spec.stream {
        stream.check(k, p, &trace.phases[0])?;
    }
    let mut keys = k.budget.reserve(spec.updates.len(), k.at)?;
    for rule in &spec.updates {
        let b = p
            .original
            .blocks
            .get(rule.block as usize)
            .ok_or_else(|| k.at.invalid("ghost block"))?;
        k.budget
            .charge(b.updates.len() + rule.parameters.len() + 1, k.at)?;
        if rule.ordinal as usize >= b.term.edges().count().max(1)
            || rule.slot < p.imports
            || rule.slot as usize >= p.entry.ghosts.len()
            || b.updates
                .iter()
                .any(|r| (r.ordinal, r.slot) == (rule.ordinal, rule.slot))
        {
            return Err(k.at.invalid("nonlocal or overlapping ghost assignment"));
        }
        keys.push((rule.block, rule.ordinal, rule.slot));
    }
    if !keys.is_sorted_by(|a, b| a < b) {
        return Err(k.at.invalid("duplicate or unordered ghost update"));
    }
    // A witness channel is write-once in the original CFG. It cannot be
    // rebound by an annotation between an exporting and importing call.
    let mut channels = k.budget.filled(p.entry.ghosts.len(), false, k.at)?;
    for block in &p.original.blocks {
        if let crate::machine::Terminator::Call { site, .. } = &block.term {
            for &slot in &site.exports {
                let c = channels
                    .get_mut(slot as usize)
                    .ok_or_else(|| k.at.invalid("unknown witness destination"))?;
                if std::mem::replace(c, true) {
                    return Err(k.at.invalid("rebound witness channel"));
                }
            }
        }
    }
    if p.original
        .blocks
        .iter()
        .flat_map(|b| &b.updates)
        .map(|r| r.slot)
        .chain(spec.updates.iter().map(|r| r.slot))
        .any(|i| channels.get(i as usize) == Some(&true))
    {
        return Err(k.at.invalid("overwritten witness channel"));
    }
    let (plan, proof) = match (&spec.plan, &trace.inhabitation) {
        (None, None) => return Ok(false),
        (Some(c), Some(w)) if w.kind == WitnessKind::Entry => (c, w),
        _ => return Err(k.at.invalid("missing entry seed or sampled-cut promotion")),
    };
    let scalar = p
        .domain
        .ok_or_else(|| k.at.invalid("missing requested scalar"))?;
    k.input(scalar)?;
    k.input(plan.required.scalar)?;
    k.fixed(proof.seed)?;
    if k.expr(proof.seed)?.sort != Sort::Bool
        || d.seed.iter().any(|(id, _)| {
            k.core
                .declarations
                .get(id.0 as usize)
                .is_none_or(|d| d.ownership != Ownership::ImmutableFormal)
        })
        || k.evaluate(proof.seed, &d.seed)?.little_endian() != [1]
    {
        return Err(k.at.invalid("uninhabited concrete seed"));
    }
    for u in plan.requested.iter().chain(&plan.required.universal) {
        u.check(k, &[])?;
    }
    let mut seq = Sequent::default();
    seq.add(k, proof.seed)?;
    k.fact(
        Fact {
            term: scalar,
            evidence: proof.scalar,
        },
        &seq.facts,
    )?;
    seq.prove(k, &plan.requested, &[], &proof.requested)?;
    seq.facts.clear();
    seq.add(k, scalar)?;
    seq.premises(k, &plan.requested, &[])?;
    seq.instantiate(k, &proof.instances)?;
    seq.entails(k, &plan.required, &[], &proof.required)?;
    Ok(true)
}

pub(super) fn slots<'a>(
    phase: &'a BlockDerivation,
    proof: Option<&PhaseProof>,
) -> impl Iterator<Item = ExprId> + 'a {
    phase.entry_env.slots().chain(
        proof
            .and_then(|q| q.stream)
            .into_iter()
            .flat_map(|s| [s.cursor, s.state]),
    )
}

pub(super) fn mutable_slot(k: &mut Kernel<'_>, x: ExprId) -> Result<Option<DeclId>> {
    // Every visit costs work, even for an immutable slot repeated across
    // many product nodes or movement masks.
    k.budget.charge(1, k.at)?;
    if let Op::Var(d) = k.expr(x)?.op
        && k.core
            .declarations
            .get(d.0 as usize)
            .is_some_and(|decl| decl.ownership == Ownership::Mutable)
    {
        return Ok(Some(d));
    }
    Ok(None)
}

/// Distinct DAG leaves can name the same variable. Coalesce only these
/// identities, never bindings from moving arms or another projection.
pub(super) fn identities(
    k: &mut Kernel<'_>,
    slots: impl Iterator<Item = ExprId>,
) -> Result<Vec<(DeclId, ExprId)>> {
    let mut pairs = Vec::new();
    for x in slots {
        if let Some(d) = mutable_slot(k, x)? {
            k.budget.push(&mut pairs, (d, x), k.at)?;
        }
    }
    k.budget.charge(pairs.len().saturating_mul(32), k.at)?;
    pairs.sort_unstable_by_key(|x| x.0);
    pairs.dedup_by_key(|x| x.0);
    Ok(pairs)
}

pub(super) fn phase_scope(
    k: &mut Kernel<'_>,
    phase: &BlockDerivation,
    proof: Option<&PhaseProof>,
) -> Result<Vec<(DeclId, ExprId)>> {
    if proof.is_some_and(|q| {
        q.arms.len() != phase.outgoing.len()
            || q.stream.is_some() != k.spec().is_some_and(|s| s.stream.is_some())
    }) {
        return Err(k.at.invalid("missing phase arms or monitor point"));
    }
    let pairs = identities(k, slots(phase, proof))?;
    let mut locals = k.budget.reserve(pairs.len(), k.at)?;
    locals.extend(pairs.iter().map(|x| x.0));
    k.scoped(
        slots(phase, proof)
            .chain(phase.invariant)
            .chain(phase.rank.map(|x| x.measure))
            .chain(proof.into_iter().flat_map(|q| &q.rank).map(|x| x.value)),
        &locals,
        true,
    )?;
    for u in proof.into_iter().flat_map(|q| &q.universal) {
        u.check(k, &locals)?;
    }
    Ok(pairs)
}

pub(super) fn start<'a, 'k: 'a>(
    k: &mut Kernel<'k>,
    p: &Procedure,
    phase: &BlockDerivation,
    info: Option<&'a PhaseProof>,
    pairs: &'a Bindings,
) -> Result<Sequent<'a>> {
    let mut seq = Sequent::default();
    for x in p.domain.into_iter().chain(phase.invariant) {
        seq.add(k, x)?;
    }
    if let Some(plan) = k.spec().and_then(|s| s.plan.as_ref()) {
        seq.premises(k, &plan.requested, &[])?;
        seq.add(k, plan.required.scalar)?;
        seq.premises(k, &plan.required.universal, &[])?;
    }
    for &(d, _) in pairs {
        k.budget.push(&mut seq.visible, d, k.at)?;
    }
    if let Some(info) = info {
        seq.premises(k, &info.universal, pairs)?;
        if let Some(sample) = &info.sample {
            let expected = if seq.universal.is_empty() {
                WitnessKind::GroundCut
            } else {
                WitnessKind::SampledCut
            };
            if sample.kind != expected
                || sample.instances.len() != seq.universal.len()
                || sample
                    .instances
                    .iter()
                    .enumerate()
                    .any(|(i, x)| i != x.premise as usize)
            {
                return Err(k.at.invalid("misclassified or incomplete cut sample"));
            }
            // Samples are diagnostic. Discard all sample facts, including
            // their guard images, before opening the induction hypothesis.
            let n = seq.facts.len();
            seq.instantiate(k, &sample.instances)?;
            for &x in &seq.facts {
                if k.evaluate(x, &sample.assignment)?.little_endian() != [1] {
                    return Err(k.at.invalid("false cut sample"));
                }
            }
            seq.facts.truncate(n);
        }
        seq.instantiate(k, &info.instances)?;
    }
    Ok(seq)
}

pub(super) fn update(
    k: &mut Kernel<'_>,
    p: &Procedure,
    before: &Environment,
    rule: &GhostUpdate,
    image: ExprId,
) -> Result<()> {
    let mut map = k.budget.reserve(rule.parameters.len(), k.at)?;
    for &(d, from) in &rule.parameters {
        let x = super::source(k, p, before, from)?;
        k.parameter(d, k.expr(x)?.sort)?;
        map.push((d, x));
    }
    let map = k.bindings(map)?;
    k.instance(rule.value, image, &map)
}
