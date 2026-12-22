//! Issuance is private to the rechecking kernel. None of these types is a
//! transport record; persistence always goes through `wire` and `admit`.
use super::*;
use std::{marker::PhantomData, num::NonZeroU64};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ExactMethod {
    ExactSatDrat,
    ExactSmtUnsat,
    ExactExhaustive,
    ExactInductive,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvidenceKind {
    Exact(ExactMethod),
    DeclaredPremise,
    EmpiricalSample,
}
#[derive(Debug)]
pub enum Closed {}
#[derive(Debug)]
pub enum Conditional {}
#[derive(Debug)]
pub enum Sampled {}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct PremiseId(pub(super) Key<EnvironmentTag>);
impl PremiseId {
    pub fn key(self) -> Key<EnvironmentTag> {
        self.0
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ObligationId(Key<ProofTag>);
impl ObligationId {
    pub fn key(self) -> Key<ProofTag> {
        self.0
    }
}
pub use wire::{EvidenceRecord, ObligationKind};
#[derive(Debug)]
pub struct ObligationRef {
    pub id: ObligationId,
    pub kind: ObligationKind,
    pub source: Option<BlockId>,
    pub destination: Option<BlockId>,
    pub case: Option<u32>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Dependency {
    pub subject: Key<SubjectTag>,
    pub claim: Key<ClaimTag>,
    pub proof: Key<ProofTag>,
    pub site: Option<Site>,
}
#[derive(Debug)]
pub struct Evidence<T> {
    root: Key<ProofTag>,
    method: ExactMethod,
    obligations: Box<[ObligationRef]>,
    dependencies: Box<[Dependency]>,
    premises: BTreeSet<PremiseId>,
    trust: PhantomData<T>,
}
impl<T> Evidence<T> {
    pub fn root(&self) -> Key<ProofTag> {
        self.root
    }
    pub fn method(&self) -> ExactMethod {
        self.method
    }
    pub fn obligations(&self) -> &[ObligationRef] {
        &self.obligations
    }
    pub fn dependencies(&self) -> &[Dependency] {
        &self.dependencies
    }
    pub fn premises(&self) -> &BTreeSet<PremiseId> {
        &self.premises
    }
}
#[derive(Debug)]
pub struct Checked<K, T> {
    statement: Arc<Statement<K>>,
    evidence: Arc<Evidence<T>>,
}
impl<K, T> Checked<K, T> {
    pub(super) fn retain(&self) -> Self {
        Self { statement: Arc::clone(&self.statement), evidence: Arc::clone(&self.evidence) }
    }
    pub fn statement(&self) -> &Statement<K> {
        &self.statement
    }
    pub fn evidence(&self) -> &Evidence<T> {
        &self.evidence
    }
}
#[derive(Debug)]
pub struct Declared {
    statement: Arc<Statement<Axiom>>,
    premise: PremiseId,
}
impl Declared {
    pub fn statement(&self) -> &Statement<Axiom> {
        &self.statement
    }
    pub fn premise(&self) -> PremiseId {
        self.premise
    }
    pub(super) fn check(subject: Subject, axiom: Axiom) -> Result<Self, Refusal> {
        match &axiom {
            Axiom::Pure(p) if p.results.is_empty() => return Err(Refusal::UnsupportedOperation),
            Axiom::External(t) => t.effects.validate(false)?,
            Axiom::ConditionalDispatch(d)
                if d.targets.is_empty() || !d.targets.windows(2).all(|w| w[0] < w[1]) =>
            {
                return Err(Refusal::Invalid("conditional dispatch targets must be non-empty, sorted, and unique".into()));
            }
            Axiom::Pure(_) | Axiom::Entropy(_) | Axiom::ConditionalDispatch(_) => {}
        }
        let premise = PremiseId(premise_key(&axiom));
        Ok(Self {
            statement: Arc::new(Statement::environment(
                subject,
                Precondition::default(),
                axiom,
            )),
            premise,
        })
    }
}
#[derive(Debug)]
pub struct Sample {
    subject: Key<SubjectTag>,
    claim: Key<ClaimTag>,
    seed: u64,
    cases: NonZeroU64,
    corpus: Key<ProofTag>,
}
impl Sample {
    pub fn subject(&self) -> Key<SubjectTag> {
        self.subject
    }
    pub fn claim(&self) -> Key<ClaimTag> {
        self.claim
    }
    pub fn seed(&self) -> u64 {
        self.seed
    }
    pub fn cases(&self) -> NonZeroU64 {
        self.cases
    }
    pub fn corpus(&self) -> Key<ProofTag> {
        self.corpus
    }
}
#[derive(Debug)]
pub enum Admission {
    Closed(Checked<Executable, Closed>),
    Conditional(Checked<Executable, Conditional>),
}
impl Admission {
    pub fn statement(&self) -> &Statement<Executable> {
        match self {
            Self::Closed(c) => c.statement(),
            Self::Conditional(c) => c.statement(),
        }
    }
    pub fn root(&self) -> Key<ProofTag> {
        match self {
            Self::Closed(c) => c.evidence.root,
            Self::Conditional(c) => c.evidence.root,
        }
    }
    pub fn premises(&self) -> &BTreeSet<PremiseId> {
        match self {
            Self::Closed(c) => &c.evidence.premises,
            Self::Conditional(c) => &c.evidence.premises,
        }
    }
    pub fn method(&self) -> ExactMethod {
        match self {
            Self::Closed(c) => c.evidence.method,
            Self::Conditional(c) => c.evidence.method,
        }
    }
}

/// Equations have no machine statement, but use the same obligation inventory,
/// exact methods, typed dependency edges and non-promoting trust tags.
#[derive(Debug)]
pub enum EquationProof {
    Closed(Evidence<Closed>),
    Conditional(Evidence<Conditional>),
}
impl EquationProof {
    pub fn root(&self) -> Key<ProofTag> {
        match self { Self::Closed(e) => e.root(), Self::Conditional(e) => e.root() }
    }
    pub fn premises(&self) -> &BTreeSet<PremiseId> {
        match self { Self::Closed(e) => e.premises(), Self::Conditional(e) => e.premises() }
    }
    pub(crate) fn checked(claim: Key<ClaimTag>, dependencies: Vec<Dependency>, premises: BTreeSet<PremiseId>, exhaustive: Option<u64>) -> Self {
        let children: Vec<_> = dependencies.iter().map(|d| d.proof).collect();
        let root = equation_proof(claim, &children, exhaustive);
        let method = if exhaustive.is_some() { ExactMethod::ExactExhaustive } else { ExactMethod::ExactSmtUnsat };
        let o = wire::Obligation { kind: ObligationKind::Postcondition, source: None, destination: None, case: None };
        let obligations = Box::new([ObligationRef { id: ObligationId(o.id(claim)), kind: o.kind, source: None, destination: None, case: None }]);
        macro_rules! proof {
            () => { Evidence { root, method, dependencies: dependencies.into(), premises, obligations, trust: PhantomData } }
        }
        if premises.is_empty() { Self::Closed(proof!()) } else { Self::Conditional(proof!()) }
    }
}

pub(super) fn project<K>(
    source: &Checked<Executable, Closed>,
    statement: Statement<K>,
    kinds: &[ObligationKind],
) -> Checked<K, Closed> {
    let claim = statement.id();
    let obligations: Box<[_]> = kinds
        .iter()
        .map(|kind| {
            let obligation = wire::Obligation {
                kind: kind.clone(),
                source: None,
                destination: None,
                case: None,
            };
            ObligationRef {
                id: ObligationId(obligation.id(claim)),
                kind: kind.clone(),
                source: None,
                destination: None,
                case: None,
            }
        })
        .collect();
    let ids: Vec<_> = obligations.iter().map(|o| o.id.key()).collect();
    let parent = Dependency {
        subject: source.statement.subject().id(),
        claim: source.statement.id(),
        proof: source.evidence.root,
        site: None,
    };
    Checked {
        statement: Arc::new(statement),
        evidence: Arc::new(Evidence {
            root: projection_key(parent.proof, claim, &ids),
            method: source.evidence.method,
            obligations,
            dependencies: Box::new([parent]),
            premises: BTreeSet::new(),
            trust: PhantomData,
        }),
    }
}

pub(super) fn issue(
    statement: Statement<Executable>,
    proof: &wire::ProofRecord,
    method: ExactMethod,
    dependencies: Vec<Dependency>,
    premises: BTreeSet<PremiseId>,
) -> Result<Admission, Refusal> {
    // The case in the typed API is an ordinal; wire split values are u64.
    let mut cases = BTreeMap::new();
    let obligations = proof
        .obligations
        .iter()
        .map(|o| {
            let case = o.case.map(|value| {
                let next = cases.len() as u32;
                *cases.entry((o.source, value)).or_insert(next)
            });
            ObligationRef {
                id: ObligationId(o.id(statement.id())),
                kind: o.kind.clone(),
                source: o.source,
                destination: o.destination,
                case,
            }
        })
        .collect();
    let statement = Arc::new(statement);
    macro_rules! checked {
        () => {
            Checked {
                statement,
                evidence: Arc::new(Evidence {
                    root: proof.key(),
                    method,
                    obligations,
                    dependencies: dependencies.into(),
                    premises,
                    trust: PhantomData,
                }),
            }
        };
    }
    Ok(if premises.is_empty() {
        Admission::Closed(checked!())
    } else {
        Admission::Conditional(checked!())
    })
}

/// Guard outcome observed when attempting to project a checked callee summary
/// at a specific call site. Descriptive only; never authorizes an elimination.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GuardStatus {
    AlwaysSatisfied,
    Guarded,
    Unsatisfiable,
}

/// Immutable, post-solve *descriptive* record of a checked callee-elimination
/// attempt. Unlike [`Elimination`], this carries no lifetime or capability and
/// cannot be converted into a proof token or admission certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ApplicationRecord {
    subject: Key<SubjectTag>,
    caller_entry: Address,
    call_block: BlockId,
    invocation: Address,
    observer: crate::spec::AddressRule,
    premises: BTreeSet<PremiseId>,
    guard_status: GuardStatus,
    termination: Termination,
    reads: ByteFootprint,
    writes: WriteEffect,
    original_used: bool,
}

impl ApplicationRecord {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(
        subject: Key<SubjectTag>,
        caller_entry: Address,
        call_block: BlockId,
        invocation: Address,
        observer: crate::spec::AddressRule,
        premises: BTreeSet<PremiseId>,
        guard_status: GuardStatus,
        termination: Termination,
        reads: ByteFootprint,
        writes: WriteEffect,
        original_used: bool,
    ) -> Self {
        Self {
            subject,
            caller_entry,
            call_block,
            invocation,
            observer,
            premises,
            guard_status,
            termination,
            reads,
            writes,
            original_used,
        }
    }

    pub fn subject(&self) -> Key<SubjectTag> { self.subject }
    pub fn caller_entry(&self) -> Address { self.caller_entry }
    pub fn call_block(&self) -> BlockId { self.call_block }
    pub fn invocation(&self) -> Address { self.invocation }
    pub fn observer(&self) -> crate::spec::AddressRule { self.observer }
    pub fn premises(&self) -> &BTreeSet<PremiseId> { &self.premises }
    pub fn guard_status(&self) -> GuardStatus { self.guard_status }
    pub fn termination(&self) -> Termination { self.termination }
    pub fn reads(&self) -> &ByteFootprint { &self.reads }
    pub fn writes(&self) -> &WriteEffect { &self.writes }
    pub fn original_used(&self) -> bool { self.original_used }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn application_record_is_immutable_descriptive_projection() {
        let (subject, _) = equation_keys(b"test-subject", &[]);
        let caller = Address { context: ir_core::ast::ContextId(0), pc: 0x1000 };
        let callee = Address { context: ir_core::ast::ContextId(0), pc: 0x2000 };
        let rec = ApplicationRecord::new(
            subject,
            caller,
            BlockId(3),
            callee,
            crate::spec::AddressRule::GbaPhysical,
            BTreeSet::new(),
            GuardStatus::Guarded,
            Termination::Total,
            ByteFootprint::Empty,
            WriteEffect::Preserve,
            false,
        );
        assert_eq!(rec.subject(), subject);
        assert_eq!(rec.caller_entry(), caller);
        assert_eq!(rec.call_block(), BlockId(3));
        assert_eq!(rec.invocation(), callee);
        assert_eq!(rec.observer(), crate::spec::AddressRule::GbaPhysical);
        assert!(rec.premises().is_empty());
        assert_eq!(rec.guard_status(), GuardStatus::Guarded);
        assert_eq!(rec.termination(), Termination::Total);
        assert_eq!(rec.reads(), &ByteFootprint::Empty);
        assert_eq!(rec.writes(), &WriteEffect::Preserve);
        assert!(!rec.original_used());
    }
}
