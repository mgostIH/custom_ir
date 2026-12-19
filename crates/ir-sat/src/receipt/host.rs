//! Observation selection is internal. Describing a host is not permission to
//! issue a projection under it.
use super::*;

mod private {
    pub trait Sealed {}
}
pub trait Host: private::Sealed {
    fn observation(&self) -> &Observation;
}
impl private::Sealed for ProjectionProof {}
impl Host for ProjectionProof {
    fn observation(&self) -> &Observation {
        &self.observation
    }
}

#[derive(Debug)]
pub struct SiteKey {
    pub caller: Key<SubjectTag>,
    pub site: Site,
    pub source: Address,
    pub machine_target: Address,
    pub linked_target: Address,
    pub resume: Address,
}
#[derive(Debug)]
pub struct Invocation {
    site: SiteKey,
    boundary: arch_common::call::CallBoundary,
    contract: Key<SemanticsTag>,
    observation: Key<ObservationTag>,
    id: Key<InvocationTag>,
}
impl Invocation {
    pub fn site(&self) -> &SiteKey {
        &self.site
    }
    pub fn boundary(&self) -> &arch_common::call::CallBoundary {
        &self.boundary
    }
    pub fn contract(&self) -> Key<SemanticsTag> {
        self.contract
    }
    pub fn observation(&self) -> Key<ObservationTag> {
        self.observation
    }
    pub fn id(&self) -> Key<InvocationTag> {
        self.id
    }
}
#[derive(Debug)]
pub struct ProjectionProof {
    observation: Observation,
}
#[derive(Debug)]
pub struct Application<'p, K, T> {
    receipt: &'p Checked<K, T>,
    invocation: &'p Invocation,
    projection: &'p ProjectionProof,
    owner: &'p Plan,
}
impl<'p, K, T> Application<'p, K, T> {
    pub fn receipt(&self) -> &'p Checked<K, T> {
        self.receipt
    }
    pub fn invocation(&self) -> &'p Invocation {
        self.invocation
    }
    pub fn projection(&self) -> &'p ProjectionProof {
        self.projection
    }
    pub fn owner(&self) -> &'p Plan {
        self.owner
    }
}
#[derive(Debug)]
pub struct OriginalCall<'p> {
    invocation: &'p Invocation,
    bodies: &'p Plan,
}
impl<'p> OriginalCall<'p> {
    pub fn invocation(&self) -> &'p Invocation {
        self.invocation
    }
    pub fn bodies(&self) -> &'p Plan {
        self.bodies
    }
}
#[derive(Debug)]
pub enum Binding<'p, K, T> {
    Apply(Application<'p, K, T>),
    Original(OriginalCall<'p>),
    Inconclusive(Refusal),
}

// Read-only views for the separate judgments. They require a bound application,
// never a loose wire record, statement, or receipt for another claim kind.
pub fn execute<'p>(a: &Application<'p, Executable, Closed>) -> &'p OwnedVerifiedFunction {
    &a.receipt.statement().claim().model
}
pub fn constrain<'p>(a: &Application<'p, NormalReturns, Closed>) -> &'p Predicate {
    &a.receipt.statement().claim().predicate
}
pub fn preserves<'p>(a: &Application<'p, ByteFrame, Closed>) -> &'p Effects {
    &a.receipt.statement().claim().effects
}
pub fn assume(a: &Declared) -> (&Axiom, PremiseId) {
    (a.statement().claim(), a.premise())
}

#[derive(Debug)]
pub struct Preservation {
    invocation: Key<InvocationTag>,
    frame: Key<ClaimTag>,
    protected: Box<[ByteSpan]>,
    basis: Key<DependencyTag>,
}
impl Preservation {
    pub fn invocation(&self) -> Key<InvocationTag> {
        self.invocation
    }
    pub fn frame(&self) -> Key<ClaimTag> {
        self.frame
    }
    pub fn protected(&self) -> &[ByteSpan] {
        &self.protected
    }
    pub fn basis(&self) -> Key<DependencyTag> {
        self.basis
    }
}
#[derive(Debug)]
pub struct CallOccurrence {
    pub site: SiteKey,
    pub occurrence: u64,
}
#[derive(Debug)]
pub struct InvocationPath(pub Box<[CallOccurrence]>);
#[derive(Debug)]
pub struct EventKey {
    pub invocation: InvocationPath,
    pub site: Site,
    pub ordinal: u64,
}
#[derive(Debug)]
pub enum Reply {
    Input {
        source: u32,
        value: Bits,
    },
    Device {
        value: Option<Bits>,
        registers: BTreeMap<RegId, Bits>,
    },
    Barrier {
        registers: BTreeMap<RegId, Bits>,
    },
    Entropy {
        source: Key<EnvironmentTag>,
        value: Bits,
        success: bool,
    },
}
#[derive(Debug)]
pub struct RecordedReply {
    pub key: EventKey,
    pub reply: Reply,
}
#[derive(Debug)]
pub struct InitialState {
    pub params: Box<[Bits]>,
    pub registers: BTreeMap<RegId, Bits>,
    pub memory: BTreeMap<u64, u8>,
    pub default_byte: Option<u8>,
}
#[derive(Debug)]
pub struct Witness {
    pub subject: Key<SubjectTag>,
    pub initial: InitialState,
    pub replies: Box<[RecordedReply]>,
}
#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum AbstractReason {
    Relation,
    Uninterpreted,
    OpaqueExternal,
    CutState,
    IncompleteState,
    UnsupportedReplay,
}
#[derive(Debug)]
pub struct AbstractCountermodel {
    pub claim: Key<ClaimTag>,
    pub reasons: BTreeSet<AbstractReason>,
    pub assignments: BTreeMap<u32, Bits>,
}
#[derive(Debug)]
pub struct ConcreteObservation {
    pub exit: Exit,
    pub registers: BTreeMap<RegId, Bits>,
    pub returned: Box<[Bits]>,
    pub memory: BTreeMap<u64, u8>,
    pub events: Box<[RecordedReply]>,
}
#[derive(Debug)]
pub struct ReplayedRun {
    witness: Witness,
    invocation: Key<InvocationTag>,
    observation: ConcreteObservation,
    trace: Key<ProofTag>,
}
impl ReplayedRun {
    pub fn witness(&self) -> &Witness {
        &self.witness
    }
    pub fn invocation(&self) -> Key<InvocationTag> {
        self.invocation
    }
    pub fn observation(&self) -> &ConcreteObservation {
        &self.observation
    }
    pub fn trace(&self) -> Key<ProofTag> {
        self.trace
    }
}
#[derive(Debug)]
pub enum Violation {
    Assertion,
    Observations,
    ExecutionDependence,
    ValueDependence,
    Contract,
}
#[derive(Debug)]
pub struct ReplayedCounterexample {
    claim: Key<ClaimTag>,
    first: ReplayedRun,
    second: Option<ReplayedRun>,
    violation: Violation,
}
impl ReplayedCounterexample {
    pub fn claim(&self) -> Key<ClaimTag> {
        self.claim
    }
    pub fn runs(&self) -> (&ReplayedRun, Option<&ReplayedRun>) {
        (&self.first, self.second.as_ref())
    }
    pub fn violation(&self) -> &Violation {
        &self.violation
    }
}
#[derive(Debug)]
pub enum Answer<P> {
    Proved(P),
    Refuted(Box<ReplayedCounterexample>),
    Abstract(AbstractCountermodel),
    Inconclusive(Refusal),
}
