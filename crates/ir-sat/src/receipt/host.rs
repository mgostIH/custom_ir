//! Observation selection is internal. Describing a host is not permission to
//! issue a projection under it.
use super::*;

/// Admission and visibility are separate. Every admitted event advances the
/// host ordinal, but only requests consume an entry on the reply tape.
pub(super) enum HostEvent {
    Request,
    Notification,
}

impl HostEvent {
    pub(super) fn visible(self, policy: EventPolicy) -> Option<bool> {
        match policy {
            EventPolicy::Reject | EventPolicy::OrderedStores => None,
            EventPolicy::HiddenHost => Some(false),
            EventPolicy::TrapNotifications => Some(matches!(self, Self::Notification)),
            EventPolicy::OrderedHost => Some(true),
        }
    }
}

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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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
    pub(super) fn original(
        site: SiteKey,
        boundary: arch_common::call::CallBoundary,
        o: &Observation,
    ) -> Self {
        let id = invocation_key(site.caller, site.site, site.linked_target, site.resume);
        Self {
            site,
            boundary,
            contract: o.host.id(),
            observation: o.id(),
            id,
        }
    }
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
    pub(super) observation: Observation,
}
#[derive(Debug)]
pub struct Application<'p, K, T> {
    pub(super) receipt: &'p Checked<K, T>,
    pub(super) invocation: &'p Invocation,
    pub(super) projection: &'p ProjectionProof,
    pub(super) owner: bind::PlanOwner<'p>,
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
        self.owner.plan()
    }
}
#[derive(Debug)]
pub struct OriginalCall<'p> {
    pub(super) invocation: &'p Invocation,
    pub(super) bodies: &'p OriginalBodies,
}
impl<'p> OriginalCall<'p> {
    pub fn invocation(&self) -> &'p Invocation {
        self.invocation
    }
    pub fn bodies(&self) -> &'p OriginalBodies {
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
    pub(super) invocation: Key<InvocationTag>,
    pub(super) frame: Key<ClaimTag>,
    pub(super) protected: Box<[ByteSpan]>,
    pub(super) basis: Key<DependencyTag>,
    pub(super) crossing: Option<Box<frame::Crossing>>,
}
impl Preservation {
    pub fn crossing(&self) -> Option<&frame::Crossing> {
        self.crossing.as_deref()
    }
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
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallOccurrence {
    pub site: SiteKey,
    pub occurrence: u64,
}
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct InvocationPath(pub Box<[CallOccurrence]>);
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EventKey {
    pub invocation: InvocationPath,
    pub site: Site,
    pub ordinal: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Reply {
    Input {
        source: u32,
        value: Bits,
    },
    Device {
        port: u32,
        payload: Option<Bits>,
        value: Option<Bits>,
        registers: BTreeMap<RegId, Bits>,
    },
    Barrier {
        reason: ir_core::ast::BarrierReason,
        registers: BTreeMap<RegId, Bits>,
    },
    Entropy {
        source: Key<EnvironmentTag>,
        value: Bits,
        success: bool,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecordedReply {
    pub key: EventKey,
    pub reply: Reply,
}
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct InitialState {
    pub params: Box<[Bits]>,
    pub registers: BTreeMap<RegId, Bits>,
    pub memory: BTreeMap<u64, u8>,
    pub default_byte: Option<u8>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub subject: Key<SubjectTag>,
    pub initial: InitialState,
    pub replies: Box<[RecordedReply]>,
}
#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum AbstractReason {
    Relation,
    Uninterpreted,
    Entropy,
    OpaqueExternal,
    CutState,
    IncompleteState,
    UnsupportedReplay,
}
/// A missing default means the solver provided only a partial array.
#[derive(Debug)]
pub struct SparseRam {
    pub bytes: BTreeMap<u64, u8>,
    pub default_byte: Option<u8>,
}
#[derive(Debug)]
pub struct ExternalReply {
    pub registers: BTreeMap<RegId, Bits>,
    /// None means the declaration preserves RAM, not an omitted array.
    pub memory: Option<SparseRam>,
}
#[derive(Debug)]
pub struct RamAssignments {
    pub initial: InitialState,
    pub reads: BTreeMap<(usize, ir_core::ast::Width), Bits>,
    pub replacements: BTreeMap<usize, BTreeMap<RegId, Bits>>,
    pub external: BTreeMap<(environment::Stream, usize), ExternalReply>,
}
#[derive(Debug)]
pub struct AbstractCountermodel {
    pub claim: Key<ClaimTag>,
    pub reasons: BTreeSet<AbstractReason>,
    pub assignments: BTreeMap<u32, Bits>,
    pub ram: Option<Box<RamAssignments>>,
}
#[derive(Debug)]
pub enum Answer<P> {
    Proved(P),
    Refuted(Box<ReplayedCounterexample>),
    Abstract(AbstractCountermodel),
    Inconclusive(Refusal),
}
