//! Portable descriptions and untrusted receipt interchange. A statement is
//! not a certificate. Only the SAT checker can establish a judgment about it.
use arch_common::call::ReturnBoundary;
use ir_core::{
    ast::{Access, RegId, TrapReason, Width},
    provenance::Address,
    verified::OwnedVerifiedFunction,
};
use std::{collections::BTreeSet, marker::PhantomData, sync::Arc};

pub mod effect;
mod encode;
pub mod predicate;
mod replay;
pub use replay::*;
pub mod subject;
pub mod wire;
pub use effect::*;
use encode::Encoder;
pub use predicate::*;
pub use subject::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Key<K>([u8; 32], PhantomData<fn() -> K>);
impl<K> Key<K> {
    pub fn bytes(&self) -> &[u8; 32] {
        &self.0
    }
}
impl Key<BodyTag> {
    /// Reconstruct a raw content digest key from untrusted wire metadata.
    pub fn from_digest(bytes: [u8; 32]) -> Self {
        Self(bytes, PhantomData)
    }
}
macro_rules! tags { ($($tag:ident),+) => { $(#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)] pub enum $tag {})+ }; }
tags!(
    ImageTag,
    MapTag,
    BodyTag,
    IrTag,
    AbiTag,
    SemanticsTag,
    ObservationTag,
    ClaimTag,
    ProofTag,
    SubjectTag,
    DependencyTag,
    InvocationTag,
    EnvironmentTag
);

#[derive(
    Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, serde::Serialize, serde::Deserialize,
)]
pub enum FiniteExit {
    Return,
    Fault,
    Trap,
    Indirect,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Termination {
    Total,
    Partial,
}
#[derive(Clone, Debug)]
pub struct ExitContract {
    pub boundary: Option<ReturnBoundary>,
    pub finite: BTreeSet<FiniteExit>,
    pub termination: Termination,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Fault {
    pub address: u64,
    pub access: Access,
    pub write: bool,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Exit {
    Returned,
    Fault(Fault),
    Trap(TrapReason),
    Indirect(Address),
}

#[derive(Clone, Debug)]
pub struct Executable {
    pub model: Arc<OwnedVerifiedFunction>,
    pub effects: Effects,
    pub exits: ExitContract,
}
#[derive(Clone, Debug)]
pub struct NormalReturns {
    pub predicate: Predicate,
    pub effects: Effects,
    pub exits: ExitContract,
}
#[derive(Clone, Debug)]
pub struct ByteFrame {
    pub effects: Effects,
    pub exits: ExitContract,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SymbolId(Key<EnvironmentTag>);
impl SymbolId {
    pub fn key(self) -> Key<EnvironmentTag> { self.0 }
    pub fn new(namespace: u64, ordinal: u64) -> Self {
        let mut e = Encoder::new(b"symbol");
        e.u64(namespace);
        e.u64(ordinal);
        Self(e.finish())
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ChannelId(pub u32);
#[derive(Clone, Debug)]
pub struct PureSymbol {
    pub id: SymbolId,
    pub arguments: Box<[Width]>,
    pub results: Box<[Width]>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum Coupling {
    Independent,
    SharedChannel(ChannelId),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum EntropyStatus {
    AlwaysValue,
    SuccessAndValue,
}
#[derive(Clone, Debug)]
pub struct EntropySource {
    pub id: SymbolId,
    pub width: Width,
    pub coupling: Coupling,
    pub status: EntropyStatus,
}
#[derive(Clone, Debug)]
pub struct ExternalTransition {
    pub id: SymbolId,
    pub arguments: Box<[RegId]>,
    pub effects: Effects,
    pub exits: ExitContract,
    pub coupling: Coupling,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum AdditionalAxiom {
    Injective(SymbolId),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DispatchRestriction {
    pub id: SymbolId,
    pub site: Address,
    /// Strictly ascending, non-empty list of allowed target addresses.
    pub targets: Box<[Address]>,
}
#[derive(Clone, Debug)]
pub enum Axiom {
    Pure(PureSymbol),
    Entropy(EntropySource),
    External(ExternalTransition),
    ConditionalDispatch(DispatchRestriction),
}

impl AdditionalAxiom {
    pub fn key(self) -> Key<EnvironmentTag> {
        let mut e = Encoder::new(b"manual-premise");
        match self { Self::Injective(id) => { e.tag(0); e.key(id.0); } }
        e.finish()
    }
}

/// A mathematical subject is not a machine program. Bind its typed query and
/// ordered environment without manufacturing a machine ABI or a guest image.
pub fn equation_keys(query: &[u8], premises: &[Key<EnvironmentTag>]) -> (Key<SubjectTag>, Key<ClaimTag>) {
    let mut subject = Encoder::new(b"equation-subject");
    subject.bytes(query);
    let subject = subject.finish();
    let mut claim = Encoder::new(b"equation-claim");
    claim.key(subject);
    claim.seq(premises, |e, k| e.key(*k));
    (subject, claim.finish())
}

pub fn equation_proof(claim: Key<ClaimTag>, dependencies: &[Key<ProofTag>], exhaustive: Option<u64>) -> Key<ProofTag> {
    let mut proof = Encoder::new(b"equation-proof");
    proof.key(claim);
    proof.seq(dependencies, |e, k| e.key(*k));
    proof.option(exhaustive, |e, n| e.u64(n));
    proof.finish()
}
#[derive(Clone, Debug)]
pub enum Claim {
    Transition(Executable),
    Relation(NormalReturns),
    Frame(ByteFrame),
    Environment(Axiom),
}

#[derive(Clone, Debug)]
pub struct Statement<K> {
    subject: Subject,
    domain: Precondition,
    claim: K,
    id: Key<ClaimTag>,
}
impl<K> Statement<K> {
    pub fn subject(&self) -> &Subject {
        &self.subject
    }
    pub fn domain(&self) -> &Precondition {
        &self.domain
    }
    pub fn claim(&self) -> &K {
        &self.claim
    }
    pub fn id(&self) -> Key<ClaimTag> {
        self.id
    }
}
macro_rules! statement {
    ($kind:ty,$name:ident,$tag:literal,$encode:ident) => {
        impl Statement<$kind> {
            pub fn $name(subject: Subject, domain: Precondition, claim: $kind) -> Self {
                let mut e = Encoder::new(b"claim");
                e.key(subject.id());
                e.precondition(&domain);
                e.tag($tag);
                e.$encode(&claim);
                Self {
                    subject,
                    domain,
                    claim,
                    id: e.finish(),
                }
            }
        }
    };
}
statement!(Executable, transition, 0, executable);
statement!(NormalReturns, relation, 1, relation);
statement!(ByteFrame, frame, 2, frame);
statement!(Axiom, environment, 3, axiom);

/// Local proof identities include both the source proof and destination
/// judgment. They are not transport certificates.
pub fn projection_key(
    source: Key<ProofTag>,
    claim: Key<ClaimTag>,
    obligations: &[Key<ProofTag>],
) -> Key<ProofTag> {
    let mut e = Encoder::new(b"checked-projection");
    e.key(source);
    e.key(claim);
    e.seq(obligations, |e, id| e.key(*id));
    e.finish()
}
/// Identity of a static instantiation, not a certificate. Bind the exact
/// producer, live object, actual coordinates and post-setup stack reservation.
pub fn crossing_key(
    base: Key<DependencyTag>, generation: [Key<BodyTag>; 2],
    sites: [Address; 2], allocation: ByteSpan, stack: ByteSpan, actuals: &[(RegId, i64)],
) -> Key<DependencyTag> {
    let mut e = Encoder::new(b"installed-crossing");
    e.key(base);
    for id in generation { e.key(id); }
    for source in sites { e.address(source); }
    e.span(&allocation);
    e.span(&stack);
    e.seq(actuals, |e, (reg, offset)| { e.u16(reg.0); e.u64(*offset as u64); });
    e.finish()
}

pub fn preservation_key(
    invocation: Key<InvocationTag>,
    proof: Key<ProofTag>,
    protected: &[ByteSpan],
) -> Key<DependencyTag> {
    let mut e = Encoder::new(b"protected-generation");
    e.key(invocation);
    e.key(proof);
    e.seq(protected, Encoder::span);
    e.finish()
}
