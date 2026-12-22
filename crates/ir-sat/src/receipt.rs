//! Checked receipts. Callers must provide the current originals and requested
//! contract again when reopening a package. There is no import of proof tokens.
//!
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn forge(w: wire::ClaimRecord) -> Checked<Executable,Closed> { w.into() }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn forge(e:Evidence<Closed>) -> Evidence<Closed> { Evidence { root:e.root(), ..e } }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! let _ = wire::decode::<Checked<Executable,Closed>>(b"{}");
//! let _ = wire::decode::<Application<'static,Executable,Closed>>(b"{}");
//! let _ = wire::decode::<Preservation>(b"{}");
//! let _ = wire::decode::<ReplayedRun>(b"{}");
//! let _ = wire::decode::<ReplayedCounterexample>(b"{}");
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn wrong(a:&Application<'_,NormalReturns,Closed>) { execute(a); }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn wrong(a:&Application<'_,ByteFrame,Closed>) { execute(a); }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn wrong(a:&Application<'_,Executable,Conditional>, b:&Application<'_,ByteFrame,Conditional>) { execute(a); preserves(b); }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn promote(s:Sample) { let _ = admit(std::path::Path::new("."), &[s]); }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn publish(m:AbstractCountermodel)->ReplayedCounterexample { m.into() }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn sign(w:Witness)->ReplayedRun { w.into() }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn leak(p:Plan, bind:for<'a> fn(&'a Plan)->Application<'a,Executable,Closed>)->Application<'static,Executable,Closed> { bind(&p) }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn confuse(k:Key<ImageTag>)->Key<ClaimTag> { k }
//! fn substitute(k:Key<SubjectTag>)->Key<ProofTag> { k }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! struct Fake(Observation);
//! impl Host for Fake { fn observation(&self)->&Observation { &self.0 } }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn fabricate(spans:Box<[ByteSpan]>)->Preservation { spans.into() }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn mutate(c:&mut Checked<Executable,Closed>) { c.statement().claim().model.function().blocks.clear(); }
//! fn change(p:&mut Plan, a:ir_core::provenance::Address) { p.original(a).unwrap().function().blocks.clear(); }
//! ```
//! Elimination is a private, borrowed invocation capability. Even a checked
//! theorem or an application decision cannot be promoted by a consumer.
//! ```compile_fail
//! use ir_sat::receipt::{BindingDecision, Elimination};
//! fn forge(d: BindingDecision) -> Elimination<'static> { d.into() }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::{CallPlan, Elimination};
//! fn escape(p: CallPlan, issue: for<'a> fn(&'a CallPlan) -> Elimination<'a>)
//!     -> Elimination<'static> { issue(&p) }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn conditional(c: &Checked<Executable, Conditional>) { c.eliminate(); }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn partial(c: &Checked<Executable, Closed>) {
//!     if c.statement().claim().exits.termination == Termination::Partial { c.eliminate(); }
//! }
//! ```
//! ```compile_fail
//! use ir_sat::receipt::*;
//! fn structural(c: &ControlClosure) { c.eliminate(); }
//! ```
//! The positive interfaces retain the borrow, judgment and trust distinctions:
//! ```
//! use ir_sat::receipt::*;
//! fn use_bound<'a>(a:&Application<'a,Executable,Closed>, b:&Application<'a,NormalReturns,Closed>, c:&Application<'a,ByteFrame,Closed>) -> &'a Plan {
//!     let _: &ir_core::ast::Function = execute(a).function();
//!     let _: &Predicate = constrain(b);
//!     let _: &Effects = preserves(c);
//!     let _: &Observation = a.projection().observation();
//!     a.owner()
//! }
//! fn inspect(c:&Checked<Executable,Closed>, s:&Sample, p:&Preservation, r:&ReplayedCounterexample, m:AbstractCountermodel) {
//!     let _: &Evidence<Closed> = c.evidence();
//!     let _: Key<ProofTag> = c.evidence().root();
//!     let _: Key<ClaimTag> = s.claim();
//!     let _: Key<SubjectTag> = c.statement().subject().id();
//!     let _: &[ByteSpan] = p.protected();
//!     let _: &Witness = r.runs().0.witness();
//!     let _: Answer<()> = Answer::Abstract(m);
//! }
//! let m = wire::Manifest {format:wire::PACKAGE.into(),encoding:wire::ENCODING,roots:vec![],nodes:vec![]};
//! assert_eq!(wire::decode::<wire::Manifest>(&wire::encode(&m)?)?,m);
//! # Ok::<(),String>(())
//! ```
pub use ir_analysis::receipt::*;
use ir_core::{
    ast::{Bits, BlockId, Function, RegId},
    provenance::{Address, Site},
    verified::OwnedVerifiedFunction,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
mod admit;
mod bind;
mod interface;
mod stack;
pub use stack::bind_machine;
pub mod frame;
mod transition;
pub(crate) use bind::{Elimination, Snapshot, SiteBinding, return_operand, stack_range_valid};
pub use bind::{BindingDecision, CallPlan, ControlClosure, PathPlan, PathSite, RamHost, RamPlan, Transition};
pub(crate) use bind::RamActivation;
pub(crate) use bind::PathState;
pub use frame::checked_interval;
pub use transition::{ScalarOutput, compile_scalar};
mod evidence;
pub mod environment;
mod host;
mod obligation;
mod replay;
pub use admit::{Plan, admit, admit_with_options, invalidate, proposals, publish, publish_sample, publish_with_options, session};
pub use evidence::*;
pub use host::*;
pub use replay::*;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Refusal {
    ImageMismatch,
    MappingMismatch,
    BodyMismatch,
    AbiMismatch,
    HostMismatch,
    UnprovedGuard,
    UnavailableComplement,
    UnresolvedTarget,
    OpenControl,
    Overlap,
    Capture,
    Retirement,
    UnsupportedOperation,
    UnsupportedObservation,
    UnavailableProof,
    CyclicDependency,
    Budget(&'static str),
    Invalid(String),
    Io(String),
}
impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ImageMismatch => write!(f, "image digest or placement does not match receipt"),
            Self::MappingMismatch => write!(f, "executable mapping does not match receipt"),
            Self::BodyMismatch => write!(f, "decoded function body does not match receipt"),
            Self::AbiMismatch => write!(f, "ABI or register bank does not match receipt"),
            Self::HostMismatch => write!(f, "host contract or observation policy does not match receipt"),
            Self::UnprovedGuard => write!(f, "application guard is not proved"),
            Self::UnavailableComplement => write!(f, "original fallback body is unavailable for guard complement"),
            Self::UnresolvedTarget => write!(f, "call target could not be resolved"),
            Self::OpenControl => write!(f, "control flow is open"),
            Self::Overlap => write!(f, "protected range overlaps a write"),
            Self::Capture => write!(f, "protected value escapes or is captured"),
            Self::Retirement => write!(f, "protected generation is retired or invalidated"),
            Self::UnsupportedOperation => write!(f, "operation is unsupported by receipt verification"),
            Self::UnsupportedObservation => write!(f, "observation is unsupported by receipt verification"),
            Self::UnavailableProof => write!(f, "required proof is unavailable"),
            Self::CyclicDependency => write!(f, "cyclic receipt dependency"),
            Self::Budget(what) => write!(f, "receipt budget exhausted: {what}"),
            Self::Invalid(msg) => write!(f, "invalid receipt: {msg}"),
            Self::Io(msg) => write!(f, "receipt I/O error: {msg}"),
        }
    }
}
impl std::error::Error for Refusal {}
impl From<String> for Refusal {
    fn from(e: String) -> Self {
        Self::Invalid(e)
    }
}
impl From<std::io::Error> for Refusal {
    fn from(e: std::io::Error) -> Self {
        Self::Io(e.to_string())
    }
}

/// Live inputs, not evidence. The proof profile observes every declared
/// register, every mutable byte, the exit, and any monitored stores. No
/// unlisted register read is filled with an invented value.
#[derive(Clone, Debug)]
pub struct Request {
    pub program: Program,
    pub model: Arc<OwnedVerifiedFunction>,
    pub domain: wire::Domain,
    pub method: ExactMethod,
    pub loops: Vec<crate::spec::LoopAnnotation>,
    pub premises: Vec<Axiom>,
    interface: Option<interface::Interface>,
}
impl Request {
    pub fn new(program: Program, model: Function, domain: wire::Domain, method: ExactMethod) -> Result<Self, Refusal> {
        interface::validate_registers(&domain)?;
        if domain.requires.is_some() {
            return Err(Refusal::Invalid("domain preconditions require an interface verification request".into()));
        }
        let model = OwnedVerifiedFunction::verify(model).map_err(|e| Refusal::Invalid(e.to_string()))?;
        Ok(Self {
            program,
            model: Arc::new(model),
            domain,
            method,
            loops: Vec::new(),
            premises: Vec::new(),
            interface: None,
        })
    }
}
fn region(r: &wire::Region) -> Result<crate::spec::Region, Refusal> {
    use crate::spec;
    r.validate().map_err(Refusal::Invalid)?;
    Ok(spec::Region {
        span: r.span,
        bytes: r
            .bytes
            .iter()
            .map(|&(value, free)| spec::Byte { value, free })
            .collect(),
        kind: match r.kind {
            wire::RegionKind::Ram => spec::RegionKind::Ram,
            wire::RegionKind::ObservedRam => spec::RegionKind::ObservedRam,
            wire::RegionKind::ReadOnly => spec::RegionKind::ReadOnly,
            wire::RegionKind::MmioWrite => spec::RegionKind::MmioWrite,
        },
    })
}
#[cfg(test)]
mod tests;
