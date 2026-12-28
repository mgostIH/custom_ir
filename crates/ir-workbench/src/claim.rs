//! Proofs are bound to one live lifted body and its actual control inventory.
//!
//! ```compile_fail
//! use ir_workbench::claim::*;
//! fn strengthen(p: ProvedOnLiftedCfg) -> ProvedOnMachine { p.into() }
//! ```
//! ```compile_fail
//! use ir_workbench::claim::*;
//! fn discharge(c: ConditionalClaim) -> ProvedOnMachine { c.into() }
//! ```
//! ```compile_fail
//! use ir_workbench::claim::*;
//! fn strengthen(v: ir_sat::check::Verdict) -> ProvedOnMachine { v.into() }
//! ```
//! ```compile_fail
//! use ir_workbench::claim::*;
//! fn forge(p: ProvedOnMachine, local: ProvedOnLiftedCfg) -> ProvedOnMachine {
//!     ProvedOnMachine { local, ..p }
//! }
//! ```
//! ```compile_fail
//! use ir_workbench::claim::*;
//! let _ = serde_json::from_str::<ProvedOnMachine>("{}");
//! ```
//! ```compile_fail
//! use ir_workbench::claim::*;
//! fn inject(p: ir_analysis::view::PreparedFunction<'static, 'static>) -> MachineSubject<'static> {
//!     p.into()
//! }
//! ```
//!
//! ```
//! use ir_workbench::claim::*;
//! # fn main() -> Result<(), String> {
//! let function = ir_core::text::parse("fn @demo() -> () { entry: ret }")?;
//! let memory = ir_passes::ReadOnlyImage::new(&[])?;
//! let subject = IrSubject::new(function, None, &memory, false)?;
//! let query = CheckQuery::Reach { block: "bb0" };
//! let result = check_ir(&subject, &query, QueryLimits::default())?;
//! assert!(matches!(result.decision(), Decision::Witnessed(_)));
//! # Ok(()) }
//! ```
//! ```
//! use ir_workbench::claim::*;
//! fn inspect(image: &ir_image::AdmittedImage, entry: ir_core::provenance::Address)
//!     -> Result<CheckResult, String> {
//!     let memory = MachineMemory::new(image, None)?;
//!     let subject = prepare_machine(image, MachinePreparation::new(&memory, entry))
//!         .map_err(|e| e.to_string())?;
//!     check_machine(&subject, &CheckQuery::Reach { block: "bb0" }, QueryLimits::default())
//! }
//! ```
use arch_common::Lifter;
use arch_common::abi::AAPCS;
use arch_common::abi::O32;
use arch_common::registers::gba::THUMB;
use arch_gba::Gba;
use arch_mips::Vr4300;
use gba_image::ExecutableRom;
use ir_analysis::{
    codeptr::Trampoline,
    discover,
    extract::destination,
    frame::{Frame, FrameContract},
    project::Project,
    value::AbsVal,
    view::{CheckContract, CheckDiscovery, ExecutableMap, PreparedFunction},
};
use ir_core::{
    ast::{Bits, BlockId, ContextId, Function, Op, Operand, RegId, Term, ValueId},
    observation::{CommitPoint, ObservationContract},
    provenance::{Address, Provenance, Site},
    text::Names,
};
use ir_image::{AdmittedImage, ImageBytes, LoadedExecutable};
use ir_index::{GuestDataAddr, GuestSite, overlay::PcSelector};
use ir_passes::ReadOnlyImage;
use ir_passes::inline::{CalleeReturn, inline_call, is_acyclic};
use ir_sat::receipt::PathPlan;
use ir_sat::{
    check::{self, BigInt, CheckOptions, Cmp, Rhs, Scope, SiteReachability, Verdict, Witness},
    dep,
    path::{Limits, SolverBudget},
    resolve::PathSatResolver,
    sink,
    symabs::{self, Status},
};
use serde_json::{Value, json};
use std::{
    borrow::Cow,
    collections::{BTreeMap, VecDeque},
    path::Path,
    sync::Arc,
};

pub mod arithmetic;
pub mod caller;
pub mod isa;
mod assertion;
mod bounds;
mod cartridge;
mod cfg;
mod comparison;
mod control;
mod decision;
mod dependency;
mod explain;
mod format;
pub mod parse;
mod prepare;
pub mod projection;
mod reach;
pub mod receipts;
pub mod script;
pub mod publication;
mod sinks;
pub mod snapshot;
mod solve;
#[cfg(test)]
mod tests;

use cfg::{check_alignment, query_block, return_blocks};
pub use cfg::{check_alignment_at, pc_site};
pub use comparison::{
    AxiomSubject, ClosedEquivalence, CompareBlocker, CompareExpectationError, CompareVerdict,
    Comparison, ComparisonBody, ComparisonContract, ComparisonPremise, ConditionalEquivalence,
    EquivalenceRef, Originals, PinnedComparisonMetadata, PinnedComparisonOptions,
    PinnedComparisonResult, PinnedStackSpec, PreparedPinnedComparison, PropertySummary,
    RelationalProofKind, RelationalVerdict, ReplayedDifference, SubjectScope,
    build_pinned_comparison, callee_saved_gprs, compare, compare_axioms, compare_pinned_sealed,
    compare_prepared_pinned, compare_properties, compare_sealed, compare_spec_sealed,
    compare_spec_sealed_with_diagnostics, contract_for_prepared_pinned, expected_pinned_contract,
    prepare_pinned_comparison,
};
pub use isa::{
    IsaCheckOptions, IsaModel, IsaRefusal, IsaSafetyReport, IsaSafetyVerdict, IsaVerdict,
    IsaWitnesses, NonVacuousDispatch, check_isa_safety, check_isa_safety_sealed,
};
use control::{ControlAssessment, ControlInventory, PremiseSet, assess_control};
pub use control::{ControlIssue, OpenControlReason, Premise, machine_return};
pub use decision::*;
pub use explain::{BoundsExplanation, explain_bounds, explain_pruning};
use format::{bounds as render_bounds, literal, shown_block, tactic_steps, witness_entry};
pub use format::{TacticCost, TacticGoal, TacticStep, explain_steps, hex, witness_json};
use parse::{AssertionAtom, Operand2, assertion, dependence_input, register, register_name, resolve_operand, site};
pub use prepare::{
    AuditMemory, MachineMemory, MachinePreparation, PreparationError, audit_boot_ranges, index_placement, prepare_machine,
};
pub use projection::{ApplicationStage, CheckedApplicationProjection, EliminatedSiteNote};
pub use snapshot::{
    AssumesFrozenFetchWindow, FrozenCheckResult, FrozenCompareVerdict, FrozenConditionalClaim,
    FrozenConditionalEquivalence, FrozenDecision, FrozenDivergence, FrozenInconclusive,
    FrozenLocalProof, FrozenStatement, FrozenSubject, FrozenSubjectOptions, FrozenWitnessClaim,
    SnapshotCompareOptions, SnapshotCompareTarget, SnapshotOrigin, SnapshotOriginView,
    check_snapshot, compare_snapshot,
};
use solve::complete_reachability;
pub use solve::{CheckError, QueryBatch, QueryLimits, check_ir, check_machine, check_registers, entry_domains};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Outcome {
    /// Every query is reachable, bounded or proved.
    Holds,
    /// Some query is unreachable or has a counterexample.
    Refuted,
    /// Some query is unknown.
    Unknown,
}

/// A query with its observation site separate from its operands.
/// Names and registers are resolved only after preparing the subject.
#[derive(Debug)]
pub enum CheckQuery<'a> {
    Reach {
        block: &'a str,
    },
    Bounds {
        block: &'a str,
        operand: &'a str,
    },
    Assert {
        block: &'a str,
        clauses: Vec<Vec<AssertionAtom<'a>>>,
    },
    DependsOn {
        block: &'a str,
        operand: &'a str,
        input: &'a str,
    },
    Sink {
        selector: &'a str,
    },
}

impl CheckQuery<'_> {
    pub fn kind(&self) -> CheckKind {
        match self {
            Self::Reach { .. } => CheckKind::Reach,
            Self::Bounds { .. } => CheckKind::Bounds,
            Self::Assert { .. } => CheckKind::Assert,
            Self::DependsOn { .. } => CheckKind::DependsOn,
            Self::Sink { .. } => CheckKind::Sink,
        }
    }
}

/// Shared decoding for the two input spellings: a separate block or BLOCK:QUERY.
#[derive(Clone, Copy)]
pub enum CheckKind {
    Reach,
    Bounds,
    Assert,
    DependsOn,
    Sink,
}

impl CheckKind {
    pub fn parse<'a>(self, block: Option<&'a str>, query: &'a str) -> Result<CheckQuery<'a>, String> {
        let (block, operand) = match (self, block) {
            (Self::Reach, None) => return Ok(CheckQuery::Reach { block: query }),
            (Self::Sink, None) => return Ok(CheckQuery::Sink { selector: query }),
            (Self::Reach | Self::Sink, Some(_)) => return Err("use query alone for reach or sink".into()),
            (_, Some(block)) if block.contains(':') => return Err("expected a single block selector".into()),
            (_, Some(block)) => (block, query),
            (_, None) => site(query)?,
        };
        match self {
            Self::Bounds => Ok(CheckQuery::Bounds { block, operand }),
            Self::Assert => assertion(block, operand).map(|clauses| CheckQuery::Assert { block, clauses }),
            Self::DependsOn => {
                let (operand, input) = operand.split_once(':').ok_or("expected BLOCK:%VALUE:INPUT")?;
                Ok(CheckQuery::DependsOn { block, operand, input })
            }
            Self::Reach | Self::Sink => unreachable!("handled above"),
        }
    }
}
#[derive(serde::Serialize)]
pub struct KeptCall {
    name: String,
    entry: Option<ir_analysis::Pc>,
    pc: Option<ir_analysis::Pc>,
    reason: String,
}

impl std::fmt::Display for KeptCall {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "call to {}", self.name)?;
        if let Some(pc) = self.pc {
            write!(f, " at {:#010x}", pc.1)?;
        }
        write!(f, " kept: {}", self.reason)
    }
}

/// Read-only access for analysis clients. A view is not a subject or proof.
pub struct SubjectData<'i> {
    pub label: String,
    pub entry: Option<Address>,
    pub admission: Option<ir_index::ImageAdmission>,
    pub placement: ir_index::ImagePlacement,
    pub boot_mapping: Option<ir_index::GlobalRegion>,
    pub prepared: PreparedFunction<'i, 'i>,
    pub provenance: std::sync::Arc<Provenance>,
    pub inlined: Vec<String>,
    pub retained: Vec<KeptCall>,
    pub calls: Option<PathPlan>,
    names: Option<Names>,
    trampolines: BTreeMap<BlockId, (RegId, String)>,
}

pub struct MachineSubject<'i> {
    image: &'i AdmittedImage,
    observation: &'static ObservationContract,
    body: SubjectData<'i>,
    control: ControlInventory,
    premises: PremiseSet,
    owner: SubjectOwner,
    aligned: bool,
    mxcsr: bool,
    canonical_inputs: bool,
    address_guard_policy: AddressGuardPolicy,
}

pub struct IrSubject<'i> {
    body: SubjectData<'i>,
    owner: SubjectOwner,
    aligned: bool,
    default_mxcsr: bool,
    address_guard_policy: AddressGuardPolicy,
    /// Optional target ABI/register metadata (never grants `MachineSubject` proof authority).
    abi: Option<&'static arch_common::Abi<'static>>,
    arch: Option<&'static dyn Lifter>,
}

impl<'i> IrSubject<'i> {
    pub fn new(
        function: Function,
        names: Option<Names>,
        memory: &'i ReadOnlyImage<'i>,
        ordinary_ram: bool,
    ) -> Result<Self, String> {
        let label = format!("standalone IR (@{})", function.name);
        let prepared = PreparedFunction::new(Cow::Owned(function), memory, None, ordinary_ram)?;
        let owner = SubjectOwner::new(&prepared);
        Ok(Self {
            owner,
            aligned: false,
            default_mxcsr: false,
            address_guard_policy: AddressGuardPolicy::NotApplicable,
            abi: None,
            arch: None,
            body: SubjectData {
                label,
                prepared,
                names,
                entry: None,
                admission: None,
                placement: Default::default(),
                boot_mapping: None,
                provenance: Default::default(),
                inlined: vec![],
                retained: vec![],
                calls: None,
                trampolines: BTreeMap::new(),
            },
        })
    }
}

impl<'i> std::ops::Deref for MachineSubject<'i> {
    type Target = SubjectData<'i>;
    fn deref(&self) -> &Self::Target {
        &self.body
    }
}

/// Shared query entry point without an optional machine identity.
#[derive(Clone, Copy)]
pub enum Subject<'a, 'i> {
    Machine(&'a MachineSubject<'i>),
    Ir(&'a IrSubject<'i>),
}
impl<'i> std::ops::Deref for Subject<'_, 'i> {
    type Target = SubjectData<'i>;
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Machine(s) => &s.body,
            Self::Ir(s) => &s.body,
        }
    }
}
impl<'a, 'i> Subject<'a, 'i> {
    pub fn machine(self) -> Option<&'a MachineSubject<'i>> {
        match self {
            Self::Machine(s) => Some(s),
            Self::Ir(_) => None,
        }
    }
    fn owner(self) -> &'a SubjectOwner {
        match self {
            Self::Machine(s) => &s.owner,
            Self::Ir(s) => &s.owner,
        }
    }
    fn abi(self) -> Option<&'static arch_common::Abi<'static>> {
        match self {
            Self::Machine(s) => Some(s.image.abi()),
            Self::Ir(s) => s.abi,
        }
    }
    fn arch(self) -> Option<&'static dyn Lifter> {
        match self {
            Self::Machine(s) => Some(s.arch()),
            Self::Ir(s) => s.arch,
        }
    }
    fn aligned(self) -> bool {
        match self {
            Self::Machine(s) => s.aligned,
            Self::Ir(s) => s.aligned,
        }
    }
    fn default_mxcsr(self) -> bool {
        match self {
            Self::Machine(s) => s.mxcsr,
            Self::Ir(s) => s.default_mxcsr,
        }
    }
    fn address_guard_policy(self) -> AddressGuardPolicy {
        match self {
            Self::Machine(s) => s.address_guard_policy,
            Self::Ir(s) => s.address_guard_policy,
        }
    }
}
impl SubjectData<'_> {
    pub fn uses_receipts(&self) -> bool {
        self.calls.is_some()
    }
}
impl MachineSubject<'_> {
    pub fn image(&self) -> &AdmittedImage {
        self.image
    }
    pub fn arch(&self) -> &'static dyn Lifter {
        match self.image.bytes() {
            ImageBytes::Gba { .. } => &Gba,
            ImageBytes::N64(_) => &Vr4300,
            ImageBytes::Elf(_) | ImageBytes::Pe(_) => &arch_x86::X86,
        }
    }
    pub fn resolve_query_block(&self, text: &str) -> Result<BlockId, String> {
        if text.starts_with("0x") {
            return pc_site(
                &self.provenance,
                self.prepared.facts(),
                guest_site(self.image.abi(), text)?,
            )
            .map(|(block, _)| block);
        }
        let scope = Scope::new(&self.prepared, Limits::default());
        let frame = if text == "return" {
            self.return_frame().ok()
        } else {
            self.prepared.frame()
        };
        query_block(&scope, text, None, frame, !self.inlined.is_empty())
    }
}
fn guest_site(abi: &arch_common::Abi<'_>, text: &str) -> Result<GuestSite, String> {
    GuestSite::resolve(
        abi,
        PcSelector::parse(text).ok_or_else(|| format!("invalid PC {text:?}"))?,
    )
}
