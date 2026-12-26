//! Whole-program streaming analysis and its compact, image-specific index.
//! No lifted program or analysis graph is needed to query a written index.
//! [`whole`] builds summaries one strongly connected region at a time; this
//! module defines the gzipped NDJSON wire schema; [`driver`] is the CLI glue.
pub mod audit;
mod compact;
mod coordinates;
pub use coordinates::{GuestCodePc, GuestDataAddr, GuestSite};
mod dispatch;
pub use dispatch::DispatchTable;
pub use dispatch::word_format as pointer_word_format;
pub mod display;
mod edge;
pub use edge::EdgeKind;
pub mod driver;
mod flow_loss;
pub use flow_loss::{FlowLoss, LossReceiver, ReceiverKind};
mod globals;
pub use globals::{FieldCoordinate, MatchKind};
pub use semantic::{AdmissionCapabilities, AdmissionRejection, AdmittedNumeric, Capability, IdentityMismatch, NumericAdmission, NumericRejection, RegisterContext};
mod indirect_reason;
pub use indirect_reason::IndirectReason;
pub use ir_analysis::codeptr::flow::{BudgetKind, FlowRejection};
mod installed;
pub use installed::{CapturedCrossing, CapturedRead, InstalledLoad, InstalledMode, InstalledProducer, Installation, LiveCall};
mod numeric;
pub use numeric::{CallerRanges, EntryCoverage, EntryWitness, ReturnRange};
mod field_deps;
pub use field_deps::{FieldDep, FieldRef, Mutation, MAX_FIELD_DEPS};
pub mod overlay;
mod query;
pub use query::{CalleeView, ExactLabel, FILTERED_QUERY_OPTIONS, ImageWordProbe, LiteralJoinIndex, MAX_QUERY_HOPS, MAX_TOUCH_LANDMARKS, QueryRequest, ReferencePoint, SlotCandidate, SlotCandidateTier, ValidatedQuery};
pub mod scorecard;
mod semantic;
mod ownership;
pub use ownership::{FieldBase, FieldKey, WriterAccounting, WriterCoverage, FatPointer, PairSource};
pub use semantic::{AnalysisAssumptions, BootMemory, ElfPlacement, EntryIdentity, ExecutionMode, ImageAdmission, ImagePlacement, LinkedCapturedHelper, MemoryBusPolicy, MxcsrAssumption, PeLoaderModel, PltGotModel, RelroModel, SemanticContract, SnapshotView};
mod session;
pub use session::{QueryPresentation, WorkspaceSession};
pub mod symbol;
pub mod trace;
mod validate;
use validate::{LinkedWindows, valid_arithmetic, validate_boundary, validate_authority, validate_static_components};
pub mod whole;
pub mod summary;
pub use summary::PublishedSummary;
use summary::{ComponentSummary, JoinedEvidence, ReadAuthority};

use ir_analysis::stride::AddressArithmetic;
pub use ir_analysis::Pc;
use ir_analysis::project::Annotations;
pub use ir_analysis::effects::{RelativePlaces, UnknownCause, UnknownCauses};
pub use ir_analysis::memory::{GlobalFootprint, GlobalRegion, GlobalSpan};
use ir_core::ast::Width;
use serde::{Deserialize, Serialize};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    io::{BufRead, Write},
    ops::Range,
};

/// Architecture-specific name lookup for a known absolute access, with no inference
/// about accesses the caller does not recognize.
pub type HardwareLookup<'a> = dyn Fn(u64, Width) -> Option<String> + 'a;

/// Describes static ABI evidence, not an executable rewrite or a closed-world claim.
pub const CALL_FACT_SCOPE: &str = "callee specialization uses a proved call-site constant or range, never a precondition on all callers of the callee; must-overwrite describes normal returns; caller-dead concerns known callers only; via_call fields witness nonrepeating direct call paths of at most eight hops, not exhaustive effects: each places a callee operation at the value a register holds at the call, whether or not that register is a real argument or that operation executes for this caller; return facts describe modeled normal returns in their stated scope under the recorded ABI and contracts; caller argument values describe known direct call sites only";

pub const RANGE_SPECIALIZED_SCOPE: &str = "callee summaries used where a call site proves their entry range, not a bound for all callers of those callees";

/// Prefix of diagnostics that mark a function's `via_call` evidence as truncated:
/// a dedicated budget or the per-function witness cap omitted some witnesses.
pub const VIA_CALL_TRUNCATED: &str = "via_call evidence truncated";

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Header {
    pub semantic_contract: SemanticContract,
    pub contracts: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Index {
    pub header: Header,
    pub functions: Vec<PublishedSummary>,
    pub objects: Vec<ObjectName>,
    pub annotations: Annotations,
    /// Schema of a read snapshot, or zero for an in-memory build. Writing
    /// always uses [`CURRENT_SCHEMA_VERSION`].
    pub version: u32,
    /// Additional text symbols for presentation only, sorted by name and PC.
    /// These are neither external entry points nor library bindings.
    pub function_aliases: Vec<(String, Pc)>,
    /// Genuine image exports, optionally with summaries for linking.
    pub exports: Option<ExportTable>,
    /// Validated dependency layouts used by this index's re-exports or dispatch sites.
    pub linked_dispatch: Vec<DispatchTable>,
    /// Relocated dependency function entries witnessing the linked table targets.
    pub linked_dispatch_entries: Vec<Pc>,
    /// What each component of the build left behind, for a later build to
    /// replay (V14, `--index-reusable`, `--reuse-index`).
    pub reuse: Option<ReuseTable>,
}

#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ObjectName {
    pub base: u64,
    /// A zero-size symbol is a label, not evidence of an extent.
    pub size: u64,
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub provenance: Option<ObjectProvenance>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObjectProvenance {
    Elf,
    ElfImport,
    PeImport,
    Rtti,
    Export,
}

impl ObjectProvenance {
    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Elf | Self::ElfImport => "ELF",
            Self::PeImport => "PE",
            Self::Rtti => "RTTI",
            Self::Export => "export",
        }
    }
}

impl ObjectName {
    pub(crate) fn import_entry(&self) -> Option<Pc> {
        matches!(self.provenance, Some(ObjectProvenance::ElfImport | ObjectProvenance::PeImport))
            .then_some(Pc(arch_common::registers::x86::LONG.0, self.base))
    }
    fn end(&self) -> u128 {
        u128::from(self.base) + u128::from(self.size)
    }
}


pub const MAX_DATA_REFS: usize = 256;
pub const MAX_CALL_SITE_ARGS: usize = 8;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DataRef {
    pub addr: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<Pc>,
}

/// What a returned address is measured from.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PlaceRoot {
    /// The constant address `base`. Address zero is the null pointer.
    Constant,
    /// The function's own entry value of `register`.
    EntryRegister,
    /// What a word load left from the pointer cell at the constant address `base`.
    LoadedWord,
    /// What a word load left from the pointer cell `through` describes.
    LoadedThrough,
}

/// Path segments a returned address may have been read through, a
/// `LoadedWord` root counting as one (V8 had at most two segments).
pub const MAX_PLACE_LOADS: usize = ir_analysis::effects::MAX_LOAD_DEPTH;

/// One pointer cell a [`PlaceRoot::LoadedThrough`] address was read through:
/// at `offset` from its own root, or with a nonzero `step` some cell of the
/// unbounded sequence from there. Its root is `LoadedThrough` only for a cell
/// addressed from the pointer read at the cell before it (schema V9).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PlaceCell {
    pub root: PlaceRoot,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub base: u64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub register: u16,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub offset: i64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub step: u64,
    /// As [`ReturnPlace::word`], for the address of the cell.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub word: u16,
    /// Width of the word read there.
    pub bits: u16,
    /// Width of the word loaded at `base` when the root is `LoadedWord`.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub loaded_bits: u16,
    /// The word is reached by one or more successive loads using this cell
    /// displacement and arithmetic (schema V13).
    #[serde(default, skip_serializing_if = "is_false")]
    pub repeated: bool,
}

/// One place a returned address may be: `offset` from its root, or with a
/// nonzero `stride` any element of the sequence from there, of an index in
/// `bounds` when it has them.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReturnPlace {
    pub root: PlaceRoot,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub base: u64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub register: u16,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub offset: i64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub stride: i64,
    /// Nonzero when the displacement and index are added in this many low
    /// bits of the root and the sum is sign-extended.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub word: u16,
    /// Width of the word loaded at `base` when the root is `LoadedWord`.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub loaded_bits: u16,
    /// The cell the address was read from, for a `LoadedThrough` root.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub through: Option<PlaceCell>,
    /// The cells read before `through`, first first, when its own root is
    /// `LoadedThrough` (schema V9).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inner: Vec<PlaceCell>,
    /// Inclusive bounds on the index of `stride` (schema V9).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bounds: Option<(u64, u64)>,
}

impl ReturnPlace {
    /// The stored chain, in the order the cells are read.
    pub fn cells(&self) -> impl Iterator<Item = &PlaceCell> + Clone {
        self.inner.iter().chain(&self.through)
    }
}

/// One regular-path may-access region of a function's modeled summary.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegularAccess {
    pub write: bool,
    pub bits: u16,
    pub place: ReturnPlace,
}

/// Places kept per returned register: more than the analysis tracks at once.
pub const MAX_RETURN_PLACES: usize = 8;

/// The address `register` holds at every modeled return is at one of
/// `places`: sorted, distinct, never empty.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReturnOrigin {
    pub register: u16,
    pub places: Vec<ReturnPlace>,
}

/// At every modeled return `register` holds an unsigned remainder by the
/// value `divisor` had at entry: below that value wherever it is not zero.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReturnRemainder {
    pub register: u16,
    pub divisor: u16,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scoped: Option<ir_analysis::value::ScopedRemainder>,
}

impl From<&ir_analysis::value::RemainderClaim> for ReturnRemainder {
    fn from(claim: &ir_analysis::value::RemainderClaim) -> Self {
        Self { register: claim.register, divisor: claim.divisor, scoped: Some(claim.scoped.clone()) }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RemainderUse {
    pub block: u32,
    pub callee: Pc,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub divisor_value: Option<u32>,
    pub claim: ir_analysis::value::RemainderClaim,
}

/// A store postcondition at a displacement from an entry register, holding
/// wherever that address is a multiple of the field's size in plain RAM (one
/// address per byte, keeping what is written): a bus may round an unaligned
/// access down, a mirror gives a byte a second address, and a device or
/// save-chip region need not keep every byte. `value` uses the same bounds
/// encoding as a register fact, with the destination register and the width
/// of the store; `places` describes the payload.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OutWrite {
    pub register: u16,
    /// When present, `register` is a result: the write holds only when the
    /// result is nonzero and then within this many fresh bytes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub return_min_bytes: Option<u64>,
    pub offset: i64,
    pub bits: u16,
    #[serde(default, skip_serializing_if = "is_false")]
    pub big_endian: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub value: Option<RegisterFact>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub places: Vec<ReturnPlace>,
    /// Linked table coordinate, never interpreted as a guest numeric value.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dispatch_table: Option<u64>,
}

/// One register's abstract value: inclusive unsigned and two's-complement
/// bounds and masks of bits known zero and known one, all in `bits` bits.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegisterFact {
    pub register: u16,
    pub bits: u16,
    pub unsigned: (u64, u64),
    pub signed: (i64, i64),
    #[serde(default, skip_serializing_if = "is_zero")]
    pub known_zero: u64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub known_one: u64,
}

impl RegisterFact {
    pub fn new(register: u16, value: ir_analysis::value::AbsVal) -> Option<Self> {
        let (zero, one) = value.known_bits()?;
        Some(Self { register, bits: value.width().bits(), unsigned: value.unsigned()?, signed: value.signed()?,
            known_zero: zero, known_one: one })
    }
}

/// Distinct exact constants kept per caller-argument register.
pub const MAX_ARGUMENT_CONSTANTS: usize = 16;
/// Distinct pointer origins kept per caller-argument register.
pub const MAX_ARGUMENT_ORIGINS: usize = 8;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallerArgument {
    pub register: u16,
    /// Reachable known direct call sites observed for this register.
    pub sites: u32,
    /// The join over all of those sites; absent when a site's value is
    /// untracked or the sites disagree on the register's width.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub value: Option<RegisterFact>,
    /// Distinct exact constants among the sites, ascending, at most
    /// [`MAX_ARGUMENT_CONSTANTS`].
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub constants: Vec<u64>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub constants_truncated: bool,
    /// Sites whose value is not one exact constant.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub nonconstant_sites: u32,
    /// Distinct origins of non-constant values, at most [`MAX_ARGUMENT_ORIGINS`].
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub origins: Vec<ArgumentOrigin>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub origins_truncated: bool,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OriginKind {
    /// The pointer-width word loaded from the cell at `base`, plus `offset`.
    LoadedWord,
    /// The caller's own entry value of `register`, plus `offset`: a forwarded parameter.
    CallerParameter,
    /// A constant distance from the caller's entry stack pointer: an address in
    /// its frame, live or already released, or in its own caller's.
    CallerFrame,
    /// An element address of a strided sequence whose zero-index address is
    /// `base`. Kept only for registers the callee's types use as a pointer:
    /// elsewhere the same sum is index arithmetic on a scalar. The element
    /// kinds sort last, so the origin cap drops them first.
    GlobalElement,
    /// An element address of a strided sequence in the pointee of the cell at
    /// `base`, under the same condition.
    CellElement,
}

/// Where a non-constant argument value came from at known call sites.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArgumentOrigin {
    pub kind: OriginKind,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub base: u64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub register: u16,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub offset: i64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub stride: i64,
    /// Nonzero when the displacement and index are added in this many low
    /// bits of the base and the sum is sign-extended: the value is the base
    /// plus the displacement only while that sum stays inside the word's
    /// signed range.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub word: u16,
    /// Inclusive index bounds joined over the sites, when every site has them.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bounds: Option<(u64, u64)>,
    pub sites: u32,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SiteKind { ComputedCall, TrampolineCall, IndirectJump }

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SiteOrigin { Constant, Table, TableRun, Field, Param, Unclassified }

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Completeness { Exhaustive, Corroborated, Open }

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IndirectRecord {
    /// Canonical origin or residual block, absent if discovery folded it away.
    pub block: Option<u32>,
    pub source: Option<Pc>,
    pub kind: SiteKind,
    pub origin: SiteOrigin,
    pub completeness: Completeness,
    /// Base of the memory location from which a field or table target was loaded.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub location: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<IndirectReason>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub targets: Vec<Pc>,
    #[serde(default, skip_serializing_if = "IndirectEvidence::is_empty")]
    pub evidence: IndirectEvidence,
}

impl IndirectRecord {
    /// An exhaustive residual bounds the transfer but need not prove every
    /// guard. Source-only edges cannot disambiguate canonical transfers.
    pub fn statically_supports<'a>(&self, target: Pc, mut calls: impl Iterator<Item = &'a CallEdge>,
        mut siblings: impl Iterator<Item = &'a Self>) -> bool {
        if let Some(proof) = &self.evidence.derivation {
            return match proof {
                TargetDerivation::All | TargetDerivation::FoldedCall => self.targets.binary_search(&target).is_ok(),
                TargetDerivation::Subset(targets) => targets.binary_search(&target).is_ok(),
            };
        }
        self.targets.contains(&target) && (self.evidence.writers.iter().any(|w| w.target == target)
            || !siblings.any(|s| s.source == self.source && !std::ptr::eq(s, self))
                && calls.any(|edge| Some(edge.source) == self.source && edge.target == target
                    && (edge.kind.indirect_confidence().is_some() || match self.kind {
                        SiteKind::ComputedCall => edge.kind == EdgeKind::StaticCall,
                        SiteKind::IndirectJump => matches!(edge.kind, EdgeKind::StaticLocal | EdgeKind::SatLocal | EdgeKind::ResolverLocal),
                        SiteKind::TrampolineCall => false,
                    })))
    }

    pub(crate) fn supports_receiver_scan(&self, scan: ReceiverScan) -> bool {
        let e = &self.evidence;
        self.completeness == Completeness::Corroborated && self.origin == SiteOrigin::TableRun
            && self.kind != SiteKind::TrampolineCall && self.source.is_some()
            && matches!(e.derivation, Some(TargetDerivation::All))
            && e.slot.is_some_and(|s| s.offset >= 0 && s.vptr.is_some())
            && !e.conditions.open_call_preservation && !e.conditions.initial_data_section
            && !e.scan_incomplete && !e.target_set_incomplete
            && e.boot_memory.is_none() && e.linked_table.is_none() && e.writer_accounting.is_none()
            && !self.targets.is_empty() && (scan != ReceiverScan::StructuralLeaf || self.targets.len() == 1)
            && self.targets.iter().all(|target| e.writers.iter().any(|w| w.target == *target))
            && e.writers.iter().all(|w| !w.conditions.open_call_preservation && self.targets.contains(&w.target))
    }

    /// Direct shape witnesses use signed object-relative offsets in `FieldWriter::base`.
    pub fn writer_uses_shape_offset(&self) -> bool {
        // Immutable parameter-table candidates have no store witnesses. Any
        // writers alongside them come from the shape callback join.
        self.reason == Some(IndirectReason::ShapeScopedCallbackField)
            || self.evidence.writer_accounting.is_some_and(|a| matches!(a.field.base, FieldBase::Object(_) | FieldBase::Vtable(_)))
            || (self.evidence.parameter_table.is_some() && self.evidence.slot.is_none())
    }
}

/// Import binding in the caller, with the export, installation and table
/// addresses all in one relocated library window.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinkedStamp {
    pub binding: Pc,
    pub entry: Pc,
    pub stamp: ir_analysis::codeptr::flow::Stamp,
}

/// Classification is explicit at the boundary: an exclusive certificate
/// never silently becomes an ordinary conditional installation.
pub enum ExportLane<T> { Ordinary, Fresh(T) }

impl LinkedStamp {
    /// Relocate every coordinate through one exporter placement, and require
    /// the corresponding relocated prefix before admitting either lane.
    pub fn place(binding: Pc, flow: &ir_analysis::codeptr::flow::ExportFlow, stamp: ir_analysis::codeptr::flow::Stamp,
        p: ir_analysis::effects::Placement, tables: &BTreeMap<u64, DispatchTable>, abi: &arch_common::Abi<'_>)
        -> Option<(Self, ExportLane<ir_analysis::memory::Freshness>)> {
        let place = |pc: Pc| {
            if !(p.start..p.end).contains(&pc.1) { return None; }
            Some(Pc(pc.0, p.window.checked_add(pc.1 - p.start)?))
        };
        let stamp = ir_analysis::codeptr::flow::Stamp {
            writer: place(stamp.writer)?, store: place(stamp.store)?, table: place(Pc(0, stamp.table))?.1, ..stamp
        };
        let table = tables.get(&stamp.table)?;
        if table.base != stamp.table || !table.flow_prefix(abi.pointer_width.bits(), None) { return None; }
        let linked = Self { binding, entry: place(flow.entry)?, stamp };
        let lane = if let Some(mut origin) = flow.fresh.clone() {
            if !origin.valid_escape() || !origin.escape_in_window(p.start, p.end) || !origin.contains_slot(stamp.offset) { return None; }
            origin.allocator = place(origin.allocator)?;
            if let Some(e) = &mut origin.fresh_except_escaped_to {
                for publication in &mut e.publications {
                    publication.cell = place(Pc(0, publication.cell))?.1;
                    publication.writer = place(publication.writer)?;
                    publication.store = place(publication.store)?;
                }
                for step in &mut e.calls {
                    step.caller = place(step.caller)?;
                    step.source = place(step.source)?;
                    step.callee = place(step.callee)?;
                }
                if !origin.valid_escape() { return None; }
            }
            if !origin.valid_for(abi) { return None; }
            ExportLane::Fresh(origin)
        } else { ExportLane::Ordinary };
        Some((linked, lane))
    }
}

/// Independent positive witnesses on this exact owner, block and transfer.
/// `All` compresses the common case of an entirely static inventory. An
/// empty subset is intentional when discovery only admitted trace guards.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TargetDerivation {
    All,
    FoldedCall,
    Subset(Vec<Pc>),
}

/// Completed receiver-specific search, independent of display text and of
/// whether additional duplicate writer witnesses fit the display budget.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ReceiverScan { Scoped, StructuralLeaf }

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReceiverScope {
    pub block: u32,
    pub source: Pc,
    pub kind: SiteKind,
    pub scan: ReceiverScan,
    pub slot: DispatchSlot,
    /// Reaching local installation, or an incoming receiver independently
    /// witnessed by the dispatching method's own table memberships.
    pub installation: Option<FreshStore>,
    pub words: Vec<(u64,Pc)>,
}

/// Additive, strictly non-excluding witness tying a secondary vptr store to a
/// primary vptr store of the same complete RTTI type and nonvirtual hierarchy.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SecondaryRttiWitness {
    pub primary_table: u64,
    pub secondary_table: u64,
    pub primary_store: (Pc, u32, usize),
    pub secondary_store: (Pc, u32, usize),
    pub constructor: Pc,
    pub displacement: i64,
    pub type_descriptor: u64,
    pub target: Pc,
    #[serde(default, skip_serializing_if = "CodePtrConditions::is_empty")]
    pub conditions: CodePtrConditions,
}

/// Supplemental provenance, not a proof of target-set completeness.
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IndirectEvidence {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub derivation: Option<TargetDerivation>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub receiver_scan: Option<ReceiverScan>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub writer_accounting: Option<WriterAccounting>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fat_pointer: Option<FatPointer>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub boot_memory: Option<BootMemory>,
    /// Exact pointer-producing memory instruction, distinct from the transfer.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub load_source: Option<Pc>,
    #[serde(default, skip_serializing_if = "CodePtrConditions::is_empty")]
    pub conditions: CodePtrConditions,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parameter_table: Option<ParameterTable>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub writers: Vec<FieldWriter>,
    /// A retained installation represents alternatives, including initial
    /// table providers with no store PC. It does not prove a unique store.
    #[serde(default, skip_serializing_if = "is_false")]
    pub installation_witnesses_coalesced: bool,
    /// Distinct placements (or direct field writer keys) beyond the site cap.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub placement_witnesses_omitted: u32,
    /// Work or function-wide witness allowance exhausted, not a site cap.
    #[serde(default, skip_serializing_if = "is_false")]
    pub scan_incomplete: bool,
    /// Candidate enumeration or publication exhausted a target allowance.
    #[serde(default, skip_serializing_if = "is_false")]
    pub target_set_incomplete: bool,
    /// The dispatch slot a table-run target was read from, when the site is one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slot: Option<DispatchSlot>,
    /// The table selected by this load of a linked initializer's write, in
    /// its library window. `slot` and `targets` describe the selected word.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub linked_table: Option<u64>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub linked_exports: Vec<LinkedStamp>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub installed: Option<Box<InstalledLoad>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fresh: Option<ir_analysis::memory::Freshness>,
    /// Additive, strictly non-excluding secondary-vptr RTTI corroboration witnesses.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub secondary_rtti: Vec<SecondaryRttiWitness>,
}

impl IndirectEvidence {
    /// Necessary (not sufficient) for a unique installation or a complete
    /// observed-writer inventory. Never implies exhaustiveness.
    pub fn full_writer_inventory(&self) -> bool {
        !self.installation_witnesses_coalesced && self.placement_witnesses_omitted == 0
            && !self.scan_incomplete && !self.target_set_incomplete
    }

    pub fn write_limits(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        if self.installation_witnesses_coalesced { write!(out, " (installations coalesced)")?; }
        if self.placement_witnesses_omitted != 0 {
            write!(out, " (placement witnesses omitted: {})", self.placement_witnesses_omitted)?;
        }
        if self.scan_incomplete { write!(out, " (scan incomplete)")?; }
        if self.target_set_incomplete { write!(out, " (target set incomplete)")?; }
        Ok(())
    }

    fn is_empty(&self) -> bool {
        self.derivation.is_none() && self.receiver_scan.is_none() && self.writer_accounting.is_none()
            && self.fat_pointer.is_none()
            && self.load_source.is_none() && self.boot_memory.is_none() && self.conditions.is_empty()
            && self.parameter_table.is_none() && self.writers.is_empty() && self.full_writer_inventory()
            && self.slot.is_none() && self.linked_table.is_none() && self.linked_exports.is_empty() && self.fresh.is_none()
            && self.installed.is_none() && self.secondary_rtti.is_empty()
    }
}

/// A call through `*(*(object + vptr) + offset)`: the slot's byte offset in
/// its table, and the table pointer's offset in the object when a constant.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DispatchSlot {
    pub offset: i64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vptr: Option<i64>,
}

impl DispatchSlot {
    /// The table a slot address belongs to, if the placement does not wrap.
    pub fn table(&self, slot: u64) -> Option<u64> {
        slot.checked_sub_signed(self.offset)
    }
}

impl std::fmt::Display for DispatchSlot {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let signed = |v: i64| if v < 0 { format!("-{:#x}", v.unsigned_abs()) } else { format!("+{v:#x}") };
        write!(out, "slot={}", signed(self.offset))?;
        match self.vptr {
            Some(vptr) => write!(out, " vptr={}", signed(vptr)),
            None => write!(out, " vptr=?"),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CodePtrConditions {
    #[serde(default, skip_serializing_if = "is_false")]
    pub open_call_preservation: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub stack_frame: bool,
    /// A contributing store, argument or table base was found in a row that
    /// rests on a function body the project declares (schema V8).
    #[serde(default, skip_serializing_if = "is_false")]
    pub declared_body: bool,
    /// Until escape, an allocation can only be accessed via a derived reference.
    #[serde(default, skip_serializing_if = "is_false")]
    pub fresh_unaliased: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub observed_vptr_stability: bool,
    /// A contribution was found using a receipt proved against the lifted code (schema V12).
    #[serde(default, skip_serializing_if = "is_false")]
    pub proved_receipt: bool,
    /// A contribution was found in a row resting on another image's
    /// exported summary (schema V14).
    #[serde(default, skip_serializing_if = "is_false")]
    pub linked_library: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub initial_data_section: bool,
}

impl CodePtrConditions {
    pub fn is_empty(&self) -> bool {
        !self.abi() && !self.declared_body && !self.fresh_unaliased && !self.proved_receipt && !self.linked_library
            && !self.initial_data_section && !self.observed_vptr_stability
    }

    /// Conditional on the ABI: these make an edge `indirect:abi`.
    pub fn abi(&self) -> bool { self.open_call_preservation || self.stack_frame }
}

impl std::fmt::Display for CodePtrConditions {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str(match (self.open_call_preservation, self.stack_frame) {
            (true, true) => "ABI-conditional (open-call preservation, stack frame)",
            (true, false) => "ABI-conditional (open-call preservation)",
            (false, true) => "ABI-conditional (stack frame)",
            (false, false) => "",
        })?;
        if self.declared_body {
            if self.abi() { out.write_str("; ")?; }
            out.write_str("declared-contract (found in a row resting on a declared body)")?;
        }
        if self.proved_receipt {
            if self.abi() || self.declared_body { out.write_str("; ")?; }
            out.write_str("proved-receipt (found in a row using a proved receipt)")?;
        }
        if self.linked_library {
            if self.abi() || self.declared_body || self.proved_receipt { out.write_str("; ")?; }
            out.write_str("linked-library (found in a row resting on a linked library's summary)")?;
        }
        if self.initial_data_section {
            if self.abi() || self.declared_body || self.proved_receipt || self.linked_library { out.write_str("; ")?; }
            out.write_str("initial_data_section_not_exhaustive (candidate from writable initial data section)")?;
        }
        if self.fresh_unaliased {
            if self.abi() || self.declared_body || self.proved_receipt || self.linked_library || self.initial_data_section { out.write_str("; ")?; }
            out.write_str("fresh_unaliased (unrelated addresses and calls cannot access the unescaped allocation)")?;
        }
        if self.observed_vptr_stability {
            if !(Self { observed_vptr_stability:false, ..*self }).is_empty() { out.write_str("; ")?; }
            out.write_str(installed::PREMISE)?;
        }
        Ok(())
    }
}

impl From<ir_analysis::codeptr::Conditions> for CodePtrConditions {
    fn from(value: ir_analysis::codeptr::Conditions) -> Self {
        Self { open_call_preservation: value.open_call_preservation, stack_frame: value.stack_frame, ..Self::default() }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParameterTable {
    pub register: u16,
    pub offset: i64,
    pub stride: i64,
    /// `(input low bits, result bits, sign-extend)` before the address sum.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_conversion: Option<(u16, u16, bool)>,
    /// `(inner word bits, outer displacement)` if the address sum is sign extended.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sign_extended_sum: Option<(u16, i64)>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FreshStore {
    pub block: u32,
    pub instruction: usize,
    pub source: Pc,
    pub table: u64,
    pub receiver_offset: i64,
}

impl FreshStore {
    fn key(&self) -> (u32, usize, i64) { (self.block, self.instruction, self.receiver_offset) }
}

impl IndirectRecord {
    fn fresh_writer(&self) -> Option<(Pc, FreshStore)> {
        self.evidence.fresh.as_ref()?;
        let [w] = self.evidence.writers.as_slice() else { return None };
        let offset = u64::try_from(self.evidence.slot?.offset).ok()?;
        Some((w.function, FreshStore { block: w.block, instruction: w.instruction, source: w.source?,
            receiver_offset: self.evidence.slot?.vptr?, table: w.base.checked_sub(offset)? }))
    }
}

/// A store contributing one candidate. A parameter store uses an observed
/// argument value at a known call, not a claim about all of its invocations.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FieldWriter {
    pub function: Pc,
    pub source: Option<Pc>,
    pub block: u32,
    pub instruction: usize,
    pub target: Pc,
    pub base: u64,
    pub stride: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub count: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parameter: Option<u16>,
    #[serde(default, skip_serializing_if = "CodePtrConditions::is_empty")]
    pub conditions: CodePtrConditions,
}

/// A row-local index into `summary::LocalFacts::shapes`.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ShapeRef(pub u32);

impl std::fmt::Display for ShapeRef {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "S{}", self.0)
    }
}

fn is_unknown_scalar(scalar: &PortScalar) -> bool {
    matches!(scalar, PortScalar::Unknown)
}

#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PortScalar {
    #[default]
    Unknown,
    Integer,
    Signed,
    Unsigned,
    Pointer,
    CodePointer,
    Float32,
    Float64,
    Boolean,
    Conflict(Vec<ir_analysis::Tag>),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PortTransferUse {
    pub origin: ir_analysis::Origin,
    pub usage: ir_analysis::model::TransferUse,
}

impl std::fmt::Display for PortTransferUse {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, " [{}", self.usage)?;
        if let Some(image) = self.origin.image {
            write!(out, " linked({image})")?;
        }
        write!(out, " @ {:#x}/ctx{}/", self.origin.function.pc, self.origin.function.context.0)?;
        match self.origin.site {
            ir_core::provenance::Site::Inst(b, i) => write!(out, "b{}.i{i}", b.0)?,
            ir_core::provenance::Site::Term(b) => write!(out, "b{}.term", b.0)?,
        }
        if let Some(address) = self.origin.address {
            write!(out, " (guest {:#x}/ctx{})", address.pc, address.context.0)?;
        }
        out.write_str("]")
    }
}

/// A register's inferred type stored in pure structured form.
/// `Display` and predicate methods derive from these fields without string caching.
#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PortType {
    #[serde(default, skip_serializing_if = "is_unknown_scalar")]
    pub scalar: PortScalar,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub width: Option<u16>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub shape: Option<ShapeRef>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub offset: Option<i64>,
    /// Source PCs of computed transfers through this type in the current function.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub local_transfers: Vec<Pc>,
    /// Transfer-use annotations for code-pointer ports.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub transfer_uses: Vec<PortTransferUse>,
}

impl PortType {
    pub fn is_pointer(&self) -> bool {
        matches!(self.scalar, PortScalar::Pointer)
    }

    pub fn is_code(&self) -> bool {
        matches!(self.scalar, PortScalar::CodePointer)
    }

    pub fn plain_shape_ref(&self) -> Option<ShapeRef> {
        self.shape.filter(|_| self.offset.is_none())
    }
}

impl std::fmt::Display for PortType {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let bits = |out: &mut std::fmt::Formatter<'_>, prefix: &str, unknown: &str| match self.width {
            Some(width) => write!(out, "{prefix}{width}"),
            None => out.write_str(unknown),
        };
        match &self.scalar {
            PortScalar::Unknown => bits(out, "bits", "unknown")?,
            PortScalar::Integer => bits(out, "bits", "integer")?,
            PortScalar::Signed => bits(out, "s", "signed")?,
            PortScalar::Unsigned => bits(out, "u", "unsigned")?,
            PortScalar::Pointer => out.write_str("ptr")?,
            PortScalar::CodePointer => out.write_str("code")?,
            PortScalar::Float32 => out.write_str("f32")?,
            PortScalar::Float64 => out.write_str("f64")?,
            PortScalar::Boolean => out.write_str("bool")?,
            PortScalar::Conflict(tags) => {
                out.write_str("conflict(")?;
                for (i, tag) in tags.iter().enumerate() {
                    if i != 0 { out.write_str("|")?; }
                    write!(out, "{tag:?}")?;
                }
                out.write_str(")")?;
            }
        }
        for usage in &self.transfer_uses {
            write!(out, "{usage}")?;
        }
        if let Some(shape) = self.shape {
            write!(out, " -> {shape}")?;
            if let Some(offset) = self.offset {
                write!(out, "{offset:+}")?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Shape {
    #[serde(default, skip_serializing_if = "is_false")]
    pub recursive: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<ShapeFieldGroup>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub regions: Vec<ShapeRegion>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ShapeFieldGroup {
    Field(ShapeField),
    Overlap { fields: Vec<ShapeField> },
}

impl ShapeFieldGroup {
    /// Derive the byte span covering all fields in an overlap group.
    pub fn overlap_bounds(fields: &[ShapeField]) -> Option<(i128, i128)> {
        let mut iter = fields.iter();
        let first = iter.next()?;
        let mut start = i128::from(first.offset);
        let mut end = start + i128::from(first.width.div_ceil(8));
        for field in iter {
            let f_start = i128::from(field.offset);
            let f_end = f_start + i128::from(field.width.div_ceil(8));
            start = start.min(f_start);
            end = end.max(f_end);
        }
        Some((start, end))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShapeField {
    pub offset: i64,
    pub width: u16,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reads: Vec<PortType>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub writes: Vec<PortType>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShapeRegion {
    pub stride: i64,
    pub index_kind: AccessIndexKind,
    pub offset: i64,
    pub width: u16,
    #[serde(default, skip_serializing_if = "is_false")]
    pub write: bool,
    #[serde(default)]
    pub arithmetic: AddressArithmetic,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub index_bound: Option<(u64, u64)>,
    pub ty: PortType,
}

impl Shape {
    pub fn display(&self, id: ShapeRef) -> impl std::fmt::Display + '_ {
        std::fmt::from_fn(move |out| {
            let recursive = if self.recursive { " recursive" } else { "" };
            write!(out, "{id}{recursive} {{")?;
            let fmt_field = |out: &mut std::fmt::Formatter<'_>, field: &ShapeField| -> std::fmt::Result {
                for (dir, types) in [("R", &field.reads), ("W", &field.writes)] {
                    if types.is_empty() { continue; }
                    write!(out, " {:+} bv{} {dir}:", field.offset, field.width)?;
                    for (i, ty) in types.iter().enumerate() {
                        if i != 0 { out.write_str("|")?; }
                        write!(out, "{ty}")?;
                    }
                    out.write_str(";")?;
                }
                Ok(())
            };
            for group in &self.fields {
                match group {
                    ShapeFieldGroup::Field(field) => fmt_field(out, field)?,
                    ShapeFieldGroup::Overlap { fields } => {
                        if let Some((start, end)) = ShapeFieldGroup::overlap_bounds(fields) {
                            write!(out, " overlap [{start:+}..{end:+}) {{")?;
                            for field in fields { fmt_field(out, field)?; }
                            out.write_str(" }")?;
                        }
                    }
                }
            }
            for region in &self.regions {
                let dir = if region.write { 'W' } else { 'R' };
                write!(out, " stride {:+}*{} {:+} bv{} {dir}:{} [{}]",
                    region.stride, region.index_kind.as_str(), region.offset, region.width,
                    region.ty, display::DecimalArithmetic(region.arithmetic))?;
                if let Some((lo, hi)) = region.index_bound {
                    write!(out, " [{lo}..{hi}]")?;
                }
                out.write_str(";")?;
            }
            out.write_str(" }")
        })
    }

    /// Human-text formatter using signed hexadecimal byte offsets and strides.
    /// Leaves [`Self::display`] untouched for JSON and canonical compatibility.
    pub fn display_hex(&self, id: ShapeRef) -> impl std::fmt::Display + '_ {
        std::fmt::from_fn(move |out| {
            let recursive = if self.recursive { " recursive" } else { "" };
            write!(out, "{id}{recursive} {{")?;
            let fmt_field = |out: &mut std::fmt::Formatter<'_>, field: &ShapeField| -> std::fmt::Result {
                for (dir, types) in [("R", &field.reads), ("W", &field.writes)] {
                    if types.is_empty() { continue; }
                    write!(out, " {} bv{} {dir}:", display::Offset(i128::from(field.offset)), field.width)?;
                    for (i, ty) in types.iter().enumerate() {
                        if i != 0 { out.write_str("|")?; }
                        write!(out, "{ty}")?;
                    }
                    out.write_str(";")?;
                }
                Ok(())
            };
            for group in &self.fields {
                match group {
                    ShapeFieldGroup::Field(field) => fmt_field(out, field)?,
                    ShapeFieldGroup::Overlap { fields } => {
                        if let Some((start, end)) = ShapeFieldGroup::overlap_bounds(fields) {
                            write!(out, " overlap [{}..{}) {{", display::Offset(start), display::Offset(end))?;
                            for field in fields { fmt_field(out, field)?; }
                            out.write_str(" }")?;
                        }
                    }
                }
            }
            for region in &self.regions {
                let dir = if region.write { 'W' } else { 'R' };
                write!(out, " stride {}*{} {} bv{} {dir}:{} [{}]",
                    display::Offset(i128::from(region.stride)), region.index_kind.as_str(),
                    display::Offset(i128::from(region.offset)), region.width,
                    region.ty, display::Arithmetic(region.arithmetic))?;
                if let Some((lo, hi)) = region.index_bound {
                    write!(out, " [{lo}..{hi}]")?;
                }
                out.write_str(";")?;
            }
            out.write_str(" }")
        })
    }
}

/// A shape field read derived on demand from [`summary::LocalFacts::shapes`].
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ShapeRead {
    pub root: ShapeRef,
    pub offset: i64,
    pub stride: Option<i64>,
    pub written: bool,
    pub target: ShapeReadTarget,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ShapeReadTarget {
    Shape(ShapeRef),
    Transfer(Vec<Pc>),
}

impl PublishedSummary {
    /// Derive local read edges and computed-transfer uses from the structured shape graph.
    pub fn shape_reads(&self) -> Vec<ShapeRead> {
        fn push_read(out: &mut Vec<ShapeRead>, root: ShapeRef, offset: i64, stride: Option<i64>, written: bool, ty: &PortType) {
            if !ty.local_transfers.is_empty() {
                out.push(ShapeRead { root, offset, stride, written, target: ShapeReadTarget::Transfer(ty.local_transfers.clone()) });
                return;
            }
            if let Some(target) = ty.plain_shape_ref().filter(|_| ty.is_pointer()) {
                out.push(ShapeRead { root, offset, stride, written: false, target: ShapeReadTarget::Shape(target) });
            }
        }
        let mut reads = Vec::new();
        for (idx, shape) in self.local().shapes.iter().enumerate() {
            let root = ShapeRef(idx as u32);
            let field_reads = |out: &mut Vec<ShapeRead>, field: &ShapeField| {
                for ty in &field.reads {
                    push_read(out, root, field.offset, None, !field.writes.is_empty(), ty);
                }
            };
            for group in &shape.fields {
                match group {
                    ShapeFieldGroup::Field(field) => field_reads(&mut reads, field),
                    ShapeFieldGroup::Overlap { fields, .. } => {
                        for field in fields { field_reads(&mut reads, field); }
                    }
                }
            }
            for region in &shape.regions {
                if !region.write {
                    push_read(&mut reads, root, region.offset, Some(region.stride), false, &region.ty);
                }
            }
        }
        reads
    }

    /// Visits every other row whose summary this row's proofs, flow losses,
    /// fresh/ownership witnesses, delegated accesses, or transitive global
    /// closure depend on.
    pub fn evidence_dependencies(&self, mut add: impl FnMut(Pc)) {
        self.proof_dependencies(&mut add);
        for loss in &self.joined().flow_losses {
            add(loss.owner);
        }
        for site in self.joined().indirect_sites.iter().flatten() {
            if let Some((writer, _)) = site.fresh_writer() {
                add(writer);
            }
            site.ownership_dependencies(&mut add);
        }
        for d in &self.local().delegated_accesses {
            add(d.callee);
            for hop in &d.tail {
                add(hop.0);
            }
        }
        if !self.globals_opaque() {
            self.global_callees().for_each(&mut add);
        }
    }
}

// Keep register IDs numeric in JSON, including inside the tagged record envelope.
// JSON object keys would silently turn them into strings in serde's buffered variant.
mod ports {
    use super::PortType;
    use std::{collections::BTreeMap, fmt};
    use serde::{Deserializer, Serializer, de::{Error, SeqAccess, Visitor}};
    pub fn serialize<S: Serializer>(ports: &BTreeMap<u16, PortType>, s: S) -> Result<S::Ok,S::Error> {
        s.collect_seq(ports)
    }
    pub fn deserialize<'de,D: Deserializer<'de>>(d:D) -> Result<BTreeMap<u16, PortType>,D::Error> {
        struct Ports;
        impl<'de> Visitor<'de> for Ports {
            type Value=BTreeMap<u16, PortType>;
            fn expecting(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {f.write_str("a list of register/type pairs")}
            fn visit_seq<A:SeqAccess<'de>>(self,mut seq:A)->Result<Self::Value,A::Error> {
                let mut ports=BTreeMap::new();
                while let Some((id,ty))=seq.next_element()? {
                    if ports.insert(id,ty).is_some() {return Err(A::Error::custom("duplicate register port"));}
                }
                Ok(ports)
            }
        }
        d.deserialize_seq(Ports)
    }
}

/// Source metadata authenticated independently of the QIDX row cache.
#[derive(Default)]
struct SourceRows {
    bodies: Vec<(Pc, String)>,
    authority: SourceAuthority,
}

#[derive(Default)]
struct SourceAuthority {
    by_entry: BTreeMap<Pc, ReadAuthority>,
}

impl PublishedSummary {
    pub const FLAG_NAMES: [&'static str; FLAGS] = [
        "unresolved-local", "unresolved-indirect", "unknown-call", "unknown-read", "unknown-write", "device-read",
        "device-write", "barrier", "trap", "read-input", "guarded-effects", "range-specialized-effects",
        "declared-contract", "proved-receipt", "unmodeled-instruction", "via_call-truncated", "linked-library", "partial-types",
    ];

    /// Every effect and completeness flag of a row, by display name.
    pub fn flags(&self) -> [(&'static str, bool); FLAGS] {
        let e = &self.machine().effects;
        let values = [
            self.machine().local_unresolved, e.unresolved_indirect, e.unknown_call, e.unknown_read,
            e.unknown_write, e.device_read, e.device_write, e.barrier, e.trap, e.read_input, e.guarded,
            e.range_specialized, self.machine().declared, self.local().proved_receipt, self.local().unmodeled,
            self.delegation_truncated(), self.local().linked_library, self.local().partial_types,
        ];
        std::array::from_fn(|i| (Self::FLAG_NAMES[i], values[i]))
    }
}

/// How many flags [`PublishedSummary::flags`] lists.
pub const FLAGS: usize = 18;

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EffectFlags {
    /// A non-return indirect transfer in this function or an analyzed callee.
    #[serde(default, skip_serializing_if = "is_false")]
    pub unresolved_indirect: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub unknown_call: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub unknown_read: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub unknown_write: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub device_read: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub device_write: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub barrier: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub trap: bool,
    /// An explicit trap handler may resume execution.
    #[serde(default, skip_serializing_if = "is_false")]
    pub trap_resumes: bool,
    /// May expose host-visible state or reach an opaque transfer. A bare
    /// terminating fault does not imply this under the ABI-private normal contract.
    #[serde(default, skip_serializing_if = "is_false")]
    pub host_observer: bool,
    /// May expose architectural state to a concrete host observer; opacity
    /// alone (unknown calls and unresolved transfers) does not imply this.
    pub arch_host_observer: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub read_input: bool,
    /// Memory effects and out-writes of this row can depend on a callee
    /// summary restricted to a proved call-site interval whose branch was
    /// followed through a private frame spill, or on a callee-written value
    /// reloaded through a private frame slot. They hold under the private-stack
    /// value contract of the header; register facts, transfers and return
    /// values never rest on it.
    #[serde(default, skip_serializing_if = "is_false")]
    pub guarded: bool,
    /// Uses an effect summary selected by a proved range at a call site.
    #[serde(default, skip_serializing_if = "is_false")]
    pub range_specialized: bool,
    /// May release, resize, or retire an object or allocation.
    #[serde(default, skip_serializing_if = "is_false")]
    pub may_retire: bool,
}

/// What a call that establishes incoming link bit `bit` imports from a
/// function whose return is an exit in that mode only.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct LinkModeEffects {
    pub bit: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub unresolved_indirect: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub unknown_read: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub unknown_write: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub host_observer: bool,
    /// Like the row-wide flag, this must be explicit even when false.
    pub arch_host_observer: bool,
}

impl EffectFlags {
    fn is_empty(&self) -> bool {
        *self == Self::default()
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallEdge {
    pub target: Pc,
    pub kind: EdgeKind,
    pub source: Pc,
    /// Absent if continuation analysis is unavailable; an empty known set is meaningful.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reads: Option<Vec<u16>>,
    /// For `indirect:*` edges, the base of the table or field the target was loaded
    /// from, when it was a memory load.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub location: Option<u64>,
    #[serde(default, skip_serializing_if = "Vec::is_empty", with = "compact::call_args")]
    pub args: Vec<CallSiteArg>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallSiteArg {
    pub register: u16,
    pub value: CallArgValue,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "snake_case", deny_unknown_fields)]
pub enum CallArgValue {
    Const { v: u64 },
    Frame { off: i64 },
    GlobalWord { base: u64, off: i64 },
    Param {
        reg: u16, off: i64,
        #[serde(default, skip_serializing_if = "native")]
        arithmetic: AddressArithmetic,
    },
}

fn native(arithmetic: &AddressArithmetic) -> bool { *arithmetic == AddressArithmetic::Native }

#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Access {
    pub base: u64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub offset: i64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub stride: i64,
    pub width: u16,
    /// Width of the address arithmetic, independent of a pointer cell's storage width.
    pub address_bits: u16,
    pub arithmetic: AddressArithmetic,
    /// Inclusive index bounds, not an allocation extent or a claim that every index occurs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bounds: Option<(u64, u64)>,
    /// Unsigned index ceiling tightened by a dominating, function-local branch.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub local_guard_upper: Option<u64>,
    /// Entry lane from which this index is obtained by unsigned non-increasing operations.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub index_register: Option<u16>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub site: Option<(u32, u32)>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub write: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub cell: bool,
    /// The exact original op witness, absent when there was no unique mapped site.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<Pc>,
    /// Optional logical field offset, distinct from the bias of the physical address formula.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub field_offset: Option<i64>,
    /// Width of the stored pointer word, if recorded explicitly.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cell_width: Option<u16>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub index_kind: Option<AccessIndexKind>,
    /// Nonzero where the effect analysis placed this local operation and
    /// the site tables did not: its address is at one of this many places,
    /// this one among them (with one, here). Through a returned pointer, a
    /// join of several places or a bounded index.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub places: u8,
    /// This operation's address rests on a value reloaded from a frame slot
    /// a callee's out-write filled, so the access holds under the
    /// private-stack value contract (V14; earlier snapshots mark the row only).
    #[serde(default, skip_serializing_if = "is_false")]
    pub guarded: bool,
    /// Retypd payload hint at this observed site, not a declaration of storage type.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_hint: Option<FieldType>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AccessIndexKind {
    Value,
    Iteration,
}

impl AccessIndexKind {
    pub fn as_str(self) -> &'static str {
        match self { Self::Value => "value", Self::Iteration => "iteration" }
    }
}

impl From<ir_analysis::stride::IndexKind> for AccessIndexKind {
    fn from(kind: ir_analysis::stride::IndexKind) -> Self {
        match kind {
            ir_analysis::stride::IndexKind::Value => Self::Value,
            ir_analysis::stride::IndexKind::Iteration => Self::Iteration,
        }
    }
}

const MAX_PARAM_FIELDS: usize = 1024;
const MAX_FIELD_GUARDS: usize = 8;
const MAX_METHOD_SLOTS: usize = 64;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParamField {
    pub site: (u32, u32),
    pub register: u16,
    pub offset: i64,
    /// Arithmetic before converting the effective address to `offset`.
    #[serde(default, skip_serializing_if = "native")]
    pub arithmetic: AddressArithmetic,
    pub width: u16,
    pub write: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<Pc>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_hint: Option<FieldType>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub guarded: bool,
    /// Conjunction in control-flow order. Empty means no route certified.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub guards: Vec<FieldGuard>,
}

/// Test of the low `width` bits of an unchanged entry register.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FieldGuard {
    pub block: u32,
    pub register: u16,
    pub width: u16,
    pub equal: bool,
    pub value: u64,
}

impl Access {
    /// Physical byte address of an unstrided direct access, including
    /// modular and word-sign-extension arithmetic from its witness.
    pub fn direct_addr(&self) -> Option<u64> {
        if self.cell || self.stride != 0 { return None; }
        Some(globals::Form::validate(self).ok()?.coordinate(self, self.offset))
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FieldType { Code, Ptr, F32, F64 }

impl FieldType {
    fn label(self) -> &'static str {
        match self { Self::Code => "code", Self::Ptr => "ptr", Self::F32 => "f32", Self::F64 => "f64" }
    }
}

/// An access performed in a callee through an argument this function passes
/// at a direct call: a field of a loaded pointer cell, or a direct or strided
/// access based at a global address. Not a local operation of the caller.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DelegatedAccess {
    /// The access geometry at the call site; `source` is the caller's exact call PC, if known.
    pub access: Access,
    /// Canonical block of the caller's direct call terminator.
    pub block: u32,
    pub callee: Pc,
    pub leaf: Pc,
    /// Canonical block and operation index in the leaf function.
    pub leaf_site: (u32, u32),
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub leaf_source: Option<Pc>,
    /// Original fixed parameter lane and displacement, before projection.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub leaf_field: Option<(u16, i64)>,
    /// Calls after `callee`: (target, owner's terminator block, issuing PC).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tail: Vec<(Pc, u32, Option<Pc>)>,
}

pub use ir_analysis::effects::MAX_CAUSE_SITES;

/// One place in a body where a local unknown cause arose: an operation, or
/// with no `op` the block's terminator (a call or an indirect transfer).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CauseSite {
    pub block: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub op: Option<u32>,
    pub cause: UnknownCause,
    /// The machine instruction, where the site maps to exactly one.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source: Option<Pc>,
}

/// Local cause sites per direction ([`summary::LocalFacts::unknown_sites`]).
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnknownSites {
    #[serde(default, skip_serializing_if = "Vec::is_empty", with = "compact::cause_sites")]
    pub read: Vec<CauseSite>,
    #[serde(default, skip_serializing_if = "Vec::is_empty", with = "compact::cause_sites")]
    pub write: Vec<CauseSite>,
    /// More sites arose than the lists keep.
    #[serde(default, skip_serializing_if = "is_false")]
    pub read_truncated: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub write_truncated: bool,
}

impl UnknownSites {
    pub fn is_empty(&self) -> bool {
        self.read.is_empty() && self.write.is_empty() && !self.read_truncated && !self.write_truncated
    }
}

fn is_false(value: &bool) -> bool {
    !*value
}

fn is_zero<T: Default + PartialEq>(value: &T) -> bool {
    *value == T::default()
}

/// The only supported snapshot wire version.
pub const CURRENT_SCHEMA_VERSION: u32 = 34;
pub const QIDX_VERSION: u32 = 15;

fn check_schema_version(version: u32) -> Result<(), String> {
    if version != CURRENT_SCHEMA_VERSION {
        return Err(format!("unsupported index version {version} (expected {CURRENT_SCHEMA_VERSION})"));
    }
    Ok(())
}

/// Places one local operation's address may be at, at most: the effect
/// analysis keeps no more origins per value.
const MAX_ACCESS_PLACES: u8 = 4;
const MAX_RECORD_BYTES: usize = 16 * 1024 * 1024;
const MAX_INDEX_BYTES: usize = 2 * 1024 * 1024 * 1024;
const MAX_INDEX_RECORDS: usize = 4 * 1024 * 1024;

#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum Record<H, A, O, F, E, C, D, P, N = String> {
    Header { version: u32, header: H, annotations: A, query_digest: String },
    Object { data: O },
    Function { data: F },
    FunctionAlias { name: N, entry: Pc },
    /// Image range and immutable dispatch table prefixes, followed by its symbols.
    Exports { image: (u64, u64), summaries_included: bool, symbols: usize, tables: D },
    LinkedDispatch { tables: D, entries: P },
    /// One exported symbol (V14), after the `exports` head.
    Export { data: E },
    /// Reuse table head: `components` records for either the primary catalog
    /// or the separately analyzed leaf entries.
    Reuse { leaf: bool, fingerprint: String, schedule: [u8; 32], evicted: bool, evaluations_refused: bool, components: usize },
    /// One component's record, after its table's head.
    Component { data: C },
    /// Consecutive fragments of one oversized component record. No replay
    /// evidence may be dropped to make an optional cache row fit.
    ComponentPart { json: String, last: bool },
    End { objects: usize, functions: usize },
}

/// Image exports. Only an explicit summary build is eligible for linking.
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExportTable {
    /// The image's own addresses `[start, end)`: an importer moves these
    /// to a window of its own.
    pub image: (u64, u64),
    /// `--index-exports` was requested, even if some or all exports lack summaries.
    pub summaries_included: bool,
    /// Sorted by name, then ordinal.
    pub symbols: Vec<Export>,
    /// Bounded and sorted by starting address; windows also admit re-exports
    /// of table pointers through linked dependencies.
    pub tables: Vec<DispatchTable>,
}

/// One exported symbol: by name, ordinal or both.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Export {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ordinal: Option<u32>,
    /// The function; `None` for a forwarder (`forward` names where to) or a
    /// name the image defines at several addresses (symbol versions), which
    /// binds nothing.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub entry: Option<Pc>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub forward: Option<String>,
    /// What a caller in another image takes from it; `None` where this
    /// index has none to give (a failed row, or one resting on a declared
    /// or receipt body).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub summary: Option<ir_analysis::effects::ExportSummary>,
}

/// What each component of a build left behind (`--index-reusable`), for a
/// later build to replay in place of analyzing it (`--reuse-index`). The
/// records hold only for a build under the same `fingerprint` of the tool
/// and its global contracts; each records the digests of its inputs.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReuseTable {
    pub fingerprint: String,
    /// The build's [`whole::Products::schedule`].
    pub schedule: [u8; 32],
    /// The build that wrote the records evicted type variants (see
    /// [`whole::Products::evicted`]).
    pub evicted: bool,
    /// The build that wrote the records ran out of trampoline evaluations
    /// (see [`whole::Products::evaluations_refused`]).
    pub evaluations_refused: bool,
    /// Callees first.
    pub components: Vec<whole::SccRecord>,
    /// Separate leaf analysis, with its own schedule and budget.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub leaf: Option<Box<ReuseTable>>,
}

/// Bound reassembly independently of the archive and per-line caps.
const MAX_COMPONENT_BYTES: usize = 128 << 20;

/// Forty hexadecimal digits.
fn is_sha1(text: &str) -> bool {
    text.len() == 40 && text.bytes().all(|b| b.is_ascii_hexdigit())
}

impl ExportTable {
    /// Identity of the exported semantics, independent of the archive's presentation prose.
    pub fn fingerprint(&self) -> Result<String, String> {
        let mut digest = arch_common::sha256::Sha256::new();
        serde_json::to_writer(&mut digest, self).map_err(|error| error.to_string())?;
        Ok(digest.finish().iter().map(|byte| format!("{byte:02x}")).collect())
    }
}

type OwnedRecord = Record<Header, Annotations, ObjectName, PublishedSummary, Export, whole::archive::Owned, Vec<DispatchTable>, Vec<Pc>>;
type BorrowedRecord<'a> = Record<&'a Header, &'a Annotations, &'a ObjectName, &'a PublishedSummary, &'a Export, whole::archive::Borrowed<'a>, &'a [DispatchTable], &'a [Pc], &'a str>;

// Canonical data rows already identify their type before the payload. Decode
// directly into it instead of building serde's internally tagged content tree.
// Keep the full envelope check (including duplicate/unknown fields), and the
// generic decoder for arbitrary JSON field order.
fn decode_record(bytes: &[u8]) -> serde_json::Result<OwnedRecord> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Payload<T> {
        #[serde(rename = "kind")]
        _kind: serde::de::IgnoredAny,
        data: T,
    }
    if bytes.starts_with(br#"{"kind":"function","#) {
        Ok(Record::Function { data: serde_json::from_slice::<Payload<_>>(bytes)?.data })
    } else if bytes.starts_with(br#"{"kind":"component","#) {
        Ok(Record::Component { data: serde_json::from_slice::<Payload<_>>(bytes)?.data })
    } else if bytes.starts_with(br#"{"kind":"export","#) {
        Ok(Record::Export { data: serde_json::from_slice::<Payload<_>>(bytes)?.data })
    } else {
        serde_json::from_slice(bytes)
    }
}

/// Explicit 8 MiB stack for worker threads so deep recursive analysis behaves
/// identically under `--jobs > 1` and the main thread's `--jobs 1` stack.
pub(crate) const WORKER_STACK_SIZE: usize = 8 * 1024 * 1024;

pub(crate) fn worker_thread() -> std::thread::Builder {
    std::thread::Builder::new().stack_size(WORKER_STACK_SIZE)
}

/// Independent work, assembled in input order (including the first error).
/// Small tables stay serial; no global pool or nested scheduling is needed.
fn ordered_map<T: Send>(len: usize, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let jobs = jobs.min(len / 64 + 1).clamp(1, 16);
    if jobs == 1 { return (0..len).map(f).collect(); }
    let size = len.div_ceil(jobs);
    std::thread::scope(|scope| {
        let f = &f;
        // The calling thread owns the final chunk and every chunk for
        // which a worker could not be started.
        let mut workers = Vec::with_capacity(jobs - 1);
        let mut start = 0;
        while start + size < len {
            let chunk = start..start + size;
            let Ok(worker) = worker_thread().spawn_scoped(scope, move || chunk.map(f).collect::<Vec<_>>()) else { break };
            workers.push(worker);
            start += size;
        }
        let mut tail: Vec<_> = (start..len).map(f).collect();
        if workers.is_empty() { return tail; }
        let mut results = Vec::with_capacity(len);
        for worker in workers { results.append(&mut worker.join().expect("index worker panicked")); }
        results.append(&mut tail);
        results
    })
}

fn archive_jobs() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get()).min(12)
}

/// Check the compact `LinkedDispatch` row size after checking table geometry.
/// The envelopes include the longest decimal fields, the optional endian
/// flag, and one separator per element (including the last, conservatively).
fn linked_dispatch_fits(tables: &[DispatchTable], entries: &[Pc]) -> bool {
    const PC_BYTES: usize = b"[4294967295,18446744073709551615],".len();
    const TABLE_BYTES: usize = br#"{"base":18446744073709551615,"bits":64,"big_endian":true,"targets":[]},"#.len();
    const ROW_BYTES: usize = br#"{"kind":"linked_dispatch","tables":[],"entries":[]}"#.len() + 1; // newline
    let slots: usize = tables.iter().map(|table| table.targets.len()).sum();
    let budget = MAX_RECORD_BYTES - ROW_BYTES - TABLE_BYTES * tables.len();
    slots.saturating_add(entries.len()) <= budget / PC_BYTES
        || {
            let row: BorrowedRecord<'_> = Record::LinkedDispatch { tables, entries };
            serde_json::to_vec(&row).is_ok_and(|bytes| bytes.len() < MAX_RECORD_BYTES)
        }
}

fn record(out: &mut impl Write, buffer: &mut Vec<u8>, remaining: &mut usize, row: BorrowedRecord<'_>) -> Result<(), String> {
    buffer.clear();
    serde_json::to_writer(&mut *buffer, &row).map_err(|e| e.to_string())?;
    if buffer.len() >= MAX_RECORD_BYTES {
        return Err("index record exceeds byte limit".into());
    }
    buffer.push(b'\n');
    *remaining = remaining.checked_sub(buffer.len()).ok_or("index exceeds total byte limit")?;
    out.write_all(buffer).map_err(|e| e.to_string())
}

/// Serialized bytes of `summary` as an index row, before its newline.
fn record_bytes(summary: &PublishedSummary) -> Option<usize> {
    let row: BorrowedRecord<'_> = Record::Function { data: summary };
    serde_json::to_vec(&row).ok().map(|bytes| bytes.len())
}

/// Whether `summary` fits the per-record limit [`Index::write`] enforces.
fn fits_record(summary: &PublishedSummary) -> bool {
    record_bytes(summary).is_some_and(|bytes| bytes < MAX_RECORD_BYTES)
}

#[derive(Default)]
struct RequiredSlots {
    layouts: BTreeSet<Pc>,
    methods: BTreeSet<(Pc,u64,u16)>,
}

/// Optional evidence never stops a row from publishing. Drop exact address
/// operands and call argument values before reducing delegated witnesses.
/// Delegated witnesses shrink by per-field depth. The required component
/// flag is the only truncation marker, even at the exact byte limit.
fn fit_record<'a>(summary: &'a PublishedSummary, required: &RequiredSlots) -> Cow<'a, PublishedSummary> {
    if fits_record(summary) { return Cow::Borrowed(summary); }
    let mut fitted = summary.clone();
    // Only spend spare capacity on presentation after all evidence fits.
    // Once evidence itself needs truncation, omit prose entirely.
    if !summary.diagnostics().is_empty() || !summary.component().diagnostics().is_empty() {
        fitted.clear_diagnostics();
        if fits_record(&fitted) {
            for component in [false, true] {
                let notes = if component { summary.component().diagnostics() } else { summary.diagnostics() };
                let (mut lo, mut hi) = (0, notes.len() + 1);
                while lo + 1 < hi {
                    let mid = lo + (hi - lo) / 2;
                    fitted.fit_notes(component).extend_from_slice(&notes[lo..mid]);
                    if fits_record(&fitted) {
                        lo = mid;
                    } else {
                        fitted.fit_notes(component).truncate(lo);
                        hi = mid;
                    }
                }
            }
            return Cow::Owned(fitted);
        }
    }
    if !fitted.joined().flow_losses.is_empty() {
        fitted.joined_mut().flow_losses.clear();
        if fits_record(&fitted) { return Cow::Owned(fitted); }
    }
    if !fitted.local().field_deps.is_empty() {
        fitted.fit_local().field_deps.clear();
        fitted.fit_local().field_deps_truncated = true;
        if fits_record(&fitted) { return Cow::Owned(fitted); }
    }
    if !fitted.local().param_fields.is_empty() && !required.layouts.contains(&summary.entry) {
        fitted.fit_local().param_fields.clear();
        fitted.fit_local().param_fields_truncated = true;
        if fits_record(&fitted) { return Cow::Owned(fitted); }
    }
    if !fitted.joined().method_slots.is_empty() {
        fitted.joined_mut().method_slots.retain(|&(table,slot)| required.methods.contains(&(summary.entry,table,slot)));
        fitted.joined_mut().method_slots_truncated |= fitted.joined().method_slots.len() != summary.joined().method_slots.len();
        // An incoming receiver needs a complete membership inventory.
        // Keep positive targets but retire the exclusion and its binding
        // together. Locally installed receivers do not use membership.
        let joined = fitted.joined_mut();
        let mut scans = joined.indirect_sites.iter_mut().flatten().filter(|s| s.evidence.receiver_scan.is_some());
        joined.receiver_scopes.retain(|scope| {
            let site = scans.next();
            if scope.installation.is_some() { return true; }
            if let Some(site) = site { site.clear_receiver_scan(); }
            false
        });
        if fits_record(&fitted) { return Cow::Owned(fitted); }
    }
    if !fitted.local().data_refs.is_empty() {
        fitted.fit_local().data_refs.clear();
        fitted.fit_local().data_refs_truncated = true;
        if fits_record(&fitted) { return Cow::Owned(fitted); }
    }
    if fitted.joined().calls.iter().any(|edge| !edge.args.is_empty()) {
        for edge in &mut fitted.joined_mut().calls { edge.args.clear(); }
        fitted.fit_local().call_args_truncated = true;
        if fits_record(&fitted) { return Cow::Owned(fitted); }
    }
    if fitted.local().delegated_accesses.is_empty() { return Cow::Owned(fitted); }
    let all = std::mem::take(&mut fitted.fit_local().delegated_accesses);
    fitted.truncate_delegations();
    let mut ranks = BTreeMap::<_, usize>::new();
    let rank: Vec<usize> = all.iter().map(|d| {
        let rank = ranks.entry((d.access.base, d.access.offset, d.access.width, d.access.write)).or_default();
        *rank += 1;
        *rank
    }).collect();
    let (mut fits, mut over) = (0, rank.iter().copied().max().expect("nonempty witnesses"));
    while fits + 1 < over {
        let depth = (fits + over) / 2;
        let kept = &mut fitted.fit_local().delegated_accesses;
        kept.clear();
        kept.extend(all.iter().zip(&rank).filter(|&(_, &r)| r <= depth).map(|(d, _)| d.clone()));
        if fits_record(&fitted) { fits = depth } else { over = depth }
    }
    fitted.fit_local().delegated_accesses = all.into_iter().zip(rank).filter_map(|(d, r)| (r <= fits).then_some(d)).collect();
    Cow::Owned(fitted)
}

/// Framed bytes parsed as one batch.
const BATCH_BYTES: usize = 32 * 1024 * 1024;

/// Why framing stopped after the lines already queued.
enum Stop {
    Io(String),
    /// The next line would exceed the record count; none of it was read.
    Records,
    /// A malformed or oversized line whose bytes are present.
    Frame(String),
}

/// Index lines framed sequentially under the byte and record limits, then
/// parsed a batch at a time on several threads. Records and errors surface in
/// the order a one-line-at-a-time reader meets them.
struct Records<R, T = OwnedRecord> {
    parse: fn(&[u8]) -> serde_json::Result<T>,
    input: R,
    jobs: usize,
    line: usize,
    remaining: usize,
    ready: std::collections::VecDeque<Result<T, String>>,
    stop: Option<Stop>,
    /// Bytes of an unfinished line were read before the stop.
    partial: bool,
    end: bool,
}

impl<R: BufRead, T: serde::de::DeserializeOwned + Send> Records<R,T> {
    fn new(input: R) -> Self {
        Self { input, jobs: archive_jobs(), line: 1, remaining: MAX_INDEX_BYTES, ready: Default::default(), stop: None,
            partial: false, end: false, parse: |bytes| serde_json::from_slice(bytes) }
    }

    fn next(&mut self) -> Result<Option<T>, String> {
        loop {
            if let Some(record) = self.ready.pop_front() { return record.map(Some); }
            match self.stop.take() {
                Some(Stop::Io(error) | Stop::Frame(error)) => return Err(error),
                Some(Stop::Records) => return Err("index exceeds total record limit".into()),
                None if self.end => return Ok(None),
                None => self.fill(),
            }
        }
    }

    /// Whether any byte follows the records returned so far.
    fn trailing(&mut self) -> Result<bool, String> {
        if !self.ready.is_empty() {
            return Ok(true);
        }
        match self.stop.take() {
            // The one-line reader met those bytes before it met the error.
            Some(Stop::Io(_)) if self.partial => Ok(true),
            Some(Stop::Io(error)) => Err(error),
            Some(Stop::Frame(_)) => Ok(true),
            Some(Stop::Records) | None if self.end => Ok(false),
            Some(Stop::Records) | None => Ok(!self.input.fill_buf().map_err(|e| e.to_string())?.is_empty()),
        }
    }

    fn fill(&mut self) {
        let mut bytes = Vec::new();
        let mut lines = Vec::new();
        while bytes.len() < BATCH_BYTES {
            if self.line > MAX_INDEX_RECORDS {
                self.stop = Some(Stop::Records);
                break;
            }
            let start = bytes.len();
            // Use BufRead's optimized delimiter search without letting an
            // unterminated record allocate past either framing limit.
            let cap = self.remaining.min(MAX_RECORD_BYTES) + 1;
            let mut input = std::io::Read::take(&mut self.input, cap as u64);
            let stop = match input.read_until(b'\n', &mut bytes) {
                Err(error) => {
                    self.partial = bytes.len() != start;
                    Stop::Io(error.to_string())
                }
                Ok(0) => {
                    self.end = true;
                    break;
                }
                Ok(n) if n > MAX_RECORD_BYTES => Stop::Frame(format!("index record exceeds byte limit at line {}", self.line)),
                Ok(n) if n > self.remaining => Stop::Frame("index exceeds total byte limit".into()),
                Ok(_) if bytes.last() != Some(&b'\n') => Stop::Frame(format!("unterminated index record at line {}", self.line)),
                Ok(n) => {
                    self.remaining -= n;
                    lines.push((start..bytes.len(), self.line));
                    self.line += 1;
                    if self.line == 2 || bytes[start..].starts_with(br#"{"kind":"end""#) { break; }
                    continue;
                }
            };
            self.stop = Some(stop);
            break;
        }
        let decode = self.parse;
        let parse = |(range, line): &(Range<usize>, usize)| {
            let bytes = &bytes[range.clone()];
            decode(bytes).or_else(|error| {
                if *line == 1 {
                    // Report the wire version even when a foreign schema's header
                    // cannot be decoded into this version's header fields.
                    #[derive(Deserialize)]
                    struct Envelope<'a> { kind: &'a str, version: u32 }
                    if let Ok(Envelope { kind: "header", version }) = serde_json::from_slice(bytes) {
                        check_schema_version(version)?;
                    }
                }
                Err(format!("index line {line}: {error}"))
            })
        };
        let parsed = ordered_map(lines.len(), self.jobs, |i| parse(&lines[i]));
        self.ready = parsed.into();
    }
}

impl Index {
    fn required_slots(&self) -> RequiredSlots {
        let mut required = RequiredSlots::default();
        let producers: BTreeMap<_,_> = self.functions.iter().filter_map(|row|
            Some((row.entry,row.joined().installed_return.as_deref()?))).collect();
        for row in &self.functions {
            for check in &row.joined().callback_checks { check.required_layouts(row.entry,&mut required.layouts); }
            let mut crossings = row.local_crossings(&self.header).peekable();
            if crossings.peek().is_none() { continue; }
            // All crossings claim immutable words, but only a non-installed
            // pin outside the producer's prefixes needs a method membership.
            let installed: BTreeSet<_> = row.joined().indirect_sites.iter().flatten()
                .filter(|s| s.kind == SiteKind::ComputedCall && s.evidence.installed.is_some())
                .filter_map(|s| s.block).collect();
            for (binding,block,table,slot,target) in crossings {
                if installed.contains(&block)
                    || producers.get(&binding).is_some_and(|p| p.stamps.iter().any(|s| s.table == table)) { continue; }
                required.methods.insert((target,table,slot));
            }
        }
        required
    }

    /// This index as [`Index::write`] publishes it and [`Index::read`] returns
    /// it: every function row fitted to the record limit by dropping optional
    /// `via_call` evidence, still marked as truncated.
    pub fn fitted(&self) -> Cow<'_, Self> {
        self.fitted_with_jobs(archive_jobs())
    }

    fn fitted_with_jobs(&self, jobs: usize) -> Cow<'_, Self> {
        let fits = ordered_map(self.functions.len(), jobs, |i| fits_record(&self.functions[i]));
        if fits.into_iter().all(|ok| ok) { return Cow::Borrowed(self); }
        let required = self.required_slots();
        let mut functions: Vec<_> = self.functions.iter().map(|f| fit_record(f, &required).into_owned()).collect();
        if let Some((_,abi)) = query::register_model(&self.header) {
            numeric::refit(&mut functions,abi);
        }
        Cow::Owned(Self {
            header: self.header.clone(),
            functions,
            objects: self.objects.clone(),
            annotations: self.annotations.clone(),
            version: self.version,
            function_aliases: self.function_aliases.clone(),
            exports: self.exports.clone(),
            linked_dispatch: self.linked_dispatch.clone(),
            linked_dispatch_entries: self.linked_dispatch_entries.clone(),
            reuse: self.reuse.clone(),
        })
    }

    /// Whether the header record [`Index::write`] writes for `header` and
    /// `annotations` fits the per-record limit, checked before an analysis
    /// whose index could not be written. The header's identity fields may
    /// still grow by `slack` bytes (an image digest, a view name).
    pub fn header_fits(header: &Header, annotations: &Annotations, slack: usize) -> Result<(), String> {
        let row: BorrowedRecord<'_> = Record::Header { version: CURRENT_SCHEMA_VERSION, header, annotations, query_digest:"0".repeat(64) };
        let bytes = serde_json::to_vec(&row).map_err(|e| e.to_string())?.len().saturating_add(slack);
        if bytes >= MAX_RECORD_BYTES {
            return Err(format!("the index header, with the project's annotations and declarations, takes {bytes} bytes: \
                a record holds fewer than {MAX_RECORD_BYTES}"));
        }
        Ok(())
    }

    fn query_digest(&self, jobs: usize) -> Result<String, String> {
        let (selectors,ordinals) = query::workspace::Selectors::build(self);
        let stats = self.stats_summary().map_err(|e| e.to_string())?;
        Ok(query::dependencies::Graph::build_with_jobs(self,&ordinals,jobs).certificate(&selectors,self,
            &stats, &self.slot_inventory()))
    }

    pub fn write(&self, out: impl Write) -> Result<(), String> {
        self.write_with_jobs(out, archive_jobs())
    }

    fn write_with_jobs(&self, mut out: impl Write, jobs: usize) -> Result<(), String> {
        let exports = self.exports.as_ref().map_or(0, |table| table.symbols.len() + 1);
        let components = self.reuse.as_ref().map_or(0, |table| {
            (table.components.len() + 1).saturating_add(table.leaf.as_ref().map_or(0, |leaf| leaf.components.len() + 1))
        });
        let linked = usize::from(!self.linked_dispatch.is_empty());
        let mut count = self.functions.len().saturating_add(self.objects.len()).saturating_add(self.function_aliases.len())
            .saturating_add(exports).saturating_add(components).saturating_add(linked);
        if count > MAX_INDEX_RECORDS - 2 {
            return Err("index exceeds total record limit".into());
        }
        self.validate(jobs)?;
        let published = self.fitted_with_jobs(jobs);
        if matches!(published, Cow::Owned(_)) { published.validate(jobs)?; }
        let mut functions: Vec<_> = published.functions.iter().collect();
        functions.sort_unstable_by_key(|f| f.entry);
        let mut objects: Vec<_> = self.objects.iter().collect();
        objects.sort_unstable();
        let mut buffer = Vec::new();
        let mut remaining = MAX_INDEX_BYTES;
        record(&mut out, &mut buffer, &mut remaining, Record::Header {
            version: CURRENT_SCHEMA_VERSION, header: &self.header, annotations: &self.annotations, query_digest:published.query_digest(jobs)?,
        })?;
        for data in objects {
            record(&mut out, &mut buffer, &mut remaining, Record::Object { data })?;
        }
        for (name, entry) in &self.function_aliases {
            record(&mut out, &mut buffer, &mut remaining, Record::FunctionAlias { name, entry: *entry })?;
        }
        for &data in &functions {
            record(&mut out, &mut buffer, &mut remaining, Record::Function { data })?;
        }
        if !self.linked_dispatch.is_empty() {
            record(&mut out, &mut buffer, &mut remaining, Record::LinkedDispatch {
                tables: &self.linked_dispatch, entries: &self.linked_dispatch_entries,
            })?;
        }
        let mut shared_exports = BTreeMap::new();
        if let Some(table) = &self.exports {
            record(&mut out, &mut buffer, &mut remaining, Record::Exports {
                image: table.image, summaries_included: table.summaries_included, symbols: table.symbols.len(), tables: &table.tables,
            })?;
            for (i, data) in table.symbols.iter().enumerate() {
                // Structure is optional: don't discard a linkable ABI/effect
                // summary merely because its additional graph exceeded the cap.
                let fits = |data: &Export| {
                    let row: BorrowedRecord<'_> = Record::Export { data };
                    serde_json::to_vec(&row).is_ok_and(|bytes| bytes.len() < MAX_RECORD_BYTES)
                };
                let mut smaller;
                let data = if data.summary.is_none() || fits(data) {
                    if self.reuse.is_some() && let (Some(entry), Some(summary)) = (data.entry, &data.summary) {
                        shared_exports.insert(entry, (i, summary));
                    }
                    data
                } else {
                    smaller = data.clone();
                    if let Some(summary) = &mut smaller.summary { summary.omit_oversized_structure(); }
                    if !fits(&smaller) { smaller.summary = None; }
                    &smaller
                };
                record(&mut out, &mut buffer, &mut remaining, Record::Export { data })?;
            }
        }
        let reuse = self.reuse.iter().flat_map(|table| std::iter::once(table).chain(table.leaf.as_deref()));
        for (partition, table) in reuse.enumerate() {
            record(&mut out, &mut buffer, &mut remaining, Record::Reuse {
                fingerprint: table.fingerprint.clone(), schedule: table.schedule, evicted: table.evicted,
                leaf: partition != 0,
                evaluations_refused: table.evaluations_refused, components: table.components.len(),
            })?;
            for data in &table.components {
                buffer.clear();
                let row: BorrowedRecord<'_> = Record::Component { data: data.archive(&functions, &shared_exports) };
                serde_json::to_writer(&mut buffer,&row).map_err(|e| e.to_string())?;
                if buffer.len() < MAX_RECORD_BYTES {
                    buffer.push(b'\n');
                    remaining = remaining.checked_sub(buffer.len()).ok_or("index exceeds total byte limit")?;
                    out.write_all(&buffer).map_err(|e| e.to_string())?;
                    continue;
                }
                if buffer.len() > MAX_COMPONENT_BYTES { return Err("reusable component exceeds byte limit".into()); }
                let json = String::from_utf8(std::mem::take(&mut buffer)).expect("JSON is UTF-8");
                let mut tail = json.as_str();
                count -= 1;
                while !tail.is_empty() {
                    let (part,rest) = tail.split_at(tail.floor_char_boundary(MAX_RECORD_BYTES / 3));
                    count += 1;
                    if count > MAX_INDEX_RECORDS - 2 { return Err("index exceeds total record limit".into()); }
                    record(&mut out,&mut buffer,&mut remaining,Record::ComponentPart { json:part.into(), last:rest.is_empty() })?;
                    tail = rest;
                }
            }
        }
        record(&mut out, &mut buffer, &mut remaining, Record::End {
            objects: self.objects.len(), functions: self.functions.len(),
        })?;
        out.flush().map_err(|e| e.to_string())
    }

    pub fn read(input: impl BufRead) -> Result<Self, String> {
        Self::read_with_jobs(input, archive_jobs())
    }

    /// Decode and validate an archive within a build's worker budget.
    pub fn read_with_jobs(mut input: impl BufRead, jobs: usize) -> Result<Self, String> {
        // Even a one-byte BufRead window suffices: 0x1f cannot begin JSON.
        // Check the decoded trailer and gzip CRC before accepting the index.
        if input.fill_buf().map_err(|e| e.to_string())?.first() == Some(&0x1f) {
            Self::read_jsonl(std::io::BufReader::new(flate2::bufread::MultiGzDecoder::new(input)), jobs)
        } else {
            Self::read_jsonl(input, jobs)
        }
    }

    /// Project source authority for the reverse dependency check without
    /// deserializing unrelated code, numeric evidence or replay records.
    fn read_metadata(mut input: impl BufRead) -> Result<(Self, String, SourceRows), String> {
        use serde::de::IgnoredAny;
        #[derive(Deserialize)]
        struct SourceRow { entry: Pc, name: String, component: SourceComponent }
        #[derive(Deserialize)]
        struct SourceComponent { read_authority: ReadAuthority, result: SourceResult }
        // A projection rather than an internally tagged enum: skip unrelated
        // large payloads in place instead of buffering each function's facts.
        #[derive(Deserialize)]
        struct SourceResult { kind: String, body: Option<SourceBody>, out_writes: Option<IgnoredAny> }
        #[derive(Deserialize)]
        struct SourceBody { machine: SourceMachine }
        #[derive(Deserialize)]
        struct SourceMachine { #[serde(default)] effects: EffectFlags }
        type Metadata = Record<Header, Annotations, ObjectName, Option<SourceRow>, Export, IgnoredAny, Vec<DispatchTable>, Vec<Pc>>;
        fn metadata(bytes: &[u8]) -> serde_json::Result<Metadata> {
            // Avoid buffering the large function and replay payloads. Never
            // skip an export record, including noncanonical JSON spellings.
            #[derive(Deserialize)]
            struct Envelope<'a> { #[serde(borrow)] kind: Cow<'a, str> }
            #[derive(Deserialize)]
            struct Function { data: SourceRow }
            let function = || Ok(Record::Function { data: Some(serde_json::from_slice::<Function>(bytes)?.data) });
            // The header cannot authorize skipping this check: removing a
            // split digest must not hide restrictions still present on rows.
            if bytes.starts_with(br#"{"kind":"function","#) { return function(); }
            match serde_json::from_slice::<Envelope<'_>>(bytes)?.kind.as_ref() {
                "function" => function(),
                "component" | "component_part" | "reuse" => Ok(Record::Function { data: None }),
                _ => serde_json::from_slice(bytes),
            }
        }
        fn first(input: impl BufRead) -> Result<(Index, String, SourceRows), String> {
            let mut rows = Records::<_,Metadata>::new(input);
            rows.parse = metadata;
            let Some(Record::Header { version, header, annotations, query_digest: proof }) = rows.next()? else {
                return Err("missing index header".into());
            };
            check_schema_version(version)?;
            let mut marked = SourceRows::default();
            let mut index = Index { version, header, annotations, ..Default::default() };
            let mut count = 0;
            loop {
                match rows.next()?.ok_or("missing index trailer")? {
                    Record::End { functions, objects } => {
                        if functions != marked.bodies.len() || objects != index.objects.len() {
                            return Err("index trailer counts do not match records".into());
                        }
                        break;
                    }
                    Record::LinkedDispatch { tables, entries } => {
                        if tables.is_empty() || !index.linked_dispatch.is_empty() { return Err("empty or duplicate linked dispatch record".into()); }
                        index.linked_dispatch = tables;
                        index.linked_dispatch_entries = entries;
                    }
                    Record::FunctionAlias { name, entry } => index.function_aliases.push((name, entry)),
                    Record::Exports { image, summaries_included, symbols, tables } => {
                        if index.exports.is_some() { return Err("index carries two export tables".into()); }
                        count = symbols;
                        index.exports = Some(ExportTable { image, summaries_included, symbols: Vec::new(), tables });
                    }
                    Record::Export { data } => {
                        let table = index.exports.as_mut().ok_or("missing export table")?;
                        if table.symbols.len() == count { return Err("too many export records".into()); }
                        table.symbols.push(data);
                    }
                    Record::Header { .. } => return Err("repeated index header".into()),
                    Record::Function { data: Some(row) } => {
                        let SourceComponent { read_authority: authority, result } = row.component;
                        validate_authority(authority, &index.header.semantic_contract)?;
                        match (result.kind.as_str(), authority) {
                            ("complete", ReadAuthority::Numeric) | ("failed", _) |
                            ("bound_dispatch", ReadAuthority::BoundDispatchOnly) |
                            ("unbound_static", ReadAuthority::UnboundStaticOnly) => {}
                            ("opaque", ReadAuthority::OpaqueStaticCalls) => {
                                let body = result.body.ok_or("missing opaque source body")?;
                                validate_boundary(row.entry, false, &body.machine.effects)?;
                            }
                            _ => return Err(format!("read_authority disagrees with component result at {}", row.entry)),
                        }
                        if authority != ReadAuthority::Numeric && result.out_writes.is_some() {
                            return Err("out-write from restricted executable reads".into());
                        }
                        if marked.authority.by_entry.insert(row.entry, authority).is_some() {
                            return Err(format!("duplicate index function entry {}", row.entry));
                        }
                        marked.bodies.push((row.entry, row.name));
                    }
                    Record::Object { data } => index.objects.push(data),
                    Record::Function { data: None } | Record::Reuse { .. } | Record::Component { .. }
                    | Record::ComponentPart { .. } => {}
                }
            }
            if index.exports.as_ref().is_some_and(|t| t.symbols.len() != count) || rows.trailing()? {
                return Err("invalid index trailer or export count".into());
            }
            Ok((index,proof,marked))
        }
        if input.fill_buf().map_err(|e| e.to_string())?.first() == Some(&0x1f) {
            first(std::io::BufReader::new(flate2::bufread::MultiGzDecoder::new(input)))
        } else {
            first(input)
        }
    }

    fn read_jsonl(input: impl BufRead, jobs: usize) -> Result<Self, String> {
        let mut records = Records::<_>::new(input);
        records.jobs = jobs;
        records.parse = decode_record;
        let Some(Record::Header { version, header, annotations, query_digest }) = records.next()? else {
            return Err("missing index header".into());
        };
        check_schema_version(version)?;
        let mut index = Self { header, annotations, version, ..Self::default() };
        // How many export and component records the heads announce.
        let (mut exports, mut components) = (0, 0);
        let mut fragments = String::new();
        // Resolve references only after all published rows and exports are known.
        let mut pending = [Vec::new(), Vec::new()];
        let mut partition = 0;
        for line in 2.. {
            let Some(record) = records.next()? else {
                return Err("missing index trailer".into());
            };
            let record = if let Record::ComponentPart { json,last } = record {
                if json.is_empty() || fragments.len() + json.len() > MAX_COMPONENT_BYTES {
                    return Err("invalid reusable component extent".into());
                }
                fragments.push_str(&json);
                if !last { continue; }
                let part = decode_record(fragments.as_bytes()).map_err(|e| e.to_string())?;
                fragments.clear();
                if !matches!(part,Record::Component { .. }) { return Err("invalid component fragment".into()); }
                part
            } else {
                if !fragments.is_empty() { return Err("interrupted component record".into()); }
                record
            };
            match record {
                Record::ComponentPart { .. } => unreachable!("reassembled above"),
                Record::Object { data } => {
                    index.objects.push(data);
                }
                Record::Function { data } => {
                    index.functions.push(data);
                }
                Record::FunctionAlias { name, entry } => {
                    index.function_aliases.push((name, entry));
                }
                Record::Exports { image, summaries_included, symbols, tables } => {
                    if index.exports.is_some() {
                        return Err("index carries two export tables".into());
                    }
                    exports = symbols;
                    index.exports = Some(ExportTable { image, summaries_included, symbols: Vec::new(), tables });
                }
                Record::LinkedDispatch { tables, entries } => {
                    if tables.is_empty() || !index.linked_dispatch.is_empty() {
                        return Err("empty or duplicate linked dispatch record".into());
                    }
                    index.linked_dispatch = tables;
                    index.linked_dispatch_entries = entries;
                }
                Record::Export { data } => {
                    let table = index.exports.as_mut().ok_or("an export record precedes its table's head")?;
                    if table.symbols.len() == exports {
                        return Err("more export records than the table's head announces".into());
                    }
                    table.symbols.push(data);
                }
                Record::Reuse { leaf, fingerprint, schedule, evicted, evaluations_refused, components: announced } => {
                    let table = ReuseTable {
                        fingerprint, schedule, evicted, evaluations_refused, components: Vec::new(), leaf: None,
                    };
                    if leaf {
                        let primary = index.reuse.as_mut().ok_or("a leaf reuse table precedes the primary table")?;
                        if pending[0].len() != components || primary.leaf.is_some() {
                            return Err("invalid leaf reuse table".into());
                        }
                        primary.leaf = Some(Box::new(table));
                    } else if index.reuse.replace(table).is_some() {
                        return Err("index carries two primary reuse tables".into());
                    }
                    components = announced;
                    partition = usize::from(leaf);
                }
                Record::Component { data } => {
                    if index.reuse.is_none() { return Err("a component record precedes its table's head".into()); }
                    if pending[partition].len() == components {
                        return Err("more component records than the table's head announces".into());
                    }
                    pending[partition].push(data);
                }
                Record::End { objects, functions } => {
                    if objects != index.objects.len() || functions != index.functions.len()
                        || index.exports.as_ref().is_some_and(|table| table.symbols.len() != exports)
                        || pending[partition].len() != components
                    {
                        return Err("index trailer counts do not match records".into());
                    }
                    if records.trailing()? {
                        return Err("unexpected bytes after index trailer".into());
                    }
                    if let Some(primary) = &mut index.reuse {
                        let tables = std::iter::once(&mut primary.components).chain(primary.leaf.iter_mut().map(|t| &mut t.components));
                        for (table, encoded) in tables.zip(pending) {
                            let mut members = BTreeSet::new();
                            table.reserve(encoded.len());
                            for component in encoded {
                                table.push(component.expand(&index.functions, index.exports.as_ref(), &mut members)?);
                            }
                        }
                    }
                    index.validate(jobs)?;
                    if query_digest != index.query_digest(jobs)? { return Err("query evidence digest disagrees with archive".into()); }
                    return Ok(index);
                }
                Record::Header { .. } => return Err(format!("unexpected index header at line {line}")),
            }
        }
        unreachable!()
    }
}

impl PublishedSummary {
    /// Combine independently admitted catalog and leaf-pass memberships.
    pub fn merge_method_slots(&mut self, slots: &mut Vec<(u64, u16)>, truncated: bool) {
        let joined = self.joined_mut();
        joined.method_slots.append(slots);
        joined.method_slots.sort_unstable();
        joined.method_slots.dedup();
        joined.method_slots_truncated |= truncated || joined.method_slots.len() > MAX_METHOD_SLOTS;
        joined.method_slots.truncate(MAX_METHOD_SLOTS);
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod evidence_dependencies_tests {
    use super::*;

    #[test]
    fn visits_all_channels_and_skips_global_callees_when_opaque() {
        let mut row = PublishedSummary::fixture();
        row.edit_joined().flow_losses.push(FlowLoss {
            source: Some(Pc(0, 0x10)),
            block: Some(0),
            kind: SiteKind::ComputedCall,
            blocker: ir_analysis::codeptr::flow::Blocker::BudgetExhausted,
            owner: Pc(0, 0x20),
            at_block: None,
            instruction: None,
            receiver: None,
            field: None,
            publications: 0,
            coordinate: None,
            callee: None,
            store: None,
            stack_interval: None,
            budget: Some(BudgetKind::Providers),
        });
        row.edit_joined().indirect_sites = Some(vec![
            IndirectRecord {
                block: Some(0),
                source: Some(Pc(0, 0x11)),
                kind: SiteKind::ComputedCall,
                origin: SiteOrigin::Field,
                completeness: Completeness::Corroborated,
                location: Some(0x5000),
                reason: None,
                targets: vec![Pc(0, 0x30)],
                evidence: IndirectEvidence {
                    writers: vec![FieldWriter {
                        function: Pc(0, 0x40),
                        source: Some(Pc(0, 0x41)),
                        block: 0,
                        instruction: 0,
                        target: Pc(0, 0x30),
                        base: 0x5000,
                        stride: 0,
                        count: Some(1),
                        parameter: None,
                        conditions: CodePtrConditions::default(),
                    }],
                    writer_accounting: Some(WriterAccounting {
                        field: FieldKey {
                            base: FieldBase::GlobalBase(0x5000),
                            byte_offset: 0,
                        },
                        coverage: WriterCoverage::OpaqueOrExternal,
                        installation: Some((
                            Pc(0, 0x42),
                            FreshStore {
                                block: 0,
                                instruction: 0,
                                source: Pc(0, 0x43),
                                table: 0x5000,
                                receiver_offset: 0,
                            },
                        )),
                    }),
                    secondary_rtti: vec![SecondaryRttiWitness {
                        primary_table: 0x6000,
                        secondary_table: 0x6020,
                        primary_store: (Pc(0, 0x50), 0, 0),
                        secondary_store: (Pc(0, 0x51), 0, 1),
                        constructor: Pc(0, 0x52),
                        displacement: 8,
                        type_descriptor: 0x7000,
                        target: Pc(0, 0x53),
                        conditions: CodePtrConditions::default(),
                    }],
                    ..IndirectEvidence::default()
                },
            },
            IndirectRecord {
                block: Some(1),
                source: Some(Pc(0, 0x12)),
                kind: SiteKind::ComputedCall,
                origin: SiteOrigin::TableRun,
                completeness: Completeness::Corroborated,
                location: None,
                reason: None,
                targets: vec![Pc(0, 0x31)],
                evidence: IndirectEvidence {
                    slot: Some(DispatchSlot { offset: 8, vptr: Some(0) }),
                    fresh: Some(ir_analysis::memory::Freshness {
                        allocator: Pc(0, 0x44),
                        fresh_unaliased: true,
                        bits: 64,
                        register: 0,
                        min_bytes: 16,
                        nullable: false,
                        aliases: 0,
                        depth: 0,
                        fresh_except_escaped_to: None,
                    }),
                    writers: vec![FieldWriter {
                        function: Pc(0, 0x45),
                        source: Some(Pc(0, 0x46)),
                        block: 0,
                        instruction: 0,
                        target: Pc(0, 0x31),
                        base: 0x8008,
                        stride: 0,
                        count: Some(1),
                        parameter: None,
                        conditions: CodePtrConditions::default(),
                    }],
                    ..IndirectEvidence::default()
                },
            },
        ]);
        row.edit_local().delegated_accesses.push(DelegatedAccess {
            access: Access::default(),
            block: 0,
            callee: Pc(0, 0x60),
            leaf: Pc(0, 0x61),
            leaf_site: (0, 0),
            leaf_source: None,
            leaf_field: None,
            tail: vec![(Pc(0, 0x61), 0, None)],
        });
        row.edit_call_facts().direct.push((0, Pc(0, 0x70), None));

        let collect = |r: &PublishedSummary| {
            let mut deps = BTreeSet::new();
            r.evidence_dependencies(|pc| {
                deps.insert(pc);
            });
            deps
        };
        let deps = collect(&row);
        for expected in [0x20, 0x40, 0x42, 0x45, 0x52, 0x53, 0x60, 0x61, 0x70] {
            assert!(deps.contains(&Pc(0, expected)), "missing {expected:#x} in {deps:?}");
        }

        row.edit_joined().transitive_globals.reads.push(GlobalSpan::UnknownGlobal);
        row.edit_joined().transitive_globals.writes.push(GlobalSpan::UnknownGlobal);
        let opaque_deps = collect(&row);
        assert!(!opaque_deps.contains(&Pc(0, 0x70)), "opaque globals must skip global_callees: {opaque_deps:?}");
        for expected in [0x20, 0x40, 0x42, 0x45, 0x52, 0x53, 0x60, 0x61] {
            assert!(opaque_deps.contains(&Pc(0, expected)), "missing {expected:#x} in {opaque_deps:?}");
        }
    }
}
