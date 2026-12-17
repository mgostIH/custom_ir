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
pub mod display;
mod edge;
pub use edge::EdgeKind;
pub mod driver;
mod flow_loss;
pub use flow_loss::FlowLoss;
mod globals;
pub use globals::{FieldCoordinate, MatchKind};
pub use semantic::{AdmissionCapabilities, AdmissionRejection, AdmittedNumeric, Capability, IdentityMismatch, NumericAdmission, NumericRejection, RegisterContext};
mod installed;
pub use installed::{InstalledProducer, InstalledLoad, Installation, LiveCall};
mod numeric;
pub use numeric::{CallerRanges, EntryCoverage, EntryWitness, ReturnRange};
mod field_deps;
pub use field_deps::{FieldDep, FieldRef, Mutation, MAX_FIELD_DEPS};
pub mod overlay;
mod query;
pub mod scorecard;
mod semantic;
mod ownership;
use ownership::validate_escape;
pub use ownership::{FieldBase, FieldKey, WriterAccounting, WriterCoverage, FatPointer, PairSource};
pub use semantic::{AnalysisAssumptions, BootMemory, ElfPlacement, EntryIdentity, ExecutionMode, ImageAdmission, ImagePlacement, MemoryBusPolicy, MxcsrAssumption, PeLoaderModel, PltGotModel, RelroModel, SemanticContract, SnapshotView};
mod session;
pub use session::{QueryPresentation, WorkspaceSession};
pub mod symbol;
pub mod trace;
pub mod whole;

use ir_analysis::stride::AddressArithmetic;
use ir_analysis::{Pc, project::Annotations};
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
    pub functions: Vec<FunctionSummary>,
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
            .then_some(Pc(arch_x86::LONG.0, self.base))
    }

    fn end(&self) -> u128 {
        u128::from(self.base) + u128::from(self.size)
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionSummary {
    pub entry: Pc,
    pub name: String,
    pub blocks: u32,
    pub ops: u32,
    /// Direct memory operations and their closure under the indexed call graph.
    #[serde(with = "compact::footprint")]
    pub direct_globals: GlobalFootprint,
    #[serde(with = "compact::footprint")]
    pub transitive_globals: GlobalFootprint,
    /// Presence of conditional control or a partial arithmetic operator in the body.
    #[serde(default, skip_serializing_if = "is_false")]
    pub arithmetic_candidate: bool,
    /// ABI scalar projection of the closed, bottom-up normal-return summary.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub return_range: Option<ReturnRange>,
    /// Post-SCC observations. Never implicit entry assumptions.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub caller_ranges: Option<CallerRanges>,
    /// Loader and raw-image evidence, absent if any part of coverage was unknown.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub entry_coverage: Option<EntryCoverage>,
    /// Loader and literal evidence collected independently of the caller join.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub entry_witness: Option<numeric::EntryWitness>,
    /// Per reachable direct site (block, destination, ABI lane, abstract value).
    /// The caller is this row; call_facts.direct binds the machine PC.
    #[serde(default, skip_serializing_if = "Vec::is_empty", with = "compact::observations")]
    pub call_observations: Vec<(u32,Pc,u16,Option<RegisterFact>)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub field_deps: Vec<FieldDep>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub field_deps_truncated: bool,
    /// A payload reached an unplaced load, entry lane or opaque register boundary.
    #[serde(default, skip_serializing_if = "is_false")]
    pub field_payload_incomplete: bool,
    /// Sparse directory of canonical installations referenced by local fresh dispatches.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fresh_stores: Vec<FreshStore>,
    /// Canonical table installations referenced by receiver-specific searches.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub receiver_stores: Vec<FreshStore>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub returning_tails: Vec<(u32, Pc, Pc)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub callback_checks: Vec<ownership::CallbackCheck>,
    /// Actual operands from the supplying calls, independent of consumers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub callback_actuals: Vec<ownership::Actual>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub callback_bindings: Vec<ownership::Binding>,
    /// Independent L1 receiver and immutable-word witnesses in transfer order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub receiver_scopes: Vec<ReceiverScope>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub publication_stores: Vec<ir_analysis::memory::Publication>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub checked_uses: Vec<ownership::CheckedUses>,
    /// Independent, ordered binding of each confined load to its installation.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub confined_loads: Vec<[u8; 32]>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub installed_loads: Vec<[u8; 32]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub installed_return: Option<Box<InstalledProducer>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub installations: Vec<Installation>,
    /// Loader/immutable prefixes at this writer, independent of consumers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub installed_tables: Vec<DispatchTable>,
    /// Unique L1 predecessors, in block-key order, for live crossing checks.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub installed_predecessors: Vec<(u32,u32)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub confined_return: Option<Box<ownership::ConfinedReturn>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub callback_stores: Vec<ownership::CallbackStore>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub registry_checks: Vec<ownership::RegistryCheck>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub registry_catalog: Option<Box<[u8; 32]>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inputs: Vec<u16>,
    /// Sorted, distinct subset of `inputs` witnessed locally or through closed calls.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub direct_inputs: Vec<u16>,
    /// Analysis could not finish collecting direct input witnesses.
    #[serde(default, skip_serializing_if = "is_false")]
    pub direct_inputs_incomplete: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub outputs: Vec<u16>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub preserved: Vec<u16>,
    /// Registers proved overwritten before any read at every canonical normal
    /// return, under the index's normal-memory contract.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub must_write_regs: Vec<u16>,
    #[serde(default, with = "ports", skip_serializing_if = "BTreeMap::is_empty")]
    pub input_types: BTreeMap<u16, String>,
    #[serde(default, with = "ports", skip_serializing_if = "BTreeMap::is_empty")]
    pub output_types: BTreeMap<u16, String>,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub machine_returns: u32,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub machine_return_sites: Vec<Pc>,
    #[serde(default, skip_serializing_if = "Vec::is_empty", with = "compact::calls")]
    pub calls: Vec<CallEdge>,
    /// Machine-call premises for trace comparison, not caller summaries.
    #[serde(default, skip_serializing_if = "trace::CallFacts::is_empty")]
    pub call_facts: trace::CallFacts,
    /// None means no site inventory was collected.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub indirect_sites: Option<Vec<IndirectRecord>>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub local_unresolved: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty", with = "compact::diagnostics")]
    pub diagnostics: Vec<String>,
    /// First failed value-flow derivation, in site inventory order.
    #[serde(default, skip_serializing_if = "Vec::is_empty", with = "flow_loss")]
    pub flow_losses: Vec<FlowLoss>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub failure: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub accesses: Vec<Access>,
    /// Local parameter-relative observations, never imported may-effects.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub param_fields: Vec<ParamField>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub param_fields_truncated: bool,
    /// Immutable dispatch prefixes containing this entry: (table, slot index).
    /// Membership suggests an ABI receiver, not a declaration of its type.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub method_slots: Vec<(u64, u16)>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub method_slots_truncated: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty", with = "compact::delegations")]
    pub delegated_accesses: Vec<DelegatedAccess>,
    /// Places of this function's own memory operations that `accesses`
    /// lists no coordinate for, by what they are relative to: an entry
    /// register (callers place those as `via_call` witnesses), the frame,
    /// or a chain of cells. Reads first in each pair.
    #[serde(default, skip_serializing_if = "RelativePlaces::is_empty")]
    pub unlisted: RelativePlaces,
    /// Present when some return is an exit only in one incoming link mode:
    /// the coverage a call establishing that mode imports. `effects` and
    /// `unknown_causes` then hold for any other caller.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub effects_mode: Option<LinkModeEffects>,
    /// `delegated_accesses` is a subset: a dedicated walk budget, an incomplete
    /// callee export, an export or per-function witness cap, or record fitting cut
    /// it. The reasons stay in `diagnostics`.
    #[serde(default, skip_serializing_if = "is_false")]
    pub delegation_truncated: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub shapes: Vec<String>,
    /// Observed immutable table installations relative to an input shape.
    /// They need not be the last writes on every path.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub receiver_stamps: Vec<ir_analysis::codeptr::flow::Stamp>,
    #[serde(default, skip_serializing_if = "EffectFlags::is_empty")]
    pub effects: EffectFlags,
    /// Local roots only; empty for inherited flags. Export truncation can
    /// block callers even when the body's own effect is fully described.
    #[serde(default, skip_serializing_if = "UnknownCauses::is_empty")]
    pub unknown_causes: UnknownCauses,
    /// Where this body's own unknown causes arose (V14): the first
    /// [`MAX_CAUSE_SITES`] per direction by block, then position.
    #[serde(default, skip_serializing_if = "UnknownSites::is_empty")]
    pub unknown_sites: UnknownSites,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub caller_dead: Vec<u16>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub unknown_callers: bool,
    /// Bottom-up: register values proved at every modeled return to the
    /// caller, for any caller and entry state, under the index's contracts.
    /// An absent register is unconstrained; traps and nonreturning paths say nothing.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub returns: Vec<RegisterFact>,
    /// The incoming link-mode bit `returns` is conditional on, when some
    /// return is an exit only in that mode.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub returns_mode: Option<bool>,
    /// Top-down: what reachable known direct call sites hold in this
    /// function's input registers. Evidence about those sites, never a fact
    /// about the function: its other callers are unknown, and no analysis of
    /// its body used these values.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub caller_arguments: Vec<CallerArgument>,
    /// Some known caller failed analysis or transfers here through a computed
    /// target, so `caller_arguments` omits its sites even among known callers.
    #[serde(default, skip_serializing_if = "is_false")]
    pub caller_arguments_incomplete: bool,
    /// This body, or one it calls directly or below, holds an instruction the
    /// lifter did not model. The row describes the modeled instructions only:
    /// what that instruction reads, writes and transfers to is not in it, and
    /// it lists no register as preserved. Presence in the analyzed code, not a
    /// proof that an execution reaches it.
    #[serde(default, skip_serializing_if = "is_false")]
    pub unmodeled: bool,
    /// Such an instruction is in this body itself.
    #[serde(default, skip_serializing_if = "is_false")]
    pub unmodeled_here: bool,
    /// Local modeled SSE sites guarded by the supported MXCSR control profile.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub mxcsr_guard_sites: u32,
    /// Bottom-up: where the address in a result register points at every
    /// modeled return, for any caller, relative to this function's entry
    /// state. One entry per register, sorted; a register without one is not
    /// known to hold an address of a described place. A register whose every
    /// place is a constant address has none: `returns` describes such values.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub return_origins: Vec<ReturnOrigin>,
    /// Recorded may-access regions based on a repeated pointer path. These
    /// come from the modeled summary, including callees, not a local site or
    /// a field at a fixed global coordinate.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub regular_accesses: Vec<RegularAccess>,
    /// Partial normal-return claims. Claims without scope and basis metadata
    /// are not transferable.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub return_remainders: Vec<ReturnRemainder>,
    /// Scope obligations discharged at reachable direct calls in this body.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub remainder_uses: Vec<RemainderUse>,
    /// Fields definitely written with these payloads on every modeled return.
    /// If `effects_mode` exists, only calls establishing its bit are covered.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub out_writes: Vec<OutWrite>,
    /// Places linked callees write on return, relative to their call arguments.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub linked_initializers: Vec<ir_analysis::effects::LinkedInitializer>,
    /// A function this one calls, directly or below, was analyzed as the
    /// body its project declares in place of the lifted one, or this one was.
    /// Every fact of the row that crosses such a call holds only if the
    /// declared bodies describe those functions.
    #[serde(default, skip_serializing_if = "is_false")]
    pub declared: bool,
    /// This function itself was analyzed as its declared body: the row
    /// describes that body, not the instructions at the entry.
    #[serde(default, skip_serializing_if = "is_false")]
    pub declared_here: bool,
    /// A known call site behind `caller_arguments` or `caller_dead` is in a
    /// function marked `declared`: that evidence may rest on a declared body.
    #[serde(default, skip_serializing_if = "is_false")]
    pub declared_callers: bool,
    /// Analysis of this body or a callee used a receipt proved against the lifted code.
    #[serde(default, skip_serializing_if = "is_false")]
    pub proved_receipt: bool,
    /// This function itself was analyzed using its proved receipt.
    #[serde(default, skip_serializing_if = "is_false")]
    pub proved_receipt_here: bool,
    /// Known-caller evidence was observed in a row marked `proved_receipt`.
    #[serde(default, skip_serializing_if = "is_false")]
    pub proved_receipt_callers: bool,
    /// A function this one calls, directly or below, is another image's,
    /// analyzed as the summary that image's index exports (V14): every fact
    /// of the row crossing such a call holds only if that index describes the
    /// library the process loads.
    #[serde(default, skip_serializing_if = "is_false")]
    pub linked_library: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub partial_types: bool,
    /// Exact address operands in this body, not necessarily memory accesses.
    #[serde(default, skip_serializing_if = "Vec::is_empty", with = "compact::data_refs")]
    pub data_refs: Vec<DataRef>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub data_refs_truncated: bool,
    /// Omitted call argument tuples while fitting the archival row.
    #[serde(default, skip_serializing_if = "is_false")]
    pub call_args_truncated: bool,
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

    fn valid(&self) -> bool {
        let rooted = |root, base: u64, register: u16, through: bool, loaded: u16| match root {
            PlaceRoot::Constant => register == 0 && !through && loaded == 0,
            PlaceRoot::LoadedWord => register == 0 && !through && (1..=64).contains(&loaded),
            PlaceRoot::EntryRegister => base == 0 && !through && loaded == 0,
            PlaceRoot::LoadedThrough => base == 0 && register == 0 && through && loaded == 0,
        };
        let loads = self.inner.len() + usize::from(self.through.is_some())
            + usize::from(self.cells().next().is_some_and(|cell| cell.root == PlaceRoot::LoadedWord));
        self.word < 64 && loads <= MAX_PLACE_LOADS
            && rooted(self.root, self.base, self.register, self.through.is_some(), self.loaded_bits)
            && (self.inner.is_empty() || self.through.is_some())
            && self.bounds.is_none_or(|(low, high)| self.stride != 0 && low <= high)
            && self.cells().enumerate().all(|(i, cell)| cell.word < 64 && (1..=64).contains(&cell.bits)
                && rooted(cell.root, cell.base, cell.register, i != 0, cell.loaded_bits))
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

    fn validate(&self) -> Result<(), &'static str> {
        let mask = if (1..=64).contains(&self.bits) { u64::MAX >> (64 - self.bits) } else { return Err("invalid register width") };
        let sign = 1i128 << (self.bits - 1);
        if self.unsigned.0 > self.unsigned.1 || self.unsigned.1 > mask || self.signed.0 > self.signed.1
            || i128::from(self.signed.0) < -sign || i128::from(self.signed.1) >= sign
            || self.known_zero & self.known_one != 0 || (self.known_zero | self.known_one) & !mask != 0
        {
            return Err("inconsistent register bounds");
        }
        // The signed range as unsigned intervals of this width.
        let (low, high) = (self.signed.0 as u64 & mask, self.signed.1 as u64 & mask);
        let intervals = if (self.signed.0 < 0) == (self.signed.1 < 0) { [(low, high), (1, 0)] } else { [(0, high), (low, mask)] };
        let both = intervals.map(|(from, to)| (from.max(self.unsigned.0), to.min(self.unsigned.1)));
        if !both.iter().any(|&(from, to)| from <= to && self.next(from, mask).is_some_and(|value| value <= to)) {
            return Err("register bounds admit no value");
        }
        Ok(())
    }

    /// The least value at or above `from` that has the known bits.
    fn next(&self, from: u64, mask: u64) -> Option<u64> {
        let fixed = self.known_zero | self.known_one;
        let wrong = (from ^ self.known_one) & fixed;
        if wrong == 0 {
            return Some(from);
        }
        // Above the highest disagreeing bit `from` already has the known bits.
        let top = 1u64 << (63 - wrong.leading_zeros());
        if self.known_one & top != 0 {
            return Some(from & !(top - 1) | top | self.known_one & (top - 1));
        }
        // A one where a zero is known: carry into the lowest free zero bit above it.
        let carry = (!from & !fixed & mask & !(top | (top - 1))).isolate_lowest_one();
        (carry != 0).then(|| from & !(carry - 1) | carry | self.known_one & (carry - 1))
    }

    /// Whether `value` satisfies all three bounds.
    fn admits(&self, value: u64) -> bool {
        let shift = 64 - self.bits;
        let signed = ((value << shift) as i64) >> shift;
        (self.unsigned.0..=self.unsigned.1).contains(&value) && (self.signed.0..=self.signed.1).contains(&signed)
            && value & self.known_zero == 0 && value & self.known_one == self.known_one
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

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SiteOrigin { Constant, Table, TableRun, Field, Param, Unclassified }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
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
    pub reason: Option<String>,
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
        self.reason.as_deref() == Some("shape_scoped_callback_field")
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

impl ReceiverScope {
    fn matches(&self, row: &FunctionSummary, site: &IndirectRecord, bits: u16) -> bool {
        let step = i64::from(bits / 8);
        let Some(vptr) = self.slot.vptr else { return false };
        if !site.supports_receiver_scan(self.scan) || self.block >= row.blocks || self.source.0 != row.entry.0
            || Some(self.block) != site.block || Some(self.source) != site.source || self.kind != site.kind
            || Some(self.scan) != site.evidence.receiver_scan || Some(self.slot) != site.evidence.slot
            || dispatch::slot_index(self.slot.offset,bits).is_none() || vptr % step != 0
            || self.words.len() != site.evidence.writers.len() { return false; }
        if let Some(store) = self.installation {
            if store.receiver_offset != vptr || row.receiver_stores.binary_search(&store).is_err() { return false; }
        } else if self.scan != ReceiverScan::Scoped || row.method_slots_truncated || row.method_slots.is_empty() {
            return false;
        }
        self.words.iter().zip(&site.evidence.writers).all(|(&(address,target),w)| {
            let Some(table) = address.checked_sub(self.slot.offset as u64) else { return false };
            w.source.is_some() && w.parameter.is_none() && w.stride == 0 && w.count == Some(1)
                && w.base == address && w.target == target && table != 0 && table.is_multiple_of(step as u64)
                && address.checked_add(step as u64).is_some()
                && match self.installation {
                    Some(store) => table == store.table,
                    None => row.method_slots.binary_search_by_key(&table, |s| s.0).is_ok(),
                }
        })
    }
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
            && self.installed.is_none()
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

// Keep register IDs numeric in JSON, including inside the tagged record envelope.
// JSON object keys would silently turn them into strings in serde's buffered variant.
mod ports {
    use std::{collections::BTreeMap, fmt};
    use serde::{Deserializer, Serializer, de::{Error, SeqAccess, Visitor}};
    pub fn serialize<S: Serializer>(ports: &BTreeMap<u16,String>, s: S) -> Result<S::Ok,S::Error> {
        s.collect_seq(ports)
    }
    pub fn deserialize<'de,D: Deserializer<'de>>(d:D) -> Result<BTreeMap<u16,String>,D::Error> {
        struct Ports;
        impl<'de> Visitor<'de> for Ports {
            type Value=BTreeMap<u16,String>;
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

// V26 carries analysis limitations in the row diagnostics. This one applies
// to the entire SCC and its callers, not just the instruction doing the load.
const STATIC_ONLY_READS: &str = "static-only executable reads: register transfers and semantic exports withheld";
const BOUND_DISPATCH_READS: &str = "load-bound dispatch only: register transfers and semantic exports withheld";
const OPAQUE_STATIC_CALLS: &str = "load-bound callees analyzed as opaque ABI calls";

fn static_marker(d: &str) -> bool { matches!(d, STATIC_ONLY_READS | BOUND_DISPATCH_READS) }

/// QIDX v10 projects these claims from source records, not the cache.
/// Each opaque boundary must be witnessed by a restricted callee.
#[derive(Default)]
struct SplitMarkers {
    bodies: Vec<(Pc, String)>,
    static_only: BTreeSet<Pc>,
    barriers: BTreeSet<Pc>,
}

// Opaque summaries cut dependencies only *between* regions. A direct-call
// cycle is solved jointly and therefore cannot contain both kinds of rows.
// Transposing the graph (as in QIDX's caller directory) preserves SCCs.
fn validate_static_components<I: Iterator<Item = usize>>(count: usize,
    adjacent: impl Fn(usize) -> I, restricted: impl Fn(usize) -> bool) -> Result<(), String> {
    let edges: Vec<Vec<_>> = (0..count).map(|i| adjacent(i).collect()).collect();
    for members in ir_analysis::module::components::callee_first(&edges) {
        if let [first, rest @ ..] = members.as_slice() && !rest.is_empty()
            && rest.iter().any(|&i| restricted(i) != restricted(*first)) {
            return Err("mixed static-only and numeric rows in a recursive component".into());
        }
    }
    Ok(())
}

fn validate_boundary(entry: Pc, failed: bool, effects: &EffectFlags) -> Result<(), String> {
    if !failed && !(effects.unknown_call && effects.unknown_read && effects.unknown_write && effects.host_observer) {
        return Err(format!("non-opaque effects at split-view boundary {entry}"));
    }
    Ok(())
}

fn validate_markers(diagnostics: &[String], semantic: &SemanticContract) -> Result<(), String> {
    let mut markers = diagnostics.iter().map(String::as_str).filter(|&d| static_marker(d) || d == OPAQUE_STATIC_CALLS);
    if let Some(marker) = markers.next() && (semantic.admission.split_views_sha256.is_none() || markers.next().is_some()
        || marker != STATIC_ONLY_READS && !matches!(semantic.placement, ImagePlacement::Pe32Plus { .. })) {
        return Err("inconsistent split-view analysis markers".into());
    }
    Ok(())
}

impl FunctionSummary {
    /// Static dispatch analysis folded a word absent from the concrete image,
    /// here or in a dependency. The row cannot certify register dataflow.
    pub fn static_only_reads(&self) -> bool {
        self.diagnostics.iter().any(|d| static_marker(d))
    }

    /// Some loaders do not establish stable bindings even for dispatch.
    /// Those rows can only contribute candidates, not exclusions or flow.
    fn unbound_static_reads(&self) -> bool {
        self.diagnostics.iter().any(|d| d == STATIC_ONLY_READS)
    }

    fn validate_static_only<'a>(&self, calls: impl Iterator<Item=&'a CallEdge>) -> Result<(), String> {
        if self.opaque_static_calls() { validate_boundary(self.entry, self.failure.is_some(), &self.effects)?; }
        if !self.static_only_reads() { return Ok(()); }
        let unbound = self.unbound_static_reads();
        if self.return_range.is_some() || !self.returns.is_empty() || !self.out_writes.is_empty()
            || self.returns_mode.is_some() || !self.return_origins.is_empty() || !self.return_remainders.is_empty()
            || !self.remainder_uses.is_empty() || !self.preserved.is_empty() || !self.must_write_regs.is_empty()
            || self.call_observations.iter().any(|o| o.3.is_some()) || !self.call_facts.computed.is_empty()
            || unbound && self.indirect_sites.iter().flatten().any(|s| s.completeness == Completeness::Exhaustive
                || s.evidence.receiver_scan.is_some())
            || calls.into_iter().any(|e| !e.args.is_empty() || e.reads.is_some() || unbound && e.kind.exhaustive()) {
            return Err(format!("invalid proof from static-only executable reads at {}", self.entry));
        }
        Ok(())
    }

    fn opaque_static_calls(&self) -> bool {
        self.diagnostics.iter().any(|d| d == OPAQUE_STATIC_CALLS)
    }

    fn validate_static_closure(&self, marked: impl Fn(Pc) -> bool) -> Result<(), String> {
        if !self.static_only_reads() && self.global_callees().any(marked) != self.opaque_static_calls() {
            return Err(format!("missing static-only executable dependency at {}", self.entry));
        }
        Ok(())
    }

    /// Return values and caller argument evidence of an analyzed function.
    fn validate_values(&self) -> Result<(), String> {
        let facts = !self.returns.is_empty() || self.returns_mode.is_some()
            || !self.caller_arguments.is_empty() || self.caller_arguments_incomplete;
        self.validate_places()?;
        self.validate_out_writes()?;
        if !facts && !self.unmodeled && !self.unmodeled_here {
            return Ok(());
        }
        let invalid = |what: &str| format!("register values of {}: {what}", self.entry);
        if facts && self.failure.is_some() {
            return Err(invalid("a failed function certifies none"));
        }
        if self.unmodeled_here && !self.unmodeled || self.unmodeled && !self.preserved.is_empty() {
            return Err(invalid("an unmodeled instruction is marked inconsistently"));
        }
        if !self.returns.is_sorted_by(|a, b| a.register < b.register) || (self.returns.is_empty() && self.returns_mode.is_some())
            || (self.unmodeled && !self.returns.is_empty())
        {
            return Err(invalid("returns are not one fact per register"));
        }
        if !self.caller_arguments.is_sorted_by(|a, b| a.register < b.register)
            || (self.caller_arguments.is_empty() && self.caller_arguments_incomplete)
        {
            return Err(invalid("caller arguments are not one summary per register"));
        }
        for fact in self.returns.iter().chain(self.caller_arguments.iter().filter_map(|a| a.value.as_ref())) {
            fact.validate().map_err(invalid)?;
        }
        for argument in &self.caller_arguments {
            let constants = &argument.constants;
            // Each kept constant and each kept origin stands for at least one
            // site of its own kind, cut list or not.
            let listed = u32::try_from(constants.len()).unwrap_or(u32::MAX);
            let traced = argument.origins.iter().fold(0u32, |sum, origin| sum.saturating_add(origin.sites));
            if argument.sites == 0 || argument.nonconstant_sites > argument.sites
                || argument.value.is_some_and(|value| value.register != argument.register
                    || !constants.iter().all(|&constant| value.admits(constant)))
                || constants.len() > MAX_ARGUMENT_CONSTANTS || !constants.is_sorted_by(|a, b| a < b)
                || argument.origins.len() > MAX_ARGUMENT_ORIGINS || !argument.origins.is_sorted_by(|a, b| a < b)
                || traced > argument.nonconstant_sites
                || argument.origins.iter().any(|origin| origin.sites == 0 || origin.word >= 64
                    || origin.bounds.is_some_and(|(lo, hi)| lo > hi || origin.stride == 0))
            {
                return Err(invalid("inconsistent caller argument summary"));
            }
            // Every exact site lists its constant unless the list was cut,
            // which takes more distinct constants than it keeps. A saturated
            // site count no longer gives the number of exact sites.
            let exact = argument.sites - argument.nonconstant_sites;
            if argument.constants_truncated && constants.len() != MAX_ARGUMENT_CONSTANTS
                || argument.sites != u32::MAX && (listed > exact || (listed == 0) != (exact == 0)
                    || argument.constants_truncated && exact <= listed)
            {
                return Err(invalid("inconsistent caller argument summary"));
            }
        }
        Ok(())
    }

    /// Validate return origins, remainders and declared-body marks.
    fn validate_places(&self) -> Result<(), String> {
        use ir_analysis::value::RemainderTransport;
        if !self.remainder_uses.is_empty() && (self.failure.is_some() || self.unmodeled
            || !self.remainder_uses.is_sorted_by(|a, b| (a.block, a.claim.register) < (b.block, b.claim.register))
            || self.remainder_uses.iter().any(|site| site.block >= self.blocks || !site.claim.scoped.valid()
                || matches!(&site.claim.scoped.basis.transport, RemainderTransport::Linked { image_sha1 } if !is_sha1(image_sha1))))
        {
            return Err(format!("invalid scoped remainder uses of {}", self.entry));
        }
        if !self.regular_accesses.is_empty() && (self.failure.is_some()
            || !self.regular_accesses.is_sorted_by(|a, b| a < b)
            || self.regular_accesses.iter().any(|access| access.bits == 0
                || !access.place.valid() || !access.place.cells().any(|cell| cell.repeated)))
        {
            return Err(format!("invalid regular-path accesses of {}", self.entry));
        }
        let marked = self.declared || self.declared_here || self.declared_callers;
        if self.return_origins.is_empty() && self.return_remainders.is_empty() && !marked {
            return Ok(());
        }
        let invalid = |what: &str| format!("return places of {}: {what}", self.entry);
        if self.failure.is_some() && (!self.return_origins.is_empty() || !self.return_remainders.is_empty()) {
            return Err(invalid("a failed function certifies none"));
        }
        if self.declared_here && !self.declared {
            return Err(invalid("a declared body is marked inconsistently"));
        }
        if self.unmodeled && !(self.return_origins.is_empty() && self.return_remainders.is_empty()) {
            return Err(invalid("an unmodeled instruction leaves no proved return"));
        }
        if !self.return_origins.is_sorted_by(|a, b| a.register < b.register)
            || !self.return_remainders.is_sorted_by(|a, b| a.register < b.register)
        {
            return Err(invalid("not one entry per register"));
        }
        if self.return_remainders.iter().filter_map(|claim| claim.scoped.as_ref()).any(|scoped| {
            !scoped.valid()
                || matches!(&scoped.basis.transport, RemainderTransport::Linked { image_sha1 } if !self.linked_library || !is_sha1(image_sha1))
        }) {
            return Err(invalid("invalid scoped return remainder"));
        }
        for origin in &self.return_origins {
            if !Self::valid_return_places(&origin.places) {
                return Err(invalid("inconsistent return origin"));
            }
        }
        Ok(())
    }

    fn valid_return_places(places: &[ReturnPlace]) -> bool {
        !places.is_empty() && places.len() <= MAX_RETURN_PLACES && places.is_sorted_by(|a, b| a < b)
            && places.iter().all(ReturnPlace::valid)
    }

    fn validate_out_writes(&self) -> Result<(), String> {
        if self.out_writes.is_empty() { return Ok(()); }
        let invalid = |what: &str| format!("out-writes of {}: {what}", self.entry);
        if self.failure.is_some() || self.unmodeled || self.effects.unknown_call
            || self.effects_mode.map_or(self.effects.unknown_write || self.effects.unresolved_indirect,
                |mode| mode.unknown_write || mode.unresolved_indirect)
        {
            return Err(invalid("requires a closed write footprint"));
        }
        let key = |w: &OutWrite| (w.return_min_bytes.is_some(), w.register, w.offset, w.bits);
        if self.out_writes.len() > ir_analysis::effects::MAX_OUT_WRITES
            || !self.out_writes.is_sorted_by(|a, b| key(a) < key(b))
        {
            return Err(invalid("fields are not bounded, sorted and unique"));
        }
        for field in &self.out_writes {
            if field.bits == 0 || field.bits > 64 || !field.bits.is_multiple_of(8) || !(field.bits / 8).is_power_of_two()
                || field.places.is_empty() && field.value.is_none() && field.dispatch_table.is_none()
                || field.dispatch_table.is_some() && (!self.linked_library || field.value.is_some() || !field.places.is_empty())
                || !field.places.is_empty() && !Self::valid_return_places(&field.places)
                || field.return_min_bytes.is_some_and(|bytes| !self.declared || !self.outputs.contains(&field.register)
                    || u64::try_from(field.offset).ok().and_then(|offset| offset.checked_add(u64::from(field.bits / 8)))
                        .is_none_or(|end| end > bytes))
            {
                return Err(invalid("inconsistent field"));
            }
            if let Some(value) = field.value {
                if value.bits != field.bits || value.register != field.register {
                    return Err(invalid("field bounds do not match its store"));
                }
                value.validate().map_err(invalid)?;
            }
        }
        Ok(())
    }

    /// Every effect and completeness flag of a row, by its display name, with
    /// whether this row has it.
    pub fn flags(&self) -> [(&'static str, bool); FLAGS] {
        let e = &self.effects;
        [
            ("unresolved-local", self.local_unresolved),
            ("unresolved-indirect", e.unresolved_indirect),
            ("unknown-call", e.unknown_call),
            ("unknown-read", e.unknown_read),
            ("unknown-write", e.unknown_write),
            ("device-read", e.device_read),
            ("device-write", e.device_write),
            ("barrier", e.barrier),
            ("trap", e.trap),
            ("read-input", e.read_input),
            ("guarded-effects", e.guarded),
            ("range-specialized-effects", e.range_specialized),
            ("declared-contract", self.declared),
            ("proved-receipt", self.proved_receipt),
            ("unmodeled-instruction", self.unmodeled),
            ("via_call-truncated", self.delegation_truncated),
            ("linked-library", self.linked_library),
            ("partial-types", self.partial_types),
        ]
    }
}

/// How many flags [`FunctionSummary::flags`] lists.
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

fn valid_arithmetic(abi: &arch_common::Abi<'_>, arithmetic: AddressArithmetic, raw: i64) -> bool {
    match arithmetic {
        AddressArithmetic::Native => true,
        AddressArithmetic::SignExtended { word, .. } => {
            matches!(abi.pointer_displacement, arch_common::PointerDisplacement::SignExtended(w) if w == word)
                && word == ir_core::ast::Width::B32 && i32::try_from(raw).is_ok()
        }
    }
}

impl CallEdge {
    fn validate_args(&self, failed: bool, model: Option<(&dyn arch_common::Lifter, &arch_common::Abi<'_>)>) -> bool {
        self.args.is_empty() || !failed && self.kind.is_direct()
            && self.args.len() <= MAX_CALL_SITE_ARGS
            && self.args.is_sorted_by(|a, b| a.register < b.register)
            && (model.is_some() || !self.args.iter().any(|a| matches!(a.value,
                CallArgValue::Param { arithmetic: AddressArithmetic::SignExtended { .. }, .. })))
            && model.is_none_or(|(lifter, abi)| self.args.iter().all(|arg| {
                let register = ir_core::ast::RegId(arg.register);
                abi.is_arg_register(register)
                    && match arg.value {
                        CallArgValue::Param { reg, off, arithmetic } => abi.is_arg_register(ir_core::ast::RegId(reg))
                            && valid_arithmetic(abi, arithmetic, off),
                        CallArgValue::Const { v } => lifter.register(register)
                            .is_some_and(|desc| u128::from(v) >> desc.width.bits().min(64) == 0),
                        CallArgValue::Frame { .. } | CallArgValue::GlobalWord { .. } => true,
                    }
            }))
    }
}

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
    /// `native` or `sext_word:<bits>:<outer-offset>`; the latter's numbers are decimal.
    pub arithmetic: String,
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
    pub index_kind: Option<String>,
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
    fn direct_addr(&self) -> Option<u64> {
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

/// Local cause sites per direction ([`FunctionSummary::unknown_sites`]).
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

    /// Each list holds at most the cap, in block then position order, of
    /// causes its direction lists, of operations and blocks the row has.
    fn validate(&self, row: &FunctionSummary) -> Result<(), String> {
        for (sites, causes, truncated) in [(&self.read, row.unknown_causes.read, self.read_truncated),
            (&self.write, row.unknown_causes.write, self.write_truncated)]
        {
            let key = |site: &CauseSite| (site.block, site.op.map_or(u64::MAX, u64::from), site.cause);
            if sites.len() > MAX_CAUSE_SITES || (truncated && sites.len() != MAX_CAUSE_SITES)
                || sites.windows(2).any(|pair| key(&pair[0]) >= key(&pair[1]))
            {
                return Err(format!("cause sites of {} are out of order or over the cap", row.entry));
            }
            if let Some(site) = sites.iter().find(|site| !causes.contains(site.cause) || site.block >= row.blocks
                || site.op.is_some_and(|op| op >= row.ops))
            {
                return Err(format!("cause site {site:?} of {} names a cause or site the row lacks ({} blocks, {} ops, causes {:?})",
                    row.entry, row.blocks, row.ops, causes.iter().collect::<Vec<_>>()));
            }
        }
        Ok(())
    }
}

fn is_false(value: &bool) -> bool {
    !*value
}

fn is_zero<T: Default + PartialEq>(value: &T) -> bool {
    *value == T::default()
}

/// The only supported snapshot wire version.
pub const CURRENT_SCHEMA_VERSION: u32 = 27;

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
/// Extra bytes for the trailer beyond [`MAX_INDEX_BYTES`]. A trailer marker
/// exists only for a row within a few bytes of [`MAX_RECORD_BYTES`], so at most
/// 128 fit in the rows' budget; each takes under 32 bytes.
const TRAILER_ALLOWANCE: usize = 8 * 1024;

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
    Reuse { leaf: bool, fingerprint: String, schedule: String, evicted: bool, evaluations_refused: bool, components: usize },
    /// One component's record, after its table's head.
    Component { data: C },
    /// Consecutive fragments of one oversized component record. No replay
    /// evidence may be dropped to make an optional cache row fit.
    ComponentPart { json: String, last: bool },
    End {
        objects: usize,
        functions: usize,
        /// Rows whose `delegation_truncated` marker alone would not fit the record limit.
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        delegation_truncated: Vec<Pc>,
    },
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
    pub schedule: String,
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
        let mut digest = session::sha256::Sha256::new();
        serde_json::to_writer(&mut digest, self).map_err(|error| error.to_string())?;
        Ok(digest.finish().iter().map(|byte| format!("{byte:02x}")).collect())
    }

    fn validate(&self, entries: &BTreeMap<Pc, &FunctionSummary>, linked: &[DispatchTable], header: &Header) -> Result<(), String> {
        if !self.summaries_included && (!self.tables.is_empty() || self.symbols.iter().any(|e| e.summary.is_some())) {
            return Err("names-only export table carries summaries or dispatch tables".into());
        }
        let conservative = header.semantic_contract.assumptions.conservative_host_observations();
        let (start, end) = self.image;
        if start >= end {
            return Err("an export table's image range is empty".into());
        }
        if self.tables.len() > dispatch::MAX_TABLES || !self.tables.is_sorted_by(|a, b| {
            a.geometry().zip(b.geometry()).is_some_and(|((_, end), (start, _))| end <= start)
        }) {
            return Err("exported dispatch tables overlap, are unsorted, or exceed the table cap".into());
        }
        let format = query::register_model(header).map(|(_,abi)| dispatch::word_format(abi));
        for table in &self.tables {
            let (base, end) = table.geometry().ok_or("malformed exported dispatch table")?;
            if format != Some((table.bits,table.big_endian)) { return Err("malformed exported dispatch table for ABI".into()); }
            let own = (start..self.image.1).contains(&base);
            let valid = if own {
                end <= self.image.1 && table.targets.iter().all(|target| {
                    (start..self.image.1).contains(&target.1)
                        && entries.get(target).is_some_and(|row| row.failure.is_none())
                })
            } else {
                dispatch::layout(linked, base) == Some(table)
            };
            if !valid || table.targets.iter().any(|target| dispatch::contains_address(&self.tables, target.1)) {
                return Err("exported dispatch layout names an out-of-range table or target".into());
            }
        }
        let out_of_order = |a: &Export, b: &Export| (&a.name, a.ordinal) >= (&b.name, b.ordinal);
        if self.symbols.windows(2).any(|pair| out_of_order(&pair[0], &pair[1])) {
            return Err("export symbols are not sorted by name and ordinal, or repeat".into());
        }
        for export in &self.symbols {
            if export.name.is_none() && export.ordinal.is_none() || export.entry.is_some() && export.forward.is_some()
                || export.summary.is_some() && export.entry.is_none()
            {
                return Err(format!("export {:?}/{:?}: needs a name or ordinal, and at most one function or forwarder", export.name, export.ordinal));
            }
            if let Some(summary) = &export.summary {
                if header.semantic_contract.admission.split_views_sha256.is_some() {
                    let row = export.entry.and_then(|entry| entries.get(&entry)).ok_or("missing split executable export row")?;
                    if row.static_only_reads() && query::register_model(header).is_none_or(|(_,abi)| {
                        if row.unbound_static_reads() { !summary.is_dispatch_only(abi) }
                        else { !summary.is_opaque_binding(abi, row.declared) }
                    }) {
                        return Err(format!("semantic export from static-only executable reads at {}", row.entry));
                    }
                }
                summary.validate()?;
                if conservative {
                    summary.validate_conservative_unmodeled()?;
                }
                summary.validate_dispatch_tables(|base, bits, big_endian| {
                    self.tables.binary_search_by_key(&base, |table| table.base).ok()
                        .is_some_and(|i| self.tables[i].matches(bits, big_endian))
                })?;
                if let Some(flow) = &summary.flow && (Some(flow.entry) != export.entry
                    || entries.get(&flow.entry).is_none_or(|row| !row.matches_export(flow, &self.tables))
                    || !(start..end).contains(&flow.entry.1) || entries.get(&flow.entry).is_none_or(|row|
                        row.failure.is_some() || row.declared != flow.fresh.is_some())
                    || flow.fresh.as_ref().is_some_and(|origin| {
                        !header.semantic_contract.exclusive_allocator(origin.allocator)
                            || !(start..end).contains(&origin.allocator.1)
                            || !origin.escape_in_window(start, end)
                            || !entries[&flow.entry].validate_return_escape(origin, &flow.stamps, header, |pc| entries.get(&pc).copied())
                            || query::register_model(header).is_none_or(|(_, abi)| !origin.valid_for(abi))
                    })
                    || flow.stamps.iter().any(|s| !(start..end).contains(&s.store.1) || !(start..end).contains(&s.writer.1)
                        || s.writer.0 != s.store.0 || entries.get(&s.writer).is_none_or(|row| row.failure.is_some())
                        || !(start..end).contains(&s.table) || dispatch::layout(&self.tables, s.table).is_none_or(|layout|
                            !layout.flow_prefix(flow.fresh.as_ref().map_or(layout.bits, |o| o.bits), None)))) {
                    return Err("invalid linked flow entry, witness or table".into());
                }
            }
        }
        Ok(())
    }
}

type OwnedRecord = Record<Header, Annotations, ObjectName, FunctionSummary, Export, whole::archive::Owned, Vec<DispatchTable>, Vec<Pc>>;
type BorrowedRecord<'a> = Record<&'a Header, &'a Annotations, &'a ObjectName, &'a FunctionSummary, &'a Export, whole::archive::Borrowed<'a>, &'a [DispatchTable], &'a [Pc], &'a str>;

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
            let Ok(worker) = std::thread::Builder::new().spawn_scoped(scope, move || chunk.map(f).collect::<Vec<_>>()) else { break };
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
fn record_bytes(summary: &FunctionSummary) -> Option<usize> {
    let row: BorrowedRecord<'_> = Record::Function { data: summary };
    serde_json::to_vec(&row).ok().map(|bytes| bytes.len())
}

/// Whether `summary` fits the per-record limit [`Index::write`] enforces.
fn fits_record(summary: &FunctionSummary) -> bool {
    record_bytes(summary).is_some_and(|bytes| bytes < MAX_RECORD_BYTES)
}

#[derive(Default)]
struct RequiredSlots {
    layouts: BTreeSet<Pc>,
    methods: BTreeSet<(Pc,u64,u16)>,
}

/// Optional evidence never stops a row from publishing. Drop exact address
/// operands and call argument values before reducing delegated witnesses.
/// Delegated witnesses shrink by per-field depth, then their notes shrink
/// to the bare marker. If even the typed marker does not fit, the second
/// result is true and [`Index::write`] puts the mark in the trailer.
/// A row whose primary content is still too large fails to publish.
fn fit_record<'a>(summary: &'a FunctionSummary, required: &RequiredSlots) -> (Cow<'a, FunctionSummary>, bool) {
    if fits_record(summary) {
        return (Cow::Borrowed(summary), false);
    }
    let mut fitted = summary.clone();
    // Optional abstention notes must never displace analysis evidence.
    let before = fitted.diagnostics.len();
    fitted.diagnostics.retain(|d| !matches!(d.split_once(' '),
        Some(("return-site-encoding" | "return-reject" | "stack-reject" | "factory-reject", _))));
    if before != fitted.diagnostics.len() && fits_record(&fitted) { return (Cow::Owned(fitted), false); }
    if !fitted.flow_losses.is_empty() {
        fitted.flow_losses.clear();
        if fits_record(&fitted) { return (Cow::Owned(fitted), false); }
    }
    if !fitted.field_deps.is_empty() {
        fitted.field_deps.clear();
        fitted.field_deps_truncated = true;
        if fits_record(&fitted) { return (Cow::Owned(fitted), false); }
    }
    if !fitted.param_fields.is_empty() && !required.layouts.contains(&summary.entry) {
        fitted.param_fields.clear();
        fitted.param_fields_truncated = true;
        if fits_record(&fitted) { return (Cow::Owned(fitted), false); }
    }
    if !fitted.method_slots.is_empty() {
        fitted.method_slots.retain(|&(table,slot)| required.methods.contains(&(summary.entry,table,slot)));
        fitted.method_slots_truncated |= fitted.method_slots.len() != summary.method_slots.len();
        // An incoming receiver needs a complete membership inventory.
        // Keep positive targets but retire the exclusion and its binding
        // together. Locally installed receivers do not use membership.
        let mut scans = fitted.indirect_sites.iter_mut().flatten().filter(|s| s.evidence.receiver_scan.is_some());
        fitted.receiver_scopes.retain(|scope| {
            let site = scans.next();
            if scope.installation.is_some() { return true; }
            if let Some(site) = site { site.clear_receiver_scan(); }
            false
        });
        if fits_record(&fitted) { return (Cow::Owned(fitted), false); }
    }
    if !fitted.data_refs.is_empty() {
        fitted.data_refs.clear();
        fitted.data_refs_truncated = true;
        if fits_record(&fitted) { return (Cow::Owned(fitted), false); }
    }
    if fitted.calls.iter().any(|edge| !edge.args.is_empty()) {
        for edge in &mut fitted.calls { edge.args.clear(); }
        fitted.call_args_truncated = true;
        if fits_record(&fitted) { return (Cow::Owned(fitted), false); }
    }
    let all = std::mem::take(&mut fitted.delegated_accesses);
    // Every path below drops a witness or a truncation note.
    fitted.delegation_truncated = true;
    if !all.is_empty() {
        let mut ranks = BTreeMap::<_, usize>::new();
        let rank: Vec<usize> = all.iter().map(|d| {
            let rank = ranks.entry((d.access.base, d.access.offset, d.access.width, d.access.write)).or_default();
            *rank += 1;
            *rank
        }).collect();
        let keep = |depth: usize| all.iter().zip(&rank).filter(|&(_, &r)| r <= depth).map(|(d, _)| d.clone()).collect();
        let note = |omitted: usize| format!("{VIA_CALL_TRUNCATED}: omitted {omitted} more delegated witnesses \
            so the record fits the index record limit");
        // Search with the longest possible note in place; the final count is no longer.
        fitted.diagnostics.push(note(all.len()));
        let (mut fits, mut over) = (0, rank.iter().copied().max().unwrap_or(0));
        while fits + 1 < over {
            let depth = (fits + over) / 2;
            fitted.delegated_accesses = keep(depth);
            if fits_record(&fitted) { fits = depth } else { over = depth }
        }
        fitted.delegated_accesses = keep(fits);
        let omitted = all.len() - fitted.delegated_accesses.len();
        *fitted.diagnostics.last_mut().expect("note pushed above") = note(omitted);
    }
    if !fits_record(&fitted) {
        fitted.diagnostics.retain(|d| !d.starts_with(VIA_CALL_TRUNCATED));
        fitted.diagnostics.push(VIA_CALL_TRUNCATED.into());
        if !fits_record(&fitted) {
            fitted.diagnostics.pop();
        }
    }
    let trailer = !fits_record(&fitted);
    fitted.delegation_truncated = !trailer;
    fitted.diagnostics.sort();
    (Cow::Owned(fitted), trailer)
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
    /// Each parsed line with the byte budget left after it.
    ready: std::collections::VecDeque<(Result<T, String>, usize)>,
    stop: Option<Stop>,
    /// Bytes of an unfinished line were read before the stop.
    partial: bool,
    end: bool,
}

impl<R: BufRead, T: serde::de::DeserializeOwned + Send> Records<R,T> {
    fn new(input: R) -> Self {
        // Header and data rows share MAX_INDEX_BYTES, as when writing; only the
        // trailer may use the extra allowance.
        Self { input, jobs: archive_jobs(), line: 1, remaining: MAX_INDEX_BYTES + TRAILER_ALLOWANCE, ready: Default::default(), stop: None,
            partial: false, end: false, parse: |bytes| serde_json::from_slice(bytes) }
    }

    fn next(&mut self) -> Result<Option<(T, usize)>, String> {
        loop {
            if let Some((record, remaining)) = self.ready.pop_front() {
                return record.map(|record| Some((record, remaining)));
            }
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
                    lines.push((start..bytes.len(), self.line, self.remaining));
                    self.line += 1;
                    if self.line == 2 || bytes[start..].starts_with(br#"{"kind":"end""#) { break; }
                    continue;
                }
            };
            self.stop = Some(stop);
            break;
        }
        let decode = self.parse;
        let parse = |(range, line, _): &(Range<usize>, usize, usize)| {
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
        self.ready.extend(parsed.into_iter().zip(lines.iter().map(|&(_, _, remaining)| remaining)));
    }
}

impl Index {
    fn required_slots(&self) -> RequiredSlots {
        let mut required = RequiredSlots::default();
        let producers: BTreeMap<_,_> = self.functions.iter().filter_map(|row|
            Some((row.entry,row.installed_return.as_deref()?))).collect();
        for row in &self.functions {
            for check in &row.callback_checks { check.required_layouts(row.entry,&mut required.layouts); }
            let mut crossings = row.local_crossings(&self.header).peekable();
            if crossings.peek().is_none() { continue; }
            // All crossings claim immutable words, but only a non-installed
            // pin outside the producer's prefixes needs a method membership.
            let installed: BTreeSet<_> = row.indirect_sites.iter().flatten()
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
        // The trailer and diagnostic both imply the typed flag on read.
        // Fit and certify that same canonical row, not the pre-publication one.
        let needs_marker = |f:&FunctionSummary| !f.delegation_truncated
            && f.diagnostics.iter().any(|d| d.starts_with(VIA_CALL_TRUNCATED));
        let fits = ordered_map(self.functions.len(), jobs, |i| {
            let f = &self.functions[i];
            !needs_marker(f) && fits_record(f)
        });
        if fits.into_iter().all(|ok| ok) {
            return Cow::Borrowed(self);
        }
        let required = self.required_slots();
        let mut functions: Vec<_> = self.functions.iter().map(|f| {
            let mut input = Cow::Borrowed(f);
            if needs_marker(f) { input.to_mut().delegation_truncated = true; }
            let (row, trailer) = fit_record(&input, &required);
            let mut row = match row { Cow::Borrowed(_) => input.into_owned(), Cow::Owned(row) => row };
            row.delegation_truncated |= trailer;
            row
        }).collect();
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
        let mut stats = Vec::new();
        self.query("--stats", None, &mut stats)?;
        Ok(query::dependencies::Graph::build_with_jobs(self,&ordinals,jobs).certificate(&selectors,self,
            std::str::from_utf8(&stats).expect("stats are UTF-8"), &self.slot_inventory()))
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
        let was_fitted = matches!(published, Cow::Owned(_));
        if was_fitted { published.validate(jobs)?; }
        let mut trailer = Vec::new();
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
            let mut row = Cow::Borrowed(data);
            if was_fitted && data.delegation_truncated && !fits_record(data) {
                trailer.push(data.entry);
                row.to_mut().delegation_truncated = false;
            }
            record(&mut out, &mut buffer, &mut remaining, Record::Function { data: &row })?;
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
                fingerprint: table.fingerprint.clone(), schedule: table.schedule.clone(), evicted: table.evicted,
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
        // Markers moved off oversize rows never compete with the rows for bytes.
        remaining += TRAILER_ALLOWANCE;
        record(&mut out, &mut buffer, &mut remaining, Record::End {
            objects: self.objects.len(), functions: self.functions.len(), delegation_truncated: trailer,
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

    /// Project source markers for the reverse dependency check without
    /// deserializing unrelated code, numeric evidence or replay records.
    fn read_metadata(mut input: impl BufRead) -> Result<(Self, String, SplitMarkers), String> {
        use serde::de::IgnoredAny;
        #[derive(Deserialize)]
        struct Marker {
            entry: Pc,
            name: String,
            failure: Option<IgnoredAny>,
            #[serde(default)]
            effects: EffectFlags,
            #[serde(default)]
            out_writes: Vec<IgnoredAny>,
            #[serde(default, with = "compact::diagnostics")]
            diagnostics: Vec<String>,
        }
        type Metadata = Record<Header, Annotations, ObjectName, Option<Marker>, Export, IgnoredAny, Vec<DispatchTable>, Vec<Pc>>;
        fn metadata(bytes: &[u8]) -> serde_json::Result<Metadata> {
            // Avoid buffering the large function and replay payloads. Never
            // skip an export record, including noncanonical JSON spellings.
            #[derive(Deserialize)]
            struct Envelope<'a> { #[serde(borrow)] kind: Cow<'a, str> }
            #[derive(Deserialize)]
            struct Function { data: Marker }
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
        fn first(input: impl BufRead) -> Result<(Index, String, SplitMarkers), String> {
            let mut rows = Records::<_,Metadata>::new(input);
            rows.parse = metadata;
            let Some((Record::Header { version, header, annotations, query_digest: proof }, _)) = rows.next()? else {
                return Err("missing index header".into());
            };
            check_schema_version(version)?;
            let mut marked = SplitMarkers::default();
            let mut index = Index { version, header, annotations, ..Default::default() };
            let mut count = 0;
            loop {
                let (r,_) = rows.next()?.ok_or("missing index trailer")?;
                match r {
                    Record::End { .. } => break,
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
                        marked.bodies.push((row.entry, row.name));
                        validate_markers(&row.diagnostics, &index.header.semantic_contract)?;
                        if row.diagnostics.iter().any(|d| static_marker(d)) {
                            if !row.out_writes.is_empty() { return Err("out-write from static-only executable reads".into()); }
                            marked.static_only.insert(row.entry);
                        }
                        if row.diagnostics.iter().any(|d| d == OPAQUE_STATIC_CALLS) {
                            validate_boundary(row.entry, row.failure.is_some(), &row.effects)?;
                            marked.barriers.insert(row.entry);
                        }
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
        let within_rows = |remaining: usize| {
            if remaining < TRAILER_ALLOWANCE { Err("index exceeds total byte limit".to_owned()) } else { Ok(()) }
        };
        let Some((Record::Header { version, header, annotations, query_digest }, remaining)) = records.next()? else {
            return Err("missing index header".into());
        };
        within_rows(remaining)?;
        check_schema_version(version)?;
        let mut index = Self { header, annotations, version, ..Self::default() };
        // How many export and component records the heads announce.
        let (mut exports, mut components) = (0, 0);
        let mut fragments = String::new();
        // A shared pre-join row must see the published marker even when
        // fitting moved it into the trailer. Keep both partitions encoded
        // until all function rows have their canonical flags.
        let mut pending = [Vec::new(), Vec::new()];
        let mut partition = 0;
        for line in 2.. {
            let Some((record, remaining)) = records.next()? else {
                return Err("missing index trailer".into());
            };
            let record = if let Record::ComponentPart { json,last } = record {
                within_rows(remaining)?;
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
                    within_rows(remaining)?;
                    index.objects.push(data);
                }
                Record::Function { data } => {
                    within_rows(remaining)?;
                    index.functions.push(data);
                }
                Record::FunctionAlias { name, entry } => {
                    within_rows(remaining)?;
                    index.function_aliases.push((name, entry));
                }
                Record::Exports { image, summaries_included, symbols, tables } => {
                    within_rows(remaining)?;
                    if index.exports.is_some() {
                        return Err("index carries two export tables".into());
                    }
                    exports = symbols;
                    index.exports = Some(ExportTable { image, summaries_included, symbols: Vec::new(), tables });
                }
                Record::LinkedDispatch { tables, entries } => {
                    within_rows(remaining)?;
                    if tables.is_empty() || !index.linked_dispatch.is_empty() {
                        return Err("empty or duplicate linked dispatch record".into());
                    }
                    index.linked_dispatch = tables;
                    index.linked_dispatch_entries = entries;
                }
                Record::Export { data } => {
                    within_rows(remaining)?;
                    let table = index.exports.as_mut().ok_or("an export record precedes its table's head")?;
                    if table.symbols.len() == exports {
                        return Err("more export records than the table's head announces".into());
                    }
                    table.symbols.push(data);
                }
                Record::Reuse { leaf, fingerprint, schedule, evicted, evaluations_refused, components: announced } => {
                    within_rows(remaining)?;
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
                    within_rows(remaining)?;
                    if index.reuse.is_none() { return Err("a component record precedes its table's head".into()); }
                    if pending[partition].len() == components {
                        return Err("more component records than the table's head announces".into());
                    }
                    pending[partition].push(data);
                }
                Record::End { objects, functions, delegation_truncated } => {
                    if objects != index.objects.len() || functions != index.functions.len()
                        || index.exports.as_ref().is_some_and(|table| table.symbols.len() != exports)
                        || pending[partition].len() != components
                    {
                        return Err("index trailer counts do not match records".into());
                    }
                    if !delegation_truncated.is_empty() {
                        let rows: BTreeMap<Pc, usize> =
                            index.functions.iter().enumerate().map(|(n, f)| (f.entry, n)).collect();
                        for entry in delegation_truncated {
                            let row = rows.get(&entry)
                                .ok_or_else(|| format!("index trailer marks unindexed function {entry}"))?;
                            if std::mem::replace(&mut index.functions[*row].delegation_truncated, true) {
                                return Err(format!("index marks function {entry} truncated twice"));
                            }
                        }
                    }
                    if records.trailing()? {
                        return Err("unexpected bytes after index trailer".into());
                    }
                    for row in &mut index.functions {
                        row.delegation_truncated |= row.diagnostics.iter().any(|d| d.starts_with(VIA_CALL_TRUNCATED));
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

impl FunctionSummary {
    fn eligible_receiver(&self, receiver: u16) -> bool {
        self.failure.is_none() && !self.unmodeled_here && self.blocks != 0 && self.ops != 0
            && self.inputs.contains(&receiver)
            && self.input_types.get(&receiver).is_some_and(|ty| ty.contains(" -> S"))
    }

    /// Combine independently admitted catalog and leaf-pass memberships.
    pub fn merge_method_slots(&mut self, slots: &mut Vec<(u64, u16)>, truncated: bool) {
        self.method_slots.append(slots);
        self.method_slots.sort_unstable();
        self.method_slots.dedup();
        self.method_slots_truncated |= truncated || self.method_slots.len() > MAX_METHOD_SLOTS;
        self.method_slots.truncate(MAX_METHOD_SLOTS);
    }

    // A conditional writer is not evidence that the underlying word was
    // immutable, relocated or part of an admitted dispatch prefix.
    fn slot_claims<'a>(&'a self, header: &'a Header) -> impl Iterator<Item = (u64, u16, Pc)> + 'a {
        let words = self.receiver_scopes.iter().flat_map(move |scope| {
            let index = query::register_model(header).and_then(|(_,abi)|
                dispatch::slot_index(scope.slot.offset,dispatch::word_format(abi).0));
            scope.words.iter().filter_map(move |&(address,pc)|
                Some((address.checked_sub(u64::try_from(scope.slot.offset).ok()?)?,index? as u16,pc)))
        });
        let layouts = self.installed_tables.iter().flat_map(|table| table.targets.iter().enumerate()
            .map(|(i,&pc)| (table.base,i as u16,pc)));
        self.method_slots.iter().map(|&(table, slot)| (table, slot, self.entry)).chain(words).chain(layouts)
            .chain(self.local_crossings(header).map(|(_,_,table,slot,target)| (table,slot,target)))
    }

    fn local_crossings<'a>(&'a self, header: &'a Header) -> impl Iterator<Item = (Pc, u32, u64, u16, Pc)> + 'a {
        self.indirect_sites.iter().flatten().filter_map(|s| s.evidence.installed.as_deref())
            .flat_map(move |load| load.crossings.iter().filter_map(move |call| {
                let LiveCall::Virtual { block,table,slot,target } = *call else { return None };
                if header.semantic_contract.library_for(table).is_some() { return None; }
                let (_,abi) = query::register_model(header)?;
                Some((load.binding,block,table,dispatch::slot_index(slot,abi.pointer_width.bits())? as u16,target))
            }))
    }

    fn validate_linked_row(&self, tables: &[DispatchTable], windows: &LinkedWindows) -> Result<(), String> {
        // `linked_library` is a transitive premise, not the row's image.
        windows.validate_entry(self.entry)?;
        let valid = |initializer: &ir_analysis::effects::LinkedInitializer| {
            initializer.block < self.blocks && windows.at(initializer.table).is_some()
        };
        let field = |initializer: &ir_analysis::effects::LinkedInitializer| (initializer.block, initializer.register, initializer.offset);
        let too_many = self.linked_initializers.chunk_by(|a, b| a.block == b.block)
            .any(|block| block.len() > ir_analysis::effects::MAX_OUT_WRITES);
        if !self.linked_initializers.is_empty() && (!self.linked_library || self.failure.is_some()
            || too_many || !self.linked_initializers.is_sorted_by(|a, b| field(a) < field(b))
            || !self.linked_initializers.iter().all(valid))
            || self.out_writes.iter().any(|field| field.dispatch_table.is_some_and(|table| windows.at(table).is_none()))
        {
            return Err(format!("invalid linked object initializer in {}", self.entry));
        }
        self.validate_linked_slots(tables, windows)
    }

    fn validate_linked_slots(&self, tables: &[DispatchTable], windows: &LinkedWindows) -> Result<(), String> {
        for site in self.indirect_sites.iter().flatten() {
            if site.evidence.linked_exports.iter().any(|e| {
                dispatch::layout(tables, e.stamp.table)
                    .filter(|t| t.flow_prefix(site.evidence.fresh.as_ref().map_or(t.bits, |o| o.bits), None))
                    .and_then(|t| t.slot(site.evidence.slot?.offset))
                    .is_none_or(|target| !site.targets.contains(&target))
            }) {
                return Err(format!("invalid linked export witness in {}", self.entry));
            }
            if let Some(load) = &site.evidence.installed
                && load.crossings.iter().any(|call| matches!(*call,LiveCall::Virtual {table,slot,target,..}
                    if windows.at(table).is_some()
                        && dispatch::layout(tables,table).and_then(|t| t.slot(slot)) != Some(target))) {
                return Err(format!("unvalidated linked live slot in {}",self.entry));
            }
            if let Some(table) = site.evidence.linked_table
                && !dispatch::layout(tables, table).and_then(|t| t.slot(site.evidence.slot?.offset))
                    .is_some_and(|target| site.targets.as_slice() == [target]) {
                return Err(format!("invalid linked dispatch evidence in {}", self.entry));
            }
        }
        Ok(())
    }

    fn has_call(&self, block: u32, target: Pc, source: Option<Pc>) -> bool {
        let sites = &self.call_facts.direct;
        sites.binary_search_by_key(&block, |s| s.0).is_ok_and(|i|
            sites[i].1 == target && (source.is_none() || sites[i].2 == source))
    }

    fn leaf_certificate(&self, d: &DelegatedAccess) -> Option<usize> {
        let (reg, offset) = d.leaf_field?;
        let n = self.param_fields.binary_search_by_key(&(d.leaf_site,reg,offset), |p| (p.site,p.register,p.offset)).ok()?;
        let p = &self.param_fields[n];
        (p.width == d.access.width && p.write == d.access.write
            && d.leaf_source.is_none_or(|pc| p.source == Some(pc))).then_some(n)
    }

    fn validate_delegations<'a>(&'a self, lookup: impl Fn(Pc) -> Option<&'a Self>) -> Result<(), String> {
        let invalid = |e| format!("delegated access in {}: {e}", self.entry);
        let mut seen = BTreeSet::new();
        for d in &self.delegated_accesses {
            if !seen.insert(d) { return Err(invalid("duplicate delegation")); }
            let mut owner = self;
            let mut visited = [self.entry; 9];
            let first = (d.callee, d.block, d.access.source);
            for (i, (target, block, source)) in std::iter::once(first).chain(d.tail.iter().copied()).enumerate() {
                if owner.failure.is_some() || block >= owner.blocks { return Err(invalid("invalid caller block")); }
                if visited[..=i].contains(&target) { return Err(invalid("cyclic forwarding path")); }
                visited[i + 1] = target;
                if !owner.has_call(block,target,source) {
                    return Err(invalid("disconnected direct call"));
                }
                owner = lookup(target).filter(|row| row.failure.is_none()).ok_or_else(|| invalid("missing or failed callee"))?;
            }
            let (block, op) = d.leaf_site;
            if owner.entry != d.leaf || block >= owner.blocks || op >= owner.ops { return Err(invalid("invalid leaf site")); }
            if d.leaf_field.is_some() && owner.leaf_certificate(d).is_none() {
                // Keys may be missing from a truncated inventory, but every
                // retained key at this instruction describes the same access.
                let conflict = owner.param_fields.binary_search_by_key(&d.leaf_site, |p| p.site).is_ok_and(|i| {
                    let p = &owner.param_fields[i];
                    p.width != d.access.width || p.write != d.access.write
                        || d.leaf_source.is_some_and(|pc| p.source != Some(pc))
                });
                if conflict || !owner.param_fields_truncated { return Err(invalid("missing or conflicting leaf field certificate")); }
            }
        }
        Ok(())
    }

    fn validate_fields(&self, model: Option<(&dyn arch_common::Lifter, &arch_common::Abi<'_>)>) -> Result<(), String> {
        if self.delegated_accesses.iter().any(|d| d.tail.len() >= 8
            || d.tail.last().map_or(d.callee, |hop| hop.0) != d.leaf
            || d.leaf_field.is_some_and(|(r, _)| !model.is_some_and(|(_, abi)| abi.is_arg_register(ir_core::ast::RegId(r))))) {
            return Err(format!("invalid delegated field path in {}", self.entry));
        }
        if self.param_fields.is_empty() && self.method_slots.is_empty() && !self.param_fields_truncated
            && !self.method_slots_truncated { return Ok(()); }
        let Some((lifter, abi)) = model else { return Err(format!("field inventory without a recognized ABI in {}", self.entry)); };
        let valid_reg = |r, width| {
            let reg = ir_core::ast::RegId(r);
            self.inputs.binary_search(&r).is_ok() && abi.is_arg_register(reg)
                && lifter.register(reg).is_some_and(|d| d.width.bits() >= width)
        };
        let key = |p: &ParamField| (p.site, p.register, p.offset);
        let step = u128::from(abi.pointer_displacement.word_width(abi.pointer_width).bits() / 8);
        if self.failure.is_some() || !self.inputs.is_sorted() || self.param_fields.len() > MAX_PARAM_FIELDS
            || !self.param_fields.is_sorted_by(|a, b| key(a) < key(b))
            || self.param_fields.windows(2).any(|pair| {
                let (a, b) = (&pair[0], &pair[1]);
                a.site == b.site && (a.width, a.write, a.source) != (b.width, b.write, b.source)
            })
            || self.param_fields.iter().any(|p| p.site.0 >= self.blocks || p.site.1 >= self.ops
                || !valid_reg(p.register, 1) || p.width == 0 || p.guarded && !self.effects.guarded
                || match p.arithmetic {
                    AddressArithmetic::Native => false,
                    AddressArithmetic::SignExtended { outer_offset, .. } => !p.offset.checked_sub(outer_offset)
                        .is_some_and(|raw| valid_arithmetic(abi, p.arithmetic, raw) && p.arithmetic.object_offset(raw) == Some(p.offset)),
                }
                || p.guards.len() > MAX_FIELD_GUARDS || p.guards.iter().enumerate().any(|(i, g)|
                    g.block >= self.blocks || g.block == p.site.0 || g.register == p.register
                    || !(1..=64).contains(&g.width) || u128::from(g.value) >> g.width != 0
                    || !valid_reg(g.register, g.width) || p.guards[..i].iter().any(|h| h.block == g.block)))
            || self.method_slots.len() > MAX_METHOD_SLOTS || !self.method_slots.is_sorted_by(|a, b| a < b)
            || self.method_slots.iter().any(|&(base, slot)| base == 0 || !u128::from(base).is_multiple_of(step)
                || usize::from(slot) >= dispatch::MAX_WORDS
                || u128::from(base) + (u128::from(slot) + 1) * step > 1u128 << abi.pointer_width.bits())
        {
            return Err(format!("invalid parameter field or method slot in {}", self.entry));
        }
        Ok(())
    }

    fn eligible_fresh_writer(&self) -> bool {
        self.failure.is_none() && !self.unmodeled && !self.unmodeled_here && !self.declared_here
            && !self.proved_receipt && !self.proved_receipt_here && self.effects_mode.is_none() && self.returns_mode.is_none()
    }

    fn validate_witnesses<'a>(&self, header:&Header, imports:&BTreeSet<Pc>,
        lookup:impl Fn(Pc)->Option<&'a FunctionSummary>) -> Result<(),String> {
        self.validate_proofs(header, &lookup)?;
        self.validate_installations(header, imports, &lookup)?;
        if self.flow_losses.iter().any(|loss| loss.owner != self.entry && lookup(loss.owner).is_none_or(|row| !loss.within(row))) {
            return Err(format!("invalid foreign flow frontier in {}", self.entry));
        }
        for site in self.indirect_sites.iter().flatten() {
            if let Some(origin) = &site.evidence.fresh
                && !validate_escape(origin, site.evidence.linked_exports.first(), header, &lookup) {
                return Err(format!("invalid confined escape in {}", self.entry));
            }
            site.validate_ownership_refs(self, &lookup)?;
        }
        for (entry, store) in self.indirect_sites.iter().flatten().filter_map(IndirectRecord::fresh_writer) {
            if lookup(entry).is_none_or(|writer| !writer.fresh_stores.binary_search_by_key(&store.key(), FreshStore::key)
                .is_ok_and(|i| writer.fresh_stores[i] == store)) {
                return Err(format!("invalid fresh writer reference in {} to {entry}", self.entry));
            }
        }
        Ok(())
    }

    fn validate_refs(&self) -> Result<(), String> {
        if self.data_refs.len() > MAX_DATA_REFS || !self.data_refs.is_sorted_by(|a, b| a < b)
            || self.failure.is_some() && (!self.data_refs.is_empty() || self.data_refs_truncated)
        {
            return Err(format!("invalid exact data references in {}", self.entry));
        }
        if self.failure.is_some() && self.partial_types {
            return Err(format!("failed function {} cannot have partial types", self.entry));
        }
        if self.failure.is_some() && self.call_args_truncated {
            return Err(format!("invalid call-site argument truncation in {}", self.entry));
        }
        Ok(())
    }

    fn validate_input_observations(&self, conservative: bool) -> Result<(), String> {
        if self.failure.is_some() && (self.direct_inputs_incomplete || !self.direct_inputs.is_empty())
            || !self.direct_inputs.is_empty() && (!self.direct_inputs.is_sorted_by(|a, b| a < b)
                || !self.inputs.is_sorted() || self.direct_inputs.iter().any(|reg| self.inputs.binary_search(reg).is_err()))
        {
            return Err(format!("invalid direct inputs in {}", self.entry));
        }
        if self.effects_mode.is_some() && !self.effects.host_observer {
            return Err(format!("link-mode effects of {} omit opaque observations in other modes", self.entry));
        }
        let effects = &self.effects;
        let concrete = effects.device_read || effects.device_write || effects.barrier || effects.trap_resumes
            || conservative && self.unmodeled;
        if concrete && !effects.arch_host_observer {
            return Err(format!("effects of {} omit architectural host observations", self.entry));
        }
        let observable = self.unmodeled || effects.unknown_call || effects.arch_host_observer;
        if (observable || effects.unresolved_indirect) && !effects.host_observer {
            return Err(format!("effects of {} omit host observations", self.entry));
        }
        if self.effects_mode.is_some_and(|mode| (observable || mode.unresolved_indirect) && !mode.host_observer) {
            return Err(format!("link-mode effects of {} omit host observations", self.entry));
        }
        if self.effects_mode.is_some_and(|mode| mode.arch_host_observer != effects.arch_host_observer) {
            return Err(format!("link-mode effects of {} disagree on architectural host observations", self.entry));
        }
        Ok(())
    }

    /// Lower bound on directional uncertainty, shared by construction and
    /// validation. No positive witness can substitute for an opaque call.
    fn required_global_top(&self) -> [bool; 2] {
        let e = &self.effects;
        let both = self.failure.is_some() || self.unmodeled || self.unmodeled_here || self.local_unresolved
            || e.unknown_call || e.unresolved_indirect || e.trap_resumes || self.linked_library
            || self.calls.iter().any(|c| c.kind == EdgeKind::DirectExternal)
            || self.indirect_sites.iter().flatten().any(|s| s.completeness == Completeness::Open || s.kind != SiteKind::IndirectJump);
        [both || e.unknown_read || e.device_read, both || e.unknown_write || e.device_write]
    }

    /// Validate facts that need only this row and the archive header.
    /// Local and delegated accesses obey the same inventory rules before
    /// replay, after the join and in a targeted row.
    fn validate_accesses(&self, model: Option<(&dyn arch_common::Lifter, &arch_common::Abi<'_>)>) -> Result<(),String> {
        for access in &self.accesses {
            globals::Form::validate(access).map_err(|e| format!("access in {}: {e}", self.entry))?;
            if access.places > MAX_ACCESS_PLACES {
                return Err(format!("access in {}: invalid placed access", self.entry));
            }
            if access.guarded && !self.effects.guarded {
                return Err(format!("access in {}: a guarded access in an unguarded row", self.entry));
            }
            if access.site.is_some() && access.source.is_some_and(|s| s.0 != self.entry.0) {
                return Err(format!("access in {}: inconsistent source context",self.entry));
            }
            if let Some(reg) = access.index_register && (access.write || access.cell || access.stride <= 0
                || access.index_kind.as_deref() != Some("value") || access.site.is_none() || !matches!(access.width,32 | 64)
                || model.is_none_or(|(l,_)| l.register(ir_core::ast::RegId(reg)).is_none())) {
                return Err(format!("invalid table entry-register provenance in {}",self.entry));
            }
        }
        // A delegated witness is a callee's site, never a place of this row.
        for delegated in &self.delegated_accesses {
            let access = &delegated.access;
            globals::Form::validate(access).map_err(|e| format!("delegated access in {}: {e}", self.entry))?;
            if access.local_guard_upper.is_some() {
                return Err(format!("delegated access of {} carries a local branch guard", self.entry));
            }
            if access.places != 0 {
                return Err(format!("delegated access of {} carries a placed-access count", self.entry));
            }
            if access.index_register.is_some() || access.site.is_some() {
                return Err(format!("delegated access of {} carries local source provenance", self.entry));
            }
        }
        Ok(())
    }

    fn validate_row(&self, header: &Header) -> Result<(), String> {
        let function = self;
        function.validate_refs()?;
        if !flow_loss::valid_inventory(self) {
            return Err(format!("invalid value-flow frontier in {}", self.entry));
        }
        function.validate_proof_inventory(header)?;
        for footprint in [&self.direct_globals, &self.transitive_globals] {
            if !footprint.valid(&header.semantic_contract.memory_regions) {
                return Err(format!("invalid global footprint in {}", self.entry));
            }
        }
        self.validate_global_closure(&header.semantic_contract.memory_regions, std::iter::empty())?;
        if !self.returning_tails.is_sorted_by(|a,b| a.0 < b.0) || self.returning_tails.iter().any(|&(block,source,_)|
            self.failure.is_some() || block >= self.blocks || source.0 != self.entry.0) { return Err("invalid returning tail".into()); }
        if !self.receiver_stores.is_empty() {
            let (_,abi) = query::register_model(header).ok_or("missing receiver ABI")?;
            let step = u64::from(dispatch::word_format(abi).0 / 8);
            if self.failure.is_some() || !self.receiver_stores.is_sorted_by(|a,b| (a.block,a.instruction) < (b.block,b.instruction))
                || self.receiver_stores.iter().any(|s| s.block >= self.blocks || s.instruction >= self.ops as usize
                    || s.source.0 != self.entry.0 || s.table == 0 || !s.table.is_multiple_of(step)
                    || s.receiver_offset % step as i64 != 0) {
                return Err(format!("invalid receiver store in {}",self.entry));
            }
        }
        let mut scopes = self.receiver_scopes.iter();
        for site in self.indirect_sites.iter().flatten() {
            let e = &site.evidence;
            let target_cap = site.reason.as_deref() == Some("target_budget_capped");
            let writer_cap = site.reason.as_deref() == Some("site_writers_cap");
            if e.writers.len() > whole::MAX_WRITERS_PER_SITE
                || e.writers.iter().enumerate().any(|(i,w)| e.writers[..i].iter().any(|other| {
                    w.base == other.base && w.target == other.target && (e.slot.is_some()
                        || (w.function, w.block, w.instruction, w.stride, w.count, w.parameter)
                            == (other.function, other.block, other.instruction, other.stride, other.count, other.parameter))
                }))
                || writer_cap && (e.placement_witnesses_omitted == 0 || e.receiver_scan.is_some())
                || e.placement_witnesses_omitted != 0 && (e.writers.len() != whole::MAX_WRITERS_PER_SITE
                    && !e.scan_incomplete && !target_cap && !writer_cap || e.placement_witnesses_omitted as usize > whole::MAX_FIELD_COMPARISONS)
                || e.installation_witnesses_coalesced && e.writers.is_empty() && e.linked_exports.is_empty()
                    && !e.scan_incomplete && !target_cap
                || target_cap && (site.completeness != Completeness::Open || !e.target_set_incomplete
                    || !site.targets.is_empty() || !e.writers.is_empty())
                || !e.full_writer_inventory() && (site.completeness == Completeness::Exhaustive
                    || (site.completeness == Completeness::Open) != site.targets.is_empty())
                || site.reason.as_deref() == Some("join_budget_capped") && !e.scan_incomplete
                || site.reason.as_deref() == Some("receiver_scoped_readonly_dispatch_slot_complete_scan")
                    && (e.scan_incomplete || e.receiver_scan != Some(ReceiverScan::Scoped))
                || !e.full_writer_inventory() && (e.fresh.is_some() || e.installed.is_some()
                    || e.writer_accounting.is_some() || site.origin == SiteOrigin::Constant && !target_cap)
            {
                return Err(format!("invalid indirect evidence completeness in {}", self.entry));
            }
            if site.evidence.receiver_scan.is_some() {
                let (_,abi) = query::register_model(header).ok_or("missing receiver ABI")?;
                if !scopes.next().is_some_and(|scope| scope.matches(self,site,dispatch::word_format(abi).0)) {
                    return Err(format!("invalid receiver scan in {}", self.entry));
                }
            }
            if site.completeness == Completeness::Exhaustive
                && (site.evidence.conditions.open_call_preservation || site.evidence.conditions.initial_data_section
                    || matches!(site.reason.as_deref(),Some("guard_dispatch_register_forwarding" | "initial_data_import_thunk_mutable_callback"))) {
                return Err(format!("conditional transfer marked exhaustive in {}",self.entry));
            }
            if let Some(proof) = &site.evidence.derivation
                && (site.completeness == Completeness::Open || site.targets.is_empty()
                    || !site.targets.is_sorted_by(|a,b| a < b) || match proof {
                        TargetDerivation::All => false,
                        TargetDerivation::FoldedCall => site.kind != SiteKind::ComputedCall || site.origin != SiteOrigin::Constant
                            || site.targets.len() != 1 || site.block.is_none_or(|block| !self.has_call(block, site.targets[0], site.source))
                            || site.completeness != Completeness::Exhaustive && site.evidence.boot_memory.is_none()
                                && !(self.static_only_reads() && site.reason.as_deref() == Some("static_only_elf_reads")),
                        TargetDerivation::Subset(targets) => !targets.is_sorted_by(|a,b| a < b)
                            || targets.iter().any(|p| site.targets.binary_search(p).is_err()),
                    }) {
                return Err(format!("invalid static transfer derivation in {}", self.entry));
            }
            if let Some(policy) = site.evidence.boot_memory
                && (policy == BootMemory::Mutable || site.completeness != Completeness::Corroborated || site.targets.is_empty()
                    || !matches!(header.semantic_contract.placement, ImagePlacement::MappedBoot { memory, .. } if memory == policy)) {
                return Err(format!("invalid immutable boot premise in {}", self.entry));
            }
        }
        if scopes.next().is_some() { return Err(format!("unbound receiver scope in {}",self.entry)); }
        function.call_facts.validate(function, query::register_model(header), &function.calls, true)?;
        function.validate_fields(query::register_model(header))?;
        function.validate_accesses(query::register_model(header))?;
        validate_markers(&self.diagnostics, &header.semantic_contract)?;
        if header.semantic_contract.admission.split_views_sha256.is_some() {
            if self.entry_coverage.is_some() || self.entry_witness.is_some()
                || self.caller_ranges.as_ref().is_some_and(|c| c.callers_closed) {
                return Err(format!("split executable cannot certify caller coverage at {}", self.entry));
            }
            self.validate_static_only(self.calls.iter())?;
        }
        function.validate_numeric(query::register_model(header))?;
        function.validate_dependencies()?;
        function.validate_input_observations(header.semantic_contract.assumptions.conservative_host_observations())?;
        function.validate_confined_witnesses(header)?;
        function.validate_registries()?;
        if !self.fresh_stores.is_empty() && (!self.eligible_fresh_writer()
            || !self.fresh_stores.is_sorted_by(|a, b| a.key() < b.key())
            || self.fresh_stores.iter().any(|s| s.block >= self.blocks || s.instruction >= self.ops as usize
                || s.source.0 != self.entry.0 || s.table == 0 || !(0..=65535).contains(&s.receiver_offset)
                || query::register_model(header).is_none_or(|(_, abi)| s.receiver_offset % i64::from(abi.pointer_width.bits()/8) != 0))) {
            return Err(format!("invalid local fresh store in {}", self.entry));
        }
        if function.receiver_stamps.len() > 16 || !function.receiver_stamps.is_sorted_by(|a, b| a < b)
            || function.receiver_stamps.iter().any(|s| s.returned || s.writer != function.entry
                || s.table == 0 || !query::register_model(header).is_some_and(|(_, abi)| {
                    let step = u64::from(abi.pointer_displacement.word_width(abi.pointer_width).bits() / 8);
                    abi.args.first().is_some_and(|reg| reg.0 == s.register) && s.table.is_multiple_of(step)
                        && function.eligible_receiver(s.register)
                })
                || s.store.0 != function.entry.0 || !(0..=65535).contains(&s.offset)) {
            return Err(format!("invalid receiver layout in {}", function.entry));
        }
        // Targeted QIDX reads have the header but not the dispatch tables.
        // Enforce all row-local witness constraints on that path too.
        for site in function.indirect_sites.iter().flatten() {
            let evidence = &site.evidence;
            site.validate_ownership(header)?;
            if let Some(origin) = &evidence.fresh {
                let scoped = match evidence.linked_exports.as_slice() {
                    [] => header.semantic_contract.exclusive_allocator(origin.allocator)
                        && site.fresh_writer().is_some() && evidence.full_writer_inventory()
                        && matches!(evidence.writers.as_slice(), [writer] if writer.conditions == evidence.conditions
                            && writer.stride == 0 && writer.count == Some(1) && writer.parameter.is_none()
                            && site.targets.as_slice() == [writer.target]),
                    [link] => origin.depth > 0 && link.stamp.returned && evidence.slot.and_then(|s| s.vptr) == Some(link.stamp.offset)
                        && link.stamp.register == origin.register && evidence.writers.is_empty()
                        && (!link.stamp.stack_frame || evidence.conditions.stack_frame)
                        && (!link.stamp.open_call_preservation || evidence.conditions.open_call_preservation)
                        && header.semantic_contract.matches_factory(link, origin),
                    _ => false,
                };
                if !scoped || function.failure.is_some() || !function.declared || !evidence.conditions.declared_body
                    || site.completeness != Completeness::Corroborated || site.targets.len() != 1
                    || site.reason.as_deref() != Some("fresh_object_declared_contract")
                    || !evidence.conditions.fresh_unaliased || evidence.linked_table.is_some()
                    || evidence.slot.is_none_or(|s| dispatch::slot_index(s.offset, origin.bits).is_none()
                        || !s.vptr.is_some_and(|off| origin.contains_slot(off)))
                    || query::register_model(header).is_none_or(|(_, abi)| !origin.valid_for(abi)) {
                    return Err(format!("invalid fresh object witness in {}", function.entry));
                }
            } else if site.reason.as_deref() == Some("fresh_object_declared_contract") || evidence.conditions.fresh_unaliased
                || evidence.writers.iter().any(|w| w.conditions.fresh_unaliased) {
                return Err(format!("missing fresh object witness in {}", function.entry));
            }
            let placed = |table: u64, addresses: &[u64]| {
                let Some(slot) = evidence.slot else { return false };
                let Some((_,abi)) = query::register_model(header) else { return false };
                let (bits,_) = dispatch::word_format(abi);
                if dispatch::slot_index(slot.offset, bits).is_none() { return false; }
                let step = u64::from(bits / 8);
                let Some(last) = table.checked_add_signed(slot.offset).and_then(|at| at.checked_add(step - 1)) else {
                    return false;
                };
                table.is_multiple_of(step) && header.semantic_contract.linked_exports.iter().any(|lib| {
                    let p = lib.placement;
                    let inside = |pc: u64| pc.checked_sub(p.window).is_some_and(|off| off < p.end - p.start);
                    inside(table) && inside(last) && addresses.iter().copied().all(inside)
                        && site.targets.iter().any(|target| inside(target.1) && !(table..=last).contains(&target.1))
                })
            };
            if !evidence.linked_exports.is_empty() && (site.completeness != Completeness::Corroborated
                || !evidence.conditions.linked_library || evidence.linked_exports.len() > 16
                || evidence.linked_exports.iter().enumerate().any(|(i, link)|
                    evidence.linked_exports[..i].iter().any(|prior| prior.stamp.table == link.stamp.table))
                || evidence.linked_exports.iter().any(|e| {
                    let stamp = e.stamp;
                    // Exclusivity belongs to the binding, not just the slot
                    // retained by this witness. Never accept a stripped lane.
                    evidence.fresh.is_none() && header.semantic_contract.linked_factories.iter()
                        .any(|(link, _)| link.binding == e.binding || link.entry == e.entry)
                        || !placed(stamp.table, &[e.entry.1, stamp.writer.1, stamp.store.1])
                        || !(0..=65535).contains(&stamp.offset)
                        || stamp.stack_frame && !evidence.conditions.stack_frame
                        || stamp.open_call_preservation && !evidence.conditions.open_call_preservation
                })) {
                return Err(format!("invalid linked export witness in {}", function.entry));
            }
            if let Some(table) = evidence.linked_table
                && (!placed(table, &[]) || !evidence.conditions.linked_library || site.origin != SiteOrigin::TableRun
                    || site.completeness != Completeness::Corroborated || !evidence.writers.is_empty()
                    || site.targets.len() != 1) {
                return Err(format!("invalid linked dispatch evidence in {}", function.entry));
            }
        }
        if function.call_args_truncated && !function.calls.iter().any(|edge| edge.kind.is_direct()) {
            return Err(format!("invalid call-site argument truncation in {}", function.entry));
        }
        if function.calls.iter().any(|edge| !edge.validate_args(function.failure.is_some(), query::register_model(header))) {
            return Err(format!("invalid direct call-site arguments in {}", function.entry));
        }
        if function.failure.is_some() && function.calls.iter().any(|e| e.reads.is_some()) {
            return Err(format!("failed caller {} cannot certify continuation reads", function.entry));
        }
        // Publishing a return fixed to one link mode makes every caller's view unknown.
        let unconditional = function.effects.unresolved_indirect && function.effects.unknown_read && function.effects.unknown_write;
        if function.effects_mode.is_some() && (function.failure.is_some() || !unconditional) {
            return Err(format!("link-mode effects of {} in a failed row or a row with known effects", function.entry));
        }
        if !function.unlisted.is_empty() && function.failure.is_some() {
            return Err(format!("unlisted places of {} in a failed row", function.entry));
        }
        function.validate_values()?;
        if !function.unknown_causes.is_empty() {
            for (causes, unknown) in [(function.unknown_causes.read, function.effects.unknown_read),
                (function.unknown_causes.write, function.effects.unknown_write)]
            {
                if function.failure.is_some() || !unknown && causes.iter().any(|cause| cause != UnknownCause::ExportTruncation) {
                    return Err(format!("unknown memory causes of {} without a corresponding effect", function.entry));
                }
            }
        }
        let semantic = &header.semantic_contract;
        if function.effects.guarded && !semantic.assumptions.private_stack_values {
            return Err(format!("guarded effects of {} without the private-stack value contract", function.entry));
        }
        if !function.unknown_sites.is_empty() {
            function.unknown_sites.validate(function)?;
        }
        let declared_evidence = function.indirect_sites.iter().flatten().any(|site| site.evidence.conditions.declared_body
            || site.evidence.writers.iter().any(|writer| writer.conditions.declared_body));
        if (function.declared || function.declared_callers || declared_evidence)
            && !semantic.has_declarations()
        {
            return Err(format!("declared-body mark on {} without the declared-body contract", function.entry));
        }
        if function.declared_here && semantic.declared.binary_search_by_key(&function.entry, |id| id.entry).is_err() {
            return Err(format!("declared body {} without its declaration in the header", function.entry));
        }
        let receipt_evidence = function.indirect_sites.iter().flatten().any(|site| site.evidence.conditions.proved_receipt
            || site.evidence.writers.iter().any(|writer| writer.conditions.proved_receipt));
        let linked_evidence = function.indirect_sites.iter().flatten().any(|site| site.evidence.conditions.linked_library
            || site.evidence.writers.iter().any(|writer| writer.conditions.linked_library));
        if (function.linked_library || linked_evidence)
            && semantic.linked_exports.is_empty()
        {
            return Err(format!("linked-library mark on {} without the linked-library contract", function.entry));
        }
        if function.proved_receipt_here && !function.proved_receipt {
            return Err(format!("proved-receipt mark on {} is inconsistent", function.entry));
        }
        // A receipt mark is the header's claim: its contract, and for a
        // row analyzed as a receipt body, that entry's receipt evidence.
        if (function.proved_receipt || function.proved_receipt_callers || receipt_evidence)
            && semantic.proved.is_empty()
        {
            return Err(format!("proved-receipt mark on {} without the proved-receipt contract", function.entry));
        }
        if function.proved_receipt_here && semantic.proved.binary_search_by_key(&function.entry, |id| id.entry).is_err() {
            return Err(format!("proved-receipt body {} without its receipt in the header", function.entry));
        }
        if !self.covers_local_accesses(&semantic.memory_regions) {
            return Err(format!("incomplete direct global footprint in {}", self.entry));
        }
        let (word, native) = audit::pointer_widths(&semantic.isa);
        if self.indirect_sites.iter().flatten().any(|site| site.evidence.load_source.is_some()
            && audit::load_witness(self, site, word, native).is_none()) {
            return Err(format!("unbound or ambiguous indirect load witness in {}", self.entry));
        }
        Ok(())
    }
}

impl Index {
    /// A single ordering and identity for row, linked and export claims.
    fn slot_inventory(&self) -> Vec<(u64, u16, Pc)> {
        let mut slots: Vec<_> = self.functions.iter().flat_map(|row| row.slot_claims(&self.header)).collect();
        for table in self.linked_dispatch.iter().chain(self.exports.iter().flat_map(|e| &e.tables)) {
            slots.extend(table.targets.iter().enumerate().map(|(i, &pc)| (table.base, i as u16, pc)));
        }
        slots.sort_unstable();
        slots.dedup();
        slots
    }

    fn validate_slots(slots: &[(u64, u16, Pc)]) -> Result<(), String> {
        if !slots.is_sorted_by(|a, b| (a.0, a.1) < (b.0, b.1)) {
            return Err("conflicting immutable dispatch slot owners".into());
        }
        Ok(())
    }

    /// Validate the complete table geometry before trusting any slot. Both
    /// cold and targeted readers must exclude code witnesses in table data.
    fn validate_linked_layout(&self) -> Result<LinkedWindows, String> {
        let mut windows = BTreeMap::new();
        for library in &self.header.semantic_contract.linked_exports {
            let placement = library.placement;
            let end = placement.window + (placement.end - placement.start);
            if windows.insert(placement.window, end).is_some() {
                return Err("duplicate linked-library window".into());
            }
        }
        if !windows.iter().is_sorted_by(|(_, end), (start, _)| end <= start) {
            return Err("overlapping linked-library windows".into());
        }
        let windows = LinkedWindows(windows);
        let format = query::register_model(&self.header).map(|(_,abi)| dispatch::word_format(abi));
        let witnesses = &self.linked_dispatch_entries;
        if self.linked_dispatch.len() > dispatch::MAX_TABLES
            || !self.linked_dispatch.is_sorted_by(|a, b| {
                a.geometry().zip(b.geometry()).is_some_and(|((_, end), (start, _))| end <= start)
            })
            || witnesses.is_empty() != self.linked_dispatch.is_empty()
            || !witnesses.is_sorted_by(|a, b| a < b)
            // Every slot must name a witness, and no witness may be in any table.
            || witnesses.iter().any(|pc| windows.at(pc.1).is_none() || dispatch::contains_address(&self.linked_dispatch, pc.1))
            || self.linked_dispatch.iter().any(|table| {
                format != Some((table.bits,table.big_endian))
                || !table.geometry().and_then(|(base, end)| Some((end, windows.at(base)?)))
                    .is_some_and(|(end, (lo, hi))| end <= hi && table.targets.iter().all(|target| {
                        (lo..hi).contains(&target.1) && witnesses.binary_search(target).is_ok()
                    }))
            })
        {
            return Err("invalid linked dispatch layout".into());
        }
        if self.header.semantic_contract.linked_installations.iter().any(|(_,p)| !p.matches_prefix(&self.linked_dispatch)) {
            return Err("unbound installed return prefix".into());
        }
        if !linked_dispatch_fits(&self.linked_dispatch, witnesses) {
            return Err("linked dispatch record exceeds byte budget".into());
        }
        Ok(windows)
    }

    fn validate(&self, jobs: usize) -> Result<(), String> {
        let header = &self.header;
        self.validate_directory()?;
        let mut entries = BTreeMap::new();
        for function in &self.functions {
            if entries.insert(function.entry, function).is_some() {
                return Err(format!("duplicate index function entry {}", function.entry));
            }
            function.validate_row(header)?;
        }
        if let Some((_,abi)) = query::register_model(header) {
            numeric::validate(self,abi)?;
        }
        let linked = &header.semantic_contract.linked_exports;
        let mut witness_images = BTreeSet::new();
        for library in linked {
            witness_images.insert(library.sha1.parse::<ir_analysis::model::SourceImage>()?);
        }
        let window = self.validate_linked_layout()?;
        self.validate_aliases(&window, |entry| entries.contains_key(&entry))?;
        if let Some(exports) = &self.exports {
            exports.validate(&entries, &self.linked_dispatch, header)?;
        }
        if entries.values().any(|row| !row.registry_checks.is_empty()) {
            ownership::validate_catalog(entries.values().copied())?;
        }
        if header.semantic_contract.admission.split_views_sha256.is_some() && entries.values().any(|f| f.opaque_static_calls()) {
            let rows: Vec<_> = entries.values().copied().collect();
            validate_static_components(rows.len(), |i| rows[i].global_callees()
                .filter_map(|pc| rows.binary_search_by_key(&pc, |row| row.entry).ok()), |i| rows[i].static_only_reads())?;
        }
        let imports = self.objects.iter().filter_map(ObjectName::import_entry).collect();
        for &function in entries.values() {
            if header.semantic_contract.admission.split_views_sha256.is_some() {
                function.validate_static_closure(|pc| entries.get(&pc).is_some_and(|f| f.static_only_reads()))?;
            }
            function.validate_global_closure(&header.semantic_contract.memory_regions,
                function.global_callees().map(|pc| entries.get(&pc).map(|row| &row.transitive_globals)))?;
            function.validate_witnesses(header, &imports, |pc| entries.get(&pc).copied())?;
            function.validate_linked_row(&self.linked_dispatch, &window)?;
            for scope in function.return_remainders.iter().filter_map(|claim| claim.scoped.as_ref())
                .chain(function.remainder_uses.iter().map(|site| &site.claim.scoped)) {
                if let ir_analysis::value::RemainderTransport::Linked { image_sha1 } = &scope.basis.transport
                    && (!function.linked_library || !witness_images.contains(&image_sha1.parse::<ir_analysis::model::SourceImage>()?)) {
                    return Err(format!("remainder in {} names an unbound image", function.entry));
                }
            }
        }
        for summary in self.exports.iter().flat_map(|t| &t.symbols).filter_map(|e| e.summary.as_ref()) {
            summary.validate_witness_sources(|image| witness_images.contains(&image))?;
        }
        for &caller in entries.values() { caller.validate_delegations(|pc| entries.get(&pc).copied())?; }
        if let Some(reuse) = &self.reuse {
            if reuse.leaf.as_ref().is_some_and(|leaf| leaf.leaf.is_some() || leaf.fingerprint != reuse.fingerprint) {
                return Err("invalid leaf reuse table".into());
            }
            for table in std::iter::once(reuse).chain(reuse.leaf.as_deref()) {
                if !is_sha1(&table.schedule) {
                    return Err("a reuse table's schedule digest is no SHA-1".into());
                }
                let mut digests = BTreeSet::new();
                let mut rows = BTreeMap::new();
                let checked = ordered_map(table.components.len(), jobs, |i| {
                    table.components[i].validate_with_model(query::register_model(header),
                        header.semantic_contract.assumptions.conservative_host_observations())
                });
                for (data, result) in table.components.iter().zip(checked) {
                    result?;
                    if !digests.insert(&data.digest) {
                        return Err(format!("two component records share the digest {}", data.digest));
                    }
                    for row in data.rows() {
                        if rows.insert(row.entry,row).is_some() {
                            return Err(format!("two component records list member {}", row.entry));
                        }
                    }
                }
                for row in rows.values() {
                    row.validate_delegations(|pc| rows.get(&pc).copied())?;
                    // These observations precede the join. Check them even on
                    // return-only archives and if the published side is empty.
                    let Some(f) = entries.get(&row.entry) else {
                        if row.return_range.is_some() || !row.call_observations.is_empty()
                            || !row.field_deps.is_empty() || row.field_deps_truncated || row.field_payload_incomplete {
                            return Err(format!("missing published replay evidence at {}",row.entry));
                        }
                        continue;
                    };
                    let omitted = f.field_deps_truncated && f.field_deps.is_empty();
                    if row.static_only_reads() != f.static_only_reads() || row.opaque_static_calls() != f.opaque_static_calls()
                        || row.return_range != f.return_range || row.returns != f.returns || row.returns_mode != f.returns_mode
                        || row.call_observations != f.call_observations || row.accesses != f.accesses
                        || row.field_payload_incomplete != f.field_payload_incomplete
                        || !(f.param_fields_truncated && f.param_fields.is_empty())
                            && (row.param_fields != f.param_fields || row.param_fields_truncated != f.param_fields_truncated)
                        || !omitted && (row.field_deps != f.field_deps || row.field_deps_truncated != f.field_deps_truncated) {
                        return Err(format!("replay observations disagree with function {}",row.entry));
                    }
                }
            }
        }
        Self::validate_slots(&self.slot_inventory())?;
        Ok(())
    }

    fn validate_aliases(&self, windows: &LinkedWindows, indexed: impl Fn(Pc) -> bool) -> Result<(), String> {
        let contract = &self.header.semantic_contract;
        for &(_, entry @ Pc(context, pc)) in &self.function_aliases {
            windows.validate_entry(entry)?;
            let valid = match contract.isa.as_str() {
                "x86" => context == arch_x86::LONG.0,
                "gba" | "arm" => (context == arch_gba::ARM.0 && pc.is_multiple_of(4)
                    || context == arch_gba::THUMB.0 && pc.is_multiple_of(2)) && u32::try_from(pc).is_ok(),
                "mips" => (context == arch_mips::MIPS.0 || context == arch_mips::MIPS_FR1.0)
                    && pc.is_multiple_of(4) && pc as i32 as i64 as u64 == pc,
                _ => false,
            };
            // Partial indexes can omit the body, but not the executable range.
            let ranges = &contract.code_ranges;
            let i = ranges.partition_point(|&(_, end)| end <= pc);
            if !valid || !(indexed(entry) || ranges.get(i).is_some_and(|&(start, _)| start <= pc)) {
                return Err(format!("invalid local function alias entry {entry}"));
            }
        }
        Ok(())
    }

    /// The archive and seekable directory expose the same names and extents
    /// before any particular function body has been selected.
    fn validate_directory(&self) -> Result<(), String> {
        self.header.semantic_contract.validate(&self.objects)?;
        self.annotations.validate()?;
        if self.function_aliases.iter().any(|(name, _)| name.trim().is_empty())
            || !self.function_aliases.windows(2).all(|pair| pair[0] < pair[1])
        {
            return Err("empty, duplicate or unsorted function aliases".into());
        }
        let mut symbols = BTreeSet::new();
        for object in &self.objects {
            if object.name.trim().is_empty() || object.end() > 1u128 << 64
                || (object.import_entry().is_some() || object.provenance == Some(ObjectProvenance::Rtti)) && object.size != 0
            {
                return Err(format!("invalid object label or extent at {:#x}", object.base));
            }
            if !symbols.insert(object) {
                return Err(format!("duplicate index object {} at {:#x}", object.name, object.base));
            }
        }
        Ok(())
    }

}
struct LinkedWindows(BTreeMap<u64,u64>);

impl LinkedWindows {
    fn validate_entry(&self, entry: Pc) -> Result<(), String> {
        if self.at(entry.1).is_some() { return Err(format!("main-image entry {entry} overlaps a linked-library window")); }
        Ok(())
    }

    fn at(&self, address: u64) -> Option<(u64,u64)> {
        self.0.range(..=address).next_back().filter(|&(_, end)| address < *end).map(|(&start, &end)| (start,end))
    }
}

#[cfg(test)]
mod tests;
