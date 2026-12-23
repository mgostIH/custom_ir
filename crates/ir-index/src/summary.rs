//! Local evidence and the whole-program join have distinct lifetimes.
//! A published row cannot be replayed and an isolated result is not a publication.
//!
//! ```compile_fail
//! use ir_index::summary::*;
//! fn replay(row: PublishedSummary) -> ComponentSummary { row.into() }
//! ```
//! ```compile_fail
//! use ir_index::summary::*;
//! fn skip_join(row: ComponentSummary) -> PublishedSummary { row.into() }
//! ```
//! ```compile_fail
//! use ir_index::summary::*;
//! fn fake() -> ComponentSummary { Default::default() }
//! ```
//! ```compile_fail
//! use ir_index::summary::ComponentSummary;
//! fn decode(bytes: &[u8]) -> ComponentSummary { serde_json::from_slice(bytes).unwrap() }
//! ```
//! ```compile_fail
//! use ir_index::summary::*;
//! fn grant(row: &mut PublishedSummary) {
//!     row.component = panic!("replace checked component");
//! }
//! ```
//! ```
//! use ir_index::summary::*;
//! fn local(row: &ComponentSummary) -> ReadAuthority { row.authority() }
//! fn published(row: &PublishedSummary) -> ReadAuthority { row.authority() }
//! fn members(component: &AnalyzedComponent) -> &[ComponentSummary] { component.members() }
//! assert!(ReadAuthority::UnboundStaticOnly.is_restricted());
//! assert!(!ReadAuthority::Numeric.is_restricted());
//! ```
use super::*;
use std::{ops::Deref, sync::{Arc, LazyLock}};
use ir_core::provenance::Address;

mod wire;
pub(crate) use wire::{WireComponent, WireComponentRef, serialize_component, deserialize_component};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ReadAuthority {
    Numeric,
    OpaqueStaticCalls,
    BoundDispatchOnly,
    UnboundStaticOnly,
}

impl ReadAuthority {
    pub fn is_restricted(self) -> bool {
        matches!(self, Self::BoundDispatchOnly | Self::UnboundStaticOnly)
    }

    pub fn is_unbound(self) -> bool { self == Self::UnboundStaticOnly }
    pub fn is_opaque(self) -> bool { self == Self::OpaqueStaticCalls }

    pub(crate) fn after_failure(self, direct_boundary: bool) -> Self {
        if self.is_opaque() && !direct_boundary { Self::Numeric } else { self }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct FunctionIdentity {
    pub entry: Pc,
    pub name: String,
    pub blocks: u32,
    pub ops: u32,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct RetainedMachineEvidence {
    pub local_unresolved: bool,
    /// True when discovery recorded an unsupported instruction outside the analyzed body.
    pub discovery_unsupported: bool,
    /// Source PCs where discovery stopped at an indirect-analysis limit.
    pub indirect_analysis_limits: Vec<Pc>,
    /// Typed local discovery/analysis blocker labels independent of optional diagnostic prose.
    pub local_blockers: Vec<String>,
    /// True when the function entry lies in a linker PLT/linkage-stub section.
    pub linkage_stub: bool,
    pub effects: EffectFlags,
    /// A function this one calls, directly or below, was analyzed as the
    /// body its project declares in place of the lifted one, or this one was.
    /// Every fact of the row that crosses such a call holds only if the
    /// declared bodies describe those functions.
    pub declared: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ReturnSiteRecord {
    pub pc: Pc,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub link_bit: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rejection: Option<String>,
}

impl<'de> Deserialize<'de> for ReturnSiteRecord {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Wire {
            pc: Pc,
            #[serde(default)]
            link_bit: Option<bool>,
            #[serde(default)]
            rejection: Option<String>,
        }
        let wire = Wire::deserialize(deserializer)?;
        if wire.link_bit.is_some() && wire.rejection.is_some() {
            return Err(serde::de::Error::custom(
                "return encoding cannot carry both link_bit and rejection",
            ));
        }
        Ok(Self { pc: wire.pc, link_bit: wire.link_bit, rejection: wire.rejection })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LocalFacts {
    /// Presence of conditional control or a partial arithmetic operator in the body.
    pub arithmetic_candidate: bool,
    pub field_deps: Vec<FieldDep>,
    pub field_deps_truncated: bool,
    /// A payload reached an unplaced load, entry lane or opaque register boundary.
    pub field_payload_incomplete: bool,
    pub inputs: Vec<u16>,
    /// Sorted, distinct subset of `inputs` witnessed locally or through closed calls.
    pub direct_inputs: Vec<u16>,
    /// Analysis could not finish collecting direct input witnesses.
    pub direct_inputs_incomplete: bool,
    pub outputs: Vec<u16>,
    pub input_types: BTreeMap<u16, PortType>,
    pub output_types: BTreeMap<u16, PortType>,
    pub machine_returns: u32,
    pub machine_return_sites: Vec<Pc>,
    pub accesses: Vec<Access>,
    /// Local parameter-relative observations, never imported may-effects.
    pub param_fields: Vec<ParamField>,
    pub param_fields_truncated: bool,
    pub delegated_accesses: Vec<DelegatedAccess>,
    /// Places of this function's own memory operations that `accesses`
    /// lists no coordinate for, by what they are relative to: an entry
    /// register (callers place those as `via_call` witnesses), the frame,
    /// or a chain of cells. Reads first in each pair.
    pub unlisted: RelativePlaces,
    /// Present when some return is an exit only in one incoming link mode:
    /// the coverage a call establishing that mode imports. `effects` and
    /// `unknown_causes` then hold for any other caller.
    pub effects_mode: Option<LinkModeEffects>,
    pub shapes: Vec<Shape>,
    /// Local roots only; empty for inherited flags. Export truncation can
    /// block callers even when the body's own effect is fully described.
    pub unknown_causes: UnknownCauses,
    /// Where this body's own unknown causes arose (V14): the first
    /// [`MAX_CAUSE_SITES`] per direction by block, then position.
    pub unknown_sites: UnknownSites,
    /// This body, or one it calls directly or below, holds an instruction the
    /// lifter did not model. The row describes the modeled instructions only:
    /// what that instruction reads, writes and transfers to is not in it, and
    /// it lists no register as preserved. Presence in the analyzed code, not a
    /// proof that an execution reaches it.
    pub unmodeled: bool,
    /// Such an instruction is in this body itself.
    pub unmodeled_here: bool,
    /// Local modeled SSE sites guarded by the supported MXCSR control profile.
    pub mxcsr_guard_sites: u32,
    /// Recorded may-access regions based on a repeated pointer path. These
    /// come from the modeled summary, including callees, not a local site or
    /// a field at a fixed global coordinate.
    pub regular_accesses: Vec<RegularAccess>,
    /// Places linked callees write on return, relative to their call arguments.
    pub linked_initializers: Vec<ir_analysis::effects::LinkedInitializer>,
    /// Analysis of this body or a callee used a receipt proved against the lifted code.
    pub proved_receipt: bool,
    /// A function this one calls, directly or below, is another image's,
    /// analyzed as the summary that image's index exports (V14): every fact
    /// of the row crossing such a call holds only if that index describes the
    /// library the process loads.
    pub linked_library: bool,
    pub partial_types: bool,
    /// Exact address operands in this body, not necessarily memory accesses.
    pub data_refs: Vec<DataRef>,
    pub data_refs_truncated: bool,
    /// Omitted call argument tuples while fitting the archival row.
    pub call_args_truncated: bool,
    /// Structured return-site encoding and rejection facts independent of diagnostic prose.
    pub return_encodings: Vec<ReturnSiteRecord>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Transfers {
    /// ABI scalar projection of the closed, bottom-up normal-return summary.
    pub return_range: Option<ReturnRange>,
    pub preserved: Vec<u16>,
    /// Registers proved overwritten before any read at every canonical normal
    /// return, under the index's normal-memory contract.
    pub must_write_regs: Vec<u16>,
    /// Bottom-up: register values proved at every modeled return to the
    /// caller, for any caller and entry state, under the index's contracts.
    /// An absent register is unconstrained; traps and nonreturning paths say nothing.
    pub returns: Vec<RegisterFact>,
    /// The incoming link-mode bit `returns` is conditional on, when some
    /// return is an exit only in that mode.
    pub returns_mode: Option<bool>,
    /// Bottom-up: where the address in a result register points at every
    /// modeled return, for any caller, relative to this function's entry
    /// state. One entry per register, sorted; a register without one is not
    /// known to hold an address of a described place. A register whose every
    /// place is a constant address has none: `returns` describes such values.
    pub return_origins: Vec<ReturnOrigin>,
    /// Partial normal-return claims. Claims without scope and basis metadata
    /// are not transferable.
    pub return_remainders: Vec<ReturnRemainder>,
    /// Scope obligations discharged at reachable direct calls in this body.
    pub remainder_uses: Vec<RemainderUse>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct JoinedEvidence {
    /// Direct memory operations and their closure under the indexed call graph.
    pub direct_globals: GlobalFootprint,
    pub transitive_globals: GlobalFootprint,
    /// Post-SCC observations. Never implicit entry assumptions.
    pub caller_ranges: Option<CallerRanges>,
    /// Loader and raw-image evidence, absent if any part of coverage was unknown.
    pub entry_coverage: Option<EntryCoverage>,
    /// Loader and literal evidence collected independently of the caller join.
    pub entry_witness: Option<numeric::EntryWitness>,
    /// Sparse directory of canonical installations referenced by local fresh dispatches.
    pub fresh_stores: Vec<FreshStore>,
    /// Canonical table installations referenced by receiver-specific searches.
    pub receiver_stores: Vec<FreshStore>,
    /// Independent immutable secondary vtable prefixes referenced by `secondary_rtti` witnesses.
    pub secondary_tables: Vec<DispatchTable>,
    pub returning_tails: Vec<(u32, Pc, Pc)>,
    pub callback_checks: Vec<ownership::CallbackCheck>,
    /// Actual operands from the supplying calls, independent of consumers.
    pub callback_actuals: Vec<ownership::Actual>,
    pub callback_bindings: Vec<ownership::Binding>,
    /// Independent L1 receiver and immutable-word witnesses in transfer order.
    pub receiver_scopes: Vec<ReceiverScope>,
    pub publication_stores: Vec<ir_analysis::memory::Publication>,
    pub checked_uses: Vec<ownership::CheckedUses>,
    /// Independent, ordered binding of each confined load to its installation.
    pub confined_loads: Vec<[u8; 32]>,
    pub installed_loads: Vec<[u8; 32]>,
    pub installed_return: Option<Box<InstalledProducer>>,
    pub installations: Vec<Installation>,
    /// Loader/immutable prefixes at this writer, independent of consumers.
    pub installed_tables: Vec<DispatchTable>,
    /// Unique L1 predecessors, in block-key order, for live crossing checks.
    pub installed_predecessors: Vec<(u32,u32)>,
    /// Independent L1 capture-read witnesses for `CapturedTarget` replay.
    pub captured_reads: Vec<CapturedRead>,
    pub confined_return: Option<Box<ownership::ConfinedReturn>>,
    pub callback_stores: Vec<ownership::CallbackStore>,
    pub registry_checks: Vec<ownership::RegistryCheck>,
    pub registry_catalog: Option<Box<[u8; 32]>>,
    pub calls: Vec<CallEdge>,
    /// None means no site inventory was collected.
    pub indirect_sites: Option<Vec<IndirectRecord>>,
    /// First failed value-flow derivation, in site inventory order.
    pub flow_losses: Vec<FlowLoss>,
    /// Immutable dispatch prefixes containing this entry: (table, slot index).
    /// Membership suggests an ABI receiver, not a declaration of its type.
    pub method_slots: Vec<(u64, u16)>,
    pub method_slots_truncated: bool,
    /// Observed immutable table installations relative to an input shape.
    /// They need not be the last writes on every path.
    pub receiver_stamps: Vec<ir_analysis::codeptr::flow::Stamp>,
    pub caller_dead: Vec<u16>,
    pub unknown_callers: bool,
    /// Top-down: what reachable known direct call sites hold in this
    /// function's input registers. Evidence about those sites, never a fact
    /// about the function: its other callers are unknown, and no analysis of
    /// its body used these values.
    pub caller_arguments: Vec<CallerArgument>,
    /// Some known caller failed analysis or transfers here through a computed
    /// target, so `caller_arguments` omits its sites even among known callers.
    pub caller_arguments_incomplete: bool,
    /// This function itself was analyzed as its declared body: the row
    /// describes that body, not the instructions at the entry.
    pub declared_here: bool,
    /// A known call site behind `caller_arguments` or `caller_dead` is in a
    /// function marked `declared`: that evidence may rest on a declared body.
    pub declared_callers: bool,
    /// This function itself was analyzed using its proved receipt.
    pub proved_receipt_here: bool,
    /// Known-caller evidence was observed in a row marked `proved_receipt`.
    pub proved_receipt_callers: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub(crate) struct ComponentNotes(pub(crate) Vec<String>);

/// The sorted public projection, including the component's own notes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct PublicationNotes(Vec<String>);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct SiteFacts {
    pub(crate) calls: trace::CallFacts,
    pub(crate) observations: Vec<(u32, Pc, u16, Option<RegisterFact>)>,
}

/// Only the analysis attempt and the archive decoder assemble this input.
/// No caller evidence or other publication fields are available here.
#[derive(Debug, Default)]
pub(crate) struct Analysis {
    pub(crate) identity: FunctionIdentity,
    pub(crate) machine: RetainedMachineEvidence,
    pub(crate) local: LocalFacts,
    pub(crate) sites: SiteFacts,
    pub(crate) transfers: Transfers,
    pub(crate) out_writes: Vec<OutWrite>,
    pub(crate) notes: ComponentNotes,
    pub(crate) delegation_truncated: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Body {
    machine: RetainedMachineEvidence,
    local: LocalFacts,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct NumericFacts {
    body: Body,
    sites: SiteFacts,
    transfers: Transfers,
    out_writes: Vec<OutWrite>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct OpaqueFacts {
    body: Body,
    sites: SiteFacts,
    transfers: Transfers,
}

/// Validated once, with no mutable access: no computed arguments, and every
/// observed lane is an unknown contribution rather than a numeric value.
#[derive(Clone, Debug, PartialEq, Eq)]
struct StaticSites(SiteFacts);

#[derive(Clone, Debug, PartialEq, Eq)]
struct DispatchFacts { body: Body, sites: StaticSites }
#[derive(Clone, Debug, PartialEq, Eq)]
struct CandidateFacts { body: Body, sites: StaticSites }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FunctionOutcome {
    Analyzed,
    SkippedByBudget,
    Unsupported,
    Failed,
}

impl FunctionOutcome {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Analyzed => "analyzed",
            Self::SkippedByBudget => "skipped_by_budget",
            Self::Unsupported => "unsupported",
            Self::Failed => "failed",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AnalysisFailure(String);

#[derive(Clone, Debug, PartialEq, Eq)]
struct FailedComponent {
    authority: ReadAuthority,
    failure: AnalysisFailure,
    retained: RetainedMachineEvidence,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ComponentResult {
    Complete(NumericFacts),
    Opaque(OpaqueFacts),
    BoundDispatch(DispatchFacts),
    UnboundStatic(CandidateFacts),
    Failed(FailedComponent),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComponentSummary {
    identity: FunctionIdentity,
    result: ComponentResult,
    notes: ComponentNotes,
    delegation_truncated: bool,
}

impl Deref for ComponentSummary {
    type Target = FunctionIdentity;
    fn deref(&self) -> &FunctionIdentity { &self.identity }
}

impl ComponentSummary {
    pub(crate) fn success(input: Analysis, authority: ReadAuthority) -> Result<Self, String> {
        let Analysis { identity, machine, local, sites, transfers, out_writes, notes, delegation_truncated } = input;
        let body = Body { machine, local };
        let result = match authority {
            ReadAuthority::Numeric => ComponentResult::Complete(NumericFacts { body, sites, transfers, out_writes }),
            ReadAuthority::OpaqueStaticCalls => {
                validate_boundary(identity.entry, false, &body.machine.effects)?;
                if !out_writes.is_empty() || body.local.effects_mode.is_some_and(|mode|
                    !mode.unknown_read || !mode.unknown_write || !mode.host_observer) {
                    return Err(format!("precise outbound effects at opaque boundary {}", identity.entry));
                }
                ComponentResult::Opaque(OpaqueFacts { body, sites, transfers })
            }
            ReadAuthority::BoundDispatchOnly | ReadAuthority::UnboundStaticOnly => {
                if transfers != Transfers::default() || !out_writes.is_empty() || !sites.calls.computed.is_empty()
                    || sites.observations.iter().any(|o| o.3.is_some()) {
                    return Err(format!("invalid proof from static-only executable reads at {}", identity.entry));
                }
                let sites = StaticSites(sites);
                if authority.is_unbound() { ComponentResult::UnboundStatic(CandidateFacts { body, sites }) }
                else { ComponentResult::BoundDispatch(DispatchFacts { body, sites }) }
            }
        };
        Ok(Self { identity, result, notes, delegation_truncated })
    }

    pub fn authority(&self) -> ReadAuthority {
        match &self.result {
            ComponentResult::Complete(_) => ReadAuthority::Numeric,
            ComponentResult::Opaque(_) => ReadAuthority::OpaqueStaticCalls,
            ComponentResult::BoundDispatch(_) => ReadAuthority::BoundDispatchOnly,
            ComponentResult::UnboundStatic(_) => ReadAuthority::UnboundStaticOnly,
            ComponentResult::Failed(f) => f.authority,
        }
    }

    pub fn failure(&self) -> Option<&str> {
        match &self.result {
            ComponentResult::Failed(f) => Some(&f.failure.0),
            ComponentResult::Complete(_)
            | ComponentResult::Opaque(_)
            | ComponentResult::BoundDispatch(_)
            | ComponentResult::UnboundStatic(_) => None,
        }
    }

    fn body(&self) -> Option<&Body> {
        match &self.result {
            ComponentResult::Complete(f) => Some(&f.body),
            ComponentResult::Opaque(f) => Some(&f.body),
            ComponentResult::BoundDispatch(f) => Some(&f.body),
            ComponentResult::UnboundStatic(f) => Some(&f.body),
            ComponentResult::Failed(_) => None,
        }
    }

    fn body_mut(&mut self) -> Option<&mut Body> {
        match &mut self.result {
            ComponentResult::Complete(f) => Some(&mut f.body),
            ComponentResult::Opaque(f) => Some(&mut f.body),
            ComponentResult::BoundDispatch(f) => Some(&mut f.body),
            ComponentResult::UnboundStatic(f) => Some(&mut f.body),
            ComponentResult::Failed(_) => None,
        }
    }

    pub fn machine(&self) -> &RetainedMachineEvidence {
        if let ComponentResult::Failed(f) = &self.result { &f.retained }
        else { &self.body().expect("successful analysis").machine }
    }

    pub fn local(&self) -> &LocalFacts {
        static EMPTY: LazyLock<LocalFacts> = LazyLock::new(LocalFacts::default);
        self.body().map_or(&EMPTY, |b| &b.local)
    }

    pub fn transfers(&self) -> &Transfers {
        static EMPTY: LazyLock<Transfers> = LazyLock::new(Transfers::default);
        match &self.result {
            ComponentResult::Complete(f) => &f.transfers,
            ComponentResult::Opaque(f) => &f.transfers,
            ComponentResult::BoundDispatch(_)
            | ComponentResult::UnboundStatic(_)
            | ComponentResult::Failed(_) => &EMPTY,
        }
    }

    fn sites(&self) -> &SiteFacts {
        static EMPTY: LazyLock<SiteFacts> = LazyLock::new(SiteFacts::default);
        match &self.result {
            ComponentResult::Complete(f) => &f.sites,
            ComponentResult::Opaque(f) => &f.sites,
            ComponentResult::BoundDispatch(f) => &f.sites.0,
            ComponentResult::UnboundStatic(f) => &f.sites.0,
            ComponentResult::Failed(_) => &EMPTY,
        }
    }

    pub fn call_facts(&self) -> &trace::CallFacts { &self.sites().calls }
    pub fn call_observations(&self) -> &[(u32, Pc, u16, Option<RegisterFact>)] { &self.sites().observations }
    pub fn out_writes(&self) -> &[OutWrite] {
        if let ComponentResult::Complete(f) = &self.result { &f.out_writes } else { &[] }
    }
    pub fn diagnostics(&self) -> &[String] { &self.notes.0 }
    pub fn delegation_truncated(&self) -> bool { self.delegation_truncated }

    pub(crate) fn refresh_machine(&mut self, limits: &mut Vec<Pc>, stub: bool) {
        let machine = match &mut self.result {
            ComponentResult::Failed(f) => &mut f.retained,
            ComponentResult::Complete(f) => &mut f.body.machine,
            ComponentResult::Opaque(f) => &mut f.body.machine,
            ComponentResult::BoundDispatch(f) => &mut f.body.machine,
            ComponentResult::UnboundStatic(f) => &mut f.body.machine,
        };
        machine.linkage_stub = stub;
        machine.indirect_analysis_limits.append(limits);
        machine.indirect_analysis_limits.sort_unstable();
        machine.indirect_analysis_limits.dedup();
    }
}

pub(crate) fn fail_component(identity: FunctionIdentity, authority: ReadAuthority, mut retained: RetainedMachineEvidence,
    notes: ComponentNotes, error: String) -> ComponentSummary {
    retained.local_unresolved = true;
    retained.effects.unknown_call = true;
    retained.effects.unknown_read = true;
    retained.effects.unknown_write = true;
    retained.effects.host_observer = true;
    retained.effects.arch_host_observer = false;
    failed_member(identity, authority, retained, notes, error)
}

// Archived machine evidence is already finalized. Do not repair or
// overwrite it at decode: malformed evidence must reach the validator.
fn failed_member(identity: FunctionIdentity, authority: ReadAuthority, retained: RetainedMachineEvidence,
    notes: ComponentNotes, error: String) -> ComponentSummary {
    let result = ComponentResult::Failed(FailedComponent { authority, failure: AnalysisFailure(error), retained });
    ComponentSummary { identity, result, notes, delegation_truncated: false }
}

type CallerUses = BTreeMap<Address, whole::CallerUse>;
type ArgumentEvidence = Vec<whole::Passed>;

pub(crate) struct ComponentResources {
    pub(crate) variant_nodes: usize,
    pub(crate) trampoline_lookups: usize,
}

pub struct AnalyzedComponent {
    members: Box<[ComponentSummary]>,
    uses: CallerUses,
    passed: ArgumentEvidence,
    resources: ComponentResources,
}

impl AnalyzedComponent {
    pub fn members(&self) -> &[ComponentSummary] { &self.members }
    pub(crate) fn into_parts(self) -> (Box<[ComponentSummary]>, CallerUses, ArgumentEvidence, ComponentResources) {
        (self.members, self.uses, self.passed, self.resources)
    }
}

pub(crate) fn analyze_component(members: Box<[ComponentSummary]>, uses: CallerUses,
    passed: ArgumentEvidence, resources: ComponentResources) -> Result<AnalyzedComponent, String> {
    let first = members.first().ok_or("empty analyzed component")?;
    if members.windows(2).any(|p| p[0].entry >= p[1].entry)
        || members.iter().any(|m| (m.authority().is_restricted() || first.authority().is_restricted())
            && m.authority() != first.authority()) {
        return Err("unordered or mixed-authority component".into());
    }
    if first.authority().is_restricted() && (passed.iter().any(|p| p.value.is_some() || p.place.is_some())
        || uses.values().any(|u| !u.incomplete || !u.observed.is_empty())) {
        return Err("semantic results in static-only executable component".into());
    }
    Ok(AnalyzedComponent { members, uses, passed, resources })
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct JoinedFacts {
    evidence: JoinedEvidence,
    // Absent when every machine site survived the join.
    projected: Option<trace::CallFacts>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublishedSummary {
    component: Arc<ComponentSummary>,
    joined: JoinedFacts,
    notes: PublicationNotes,
}

impl Deref for PublishedSummary {
    type Target = FunctionIdentity;
    fn deref(&self) -> &FunctionIdentity { &self.component.identity }
}

impl PublishedSummary {
    pub(crate) fn begin_join(component: Arc<ComponentSummary>) -> Self {
        let evidence = JoinedEvidence { unknown_callers: true, ..JoinedEvidence::default() };
        Self { component, joined: JoinedFacts { evidence, projected: None }, notes: PublicationNotes::default() }
    }

    /// Apply loader metadata, not a transfer or analysis grant.
    pub fn set_linkage_stub(&mut self, stub: bool) {
        if self.machine().linkage_stub != stub {
            Arc::make_mut(&mut self.component).refresh_machine(&mut Vec::new(), stub);
        }
    }

    pub fn set_name(&mut self, name: &str) {
        if self.name != name { name.clone_into(&mut Arc::make_mut(&mut self.component).identity.name); }
    }

    pub(crate) fn mark_declared(&mut self) {
        self.joined.evidence.declared_here = true;
        let component = Arc::make_mut(&mut self.component);
        if let ComponentResult::Failed(f) = &mut component.result {
            f.retained.declared = true;
            return;
        }
        let body = component.body_mut().expect("successful declared body");
        body.machine.declared = true;
        let local = &mut body.local;
        // In a declared body the only unconstrained memory addresses
            // represent the declaration's explicit `unknown` footprint.
            for causes in [&mut local.unknown_causes.read, &mut local.unknown_causes.write] {
                if causes.contains(crate::UnknownCause::NonAffineAddress) {
                    causes.remove(crate::UnknownCause::NonAffineAddress);
                    causes.insert(crate::UnknownCause::DeclaredMemory);
                }
            }
            for sites in [&mut local.unknown_sites.read, &mut local.unknown_sites.write] {
                for site in sites.iter_mut().filter(|site| site.cause == crate::UnknownCause::NonAffineAddress) {
                    site.cause = crate::UnknownCause::DeclaredMemory;
                }
                sites.sort_unstable_by_key(|site| (site.block, site.op.map_or(u64::MAX, u64::from), site.cause));
                sites.dedup();
            }
    }

    pub fn add_publication_note(&mut self, note: String) { self.notes.0.push(note); }

    pub fn bind_installed_prefix(&mut self, flow: &ir_analysis::codeptr::flow::ExportFlow, tables: &[DispatchTable]) {
        if let Some(producer) = &mut self.joined.evidence.installed_return { producer.bind_prefix(flow, tables); }
    }

    pub fn sort_calls_by_source(&mut self) {
        self.joined.evidence.calls.sort_unstable_by(|a, b| a.source.cmp(&b.source).then_with(|| a.cmp(b)));
    }

    /// Reduce to the report's call and external-entry inventory after
    /// checking site witnesses against the full machine inventory.
    pub fn retain_call_targets(&mut self) {
        self.joined.evidence.calls.retain(|edge| {
            use EdgeKind::*;
            edge.kind.indirect_confidence().is_some() || matches!(edge.kind,
                Direct | DirectExternal | StaticCall | HumanCall | TraceCall | TraceProjectCall
                | HumanEntry | TraceEntry | TraceProjectEntry)
        });
    }

    pub(crate) fn component(&self) -> &ComponentSummary { &self.component }
    pub fn authority(&self) -> ReadAuthority { self.component.authority() }
    pub fn failure(&self) -> Option<&str> { self.component.failure() }
    pub fn outcome(&self) -> FunctionOutcome {
        match self.failure() {
            None => FunctionOutcome::Analyzed,
            Some("whole-image function limit" | "canonical function exceeds block limit") => {
                FunctionOutcome::SkippedByBudget
            }
            Some(msg) if msg.starts_with("unsupported") || msg.starts_with("unmodeled") => {
                FunctionOutcome::Unsupported
            }
            Some(_) => FunctionOutcome::Failed,
        }
    }
    pub fn machine(&self) -> &RetainedMachineEvidence { self.component.machine() }
    pub fn local(&self) -> &LocalFacts { self.component.local() }
    pub fn transfers(&self) -> &Transfers { self.component.transfers() }
    pub fn out_writes(&self) -> &[OutWrite] { self.component.out_writes() }
    pub fn call_observations(&self) -> &[(u32, Pc, u16, Option<RegisterFact>)] { self.component.call_observations() }
    pub fn call_facts(&self) -> &trace::CallFacts { self.joined.projected.as_ref().unwrap_or_else(|| self.component.call_facts()) }
    pub fn delegation_truncated(&self) -> bool { self.component.delegation_truncated }
    pub fn diagnostics(&self) -> &[String] { &self.notes.0 }
    pub fn joined(&self) -> &JoinedEvidence { &self.joined.evidence }
    pub(crate) fn joined_mut(&mut self) -> &mut JoinedEvidence { &mut self.joined.evidence }
    pub(crate) fn publication_notes(&mut self) -> &mut Vec<String> { &mut self.notes.0 }
    pub(crate) fn clear_diagnostics(&mut self) {
        self.notes.0.clear();
        if !self.component.notes.0.is_empty() { Arc::make_mut(&mut self.component).notes.0.clear(); }
    }
    pub(crate) fn truncate_delegations(&mut self) { Arc::make_mut(&mut self.component).delegation_truncated = true; }
    pub(crate) fn has_unprojected_calls(&self) -> bool { self.joined.projected.is_none() }
    pub(crate) fn fit_notes(&mut self, component: bool) -> &mut Vec<String> {
        if component { &mut Arc::make_mut(&mut self.component).notes.0 } else { self.publication_notes() }
    }
    pub(crate) fn fit_local(&mut self) -> &mut LocalFacts {
        &mut Arc::make_mut(&mut self.component).body_mut().expect("only successful rows have optional facts").local
    }
}

pub(crate) fn publish(mut row: PublishedSummary) -> Result<PublishedSummary, String> {
    let sites = row.joined.evidence.indirect_sites.as_deref().unwrap_or_default();
    row.joined.projected = row.component.call_facts().project(sites, &row.joined.evidence.calls);
    row.notes.0.extend_from_slice(row.component.diagnostics());
    row.notes.0.sort();
    row.notes.0.dedup();
    row.component.validate_static_only(row.joined(), row.joined.evidence.calls.iter())?;
    Ok(row)
}


// Consumer test suites assemble deliberately inconsistent facts to exercise
// admission. Production callers have no mutable access to these projections.
#[cfg(any(test, feature = "test-fixtures"))]
mod fixtures {
    use super::*;

    impl PublishedSummary {
        pub fn fixture() -> Self {
            let row = ComponentSummary::success(Analysis::default(), ReadAuthority::Numeric).expect("numeric fixture");
            Self { component: Arc::new(row), joined: JoinedFacts { evidence: JoinedEvidence::default(), projected: None },
                notes: PublicationNotes::default() }
        }
        pub fn edit_identity(&mut self) -> &mut FunctionIdentity { &mut Arc::make_mut(&mut self.component).identity }
        pub fn edit_joined(&mut self) -> &mut JoinedEvidence { &mut self.joined.evidence }
        pub fn edit_machine(&mut self) -> &mut RetainedMachineEvidence {
            Arc::make_mut(&mut self.component).edit_machine()
        }
        pub fn edit_local(&mut self) -> &mut LocalFacts { self.fit_local() }
        pub fn edit_transfers(&mut self) -> &mut Transfers { Arc::make_mut(&mut self.component).edit_transfers() }
        pub fn edit_diagnostics(&mut self) -> &mut Vec<String> { self.publication_notes() }
        pub fn edit_call_facts(&mut self) -> &mut trace::CallFacts {
            Arc::make_mut(&mut self.component).edit_call_facts()
        }
        pub fn edit_call_observations(&mut self) -> &mut Vec<(u32, Pc, u16, Option<RegisterFact>)> {
            &mut Arc::make_mut(&mut self.component).numeric_fixture().sites.observations
        }
        pub fn edit_out_writes(&mut self) -> &mut Vec<OutWrite> {
            &mut Arc::make_mut(&mut self.component).numeric_fixture().out_writes
        }
        pub fn edit_delegation_truncated(&mut self) -> &mut bool { &mut Arc::make_mut(&mut self.component).delegation_truncated }
        pub fn fixture_failure(&mut self, message: String) {
            self.component = Arc::new(fail_component(self.component.identity.clone(), self.authority(), self.machine().clone(),
                ComponentNotes::default(), message));
            self.joined.projected = None;
        }
    }

    impl ComponentSummary {
        fn numeric_fixture(&mut self) -> &mut NumericFacts {
            let ComponentResult::Complete(f) = &mut self.result else { panic!("expected numeric fixture") };
            f
        }
        pub(crate) fn edit_machine(&mut self) -> &mut RetainedMachineEvidence {
            match &mut self.result {
                ComponentResult::Failed(f) => &mut f.retained,
                ComponentResult::Complete(f) => &mut f.body.machine,
                ComponentResult::Opaque(f) => &mut f.body.machine,
                ComponentResult::BoundDispatch(f) => &mut f.body.machine,
                ComponentResult::UnboundStatic(f) => &mut f.body.machine,
            }
        }
        pub(crate) fn edit_transfers(&mut self) -> &mut Transfers { &mut self.numeric_fixture().transfers }
        pub(crate) fn edit_call_facts(&mut self) -> &mut trace::CallFacts {
            match &mut self.result {
                ComponentResult::Complete(f) => &mut f.sites.calls,
                ComponentResult::Opaque(f) => &mut f.sites.calls,
                ComponentResult::BoundDispatch(f) => &mut f.sites.0.calls,
                ComponentResult::UnboundStatic(f) => &mut f.sites.0.calls,
                ComponentResult::Failed(_) => panic!("failed member has no sites"),
            }
        }
    }
}

#[cfg(test)]
impl ComponentSummary {
    pub(crate) fn edit_delegation_truncated(&mut self) -> &mut bool { &mut self.delegation_truncated }
    pub(crate) fn edit_identity(&mut self) -> &mut FunctionIdentity { &mut self.identity }
    pub(crate) fn edit_local(&mut self) -> &mut LocalFacts { &mut self.body_mut().expect("body").local }
    pub(crate) fn edit_diagnostics(&mut self) -> &mut Vec<String> { &mut self.notes.0 }
}

#[cfg(test)]
impl PublishedSummary {
    pub(crate) fn edit_component_diagnostics(&mut self) -> &mut Vec<String> {
        Arc::make_mut(&mut self.component).edit_diagnostics()
    }

    pub(crate) fn fixture_authority(&mut self, authority: ReadAuthority) {
        let row = self.component();
        let draft = Analysis { identity: row.identity.clone(), machine: row.machine().clone(), local: row.local().clone(),
            sites: row.sites().clone(), transfers: row.transfers().clone(), out_writes: row.out_writes().to_vec(),
            notes: row.notes.clone(), delegation_truncated: row.delegation_truncated };
        self.component = Arc::new(if let Some(e) = row.failure() {
            fail_component(draft.identity, authority, draft.machine, draft.notes, e.into())
        } else { ComponentSummary::success(draft, authority).expect("valid fixture authority") });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const AUTHORITIES: [ReadAuthority; 4] = [ReadAuthority::Numeric, ReadAuthority::OpaqueStaticCalls,
        ReadAuthority::BoundDispatchOnly, ReadAuthority::UnboundStaticOnly];

    fn draft(entry: u64) -> Analysis {
        Analysis {
            identity: FunctionIdentity { entry: Pc(0, entry), ..Default::default() },
            machine: RetainedMachineEvidence { effects: EffectFlags { unknown_call: true, host_observer: true,
                unknown_read: true, unknown_write: true, ..Default::default() }, ..Default::default() },
            ..Default::default()
        }
    }

    #[test]
    fn diagnostics_neither_grant_authority_nor_change_truncation() -> Result<(), String> {
        for authority in AUTHORITIES {
            for failed in [false, true] {
                let mut row = if failed {
                    fail_component(draft(1).identity, authority, RetainedMachineEvidence::default(),
                        ComponentNotes::default(), "analysis stopped".into())
                } else { ComponentSummary::success(draft(1), authority)? };
                row.notes.0.push("factory-reject prose belongs to the emitter".into());
                row.notes.0.push(format!("{VIA_CALL_TRUNCATED}: arbitrary prose"));
                assert_eq!(row.authority(), authority);
                assert_eq!(row.failure().is_some(), failed);
                assert!(!row.delegation_truncated());
                let encoded = serde_json::to_vec(&wire::WireComponentRef(&row)).expect("encode component");
                let decoded: wire::WireComponent = serde_json::from_slice(&encoded).expect("decode component");
                assert_eq!(decoded.0, row);
                if failed {
                    assert!(row.machine().effects.unknown_call && row.machine().effects.unknown_read
                        && row.machine().effects.unknown_write && row.machine().effects.host_observer);
                    assert!(row.out_writes().is_empty() && row.call_facts().is_empty());
                }
            }
        }
        Ok(())
    }

    #[test]
    fn wire_requires_matching_authority_and_never_interprets_prose() -> Result<(), String> {
        for authority in AUTHORITIES {
            let component = ComponentSummary::success(draft(1), authority)?;
            let row = publish(PublishedSummary::begin_join(Arc::new(component)))?;
            let encoded = serde_json::to_value(row).expect("encode published");
            for key in ["read_authority", "delegation_truncated"] {
                let mut missing = encoded.clone();
                missing["component"].as_object_mut().expect("component object").remove(key);
                assert!(serde_json::from_value::<PublishedSummary>(missing).expect_err("missing key").to_string().contains(key));
            }
            for other in AUTHORITIES {
                let mut wrong = encoded.clone();
                wrong["component"]["read_authority"] = serde_json::json!(other);
                assert_eq!(serde_json::from_value::<PublishedSummary>(wrong).is_ok(), authority == other);
            }
            for truncated in [false, true] {
                let mut swapped = encoded.clone();
                swapped["component"]["delegation_truncated"] = truncated.into();
                swapped["component"]["diagnostics"] = serde_json::json!([
                    "load-bound callees analyzed as opaque ABI calls",
                    "static-only executable reads: register transfers and semantic exports withheld"
                ]);
                swapped["publication_diagnostics"] = serde_json::json!([
                    "load-bound dispatch only: register transfers and semantic exports withheld",
                    "via_call evidence truncated"
                ]);
                let decoded: PublishedSummary = serde_json::from_value(swapped.clone()).expect("decode swapped");
                assert_eq!((decoded.authority(), decoded.delegation_truncated()), (authority, truncated));
                assert_eq!(serde_json::to_value(decoded).expect("re-encode"), swapped);
            }
        }
        Ok(())
    }

    #[test]
    fn failed_wire_requires_every_conservative_flag_and_no_success_fields() {
        let mut row = PublishedSummary::fixture();
        row.fixture_failure("limit".into());
        let encoded = serde_json::to_value(row).expect("encode failed");
        for field in ["local_unresolved", "unknown_call", "unknown_read", "unknown_write", "host_observer", "arch_host_observer"] {
            let mut bad = encoded.clone();
            let retained = &mut bad["component"]["result"]["retained"];
            if field == "local_unresolved" { retained[field] = false.into(); }
            else { retained["effects"][field] = (field == "arch_host_observer").into(); }
            assert!(serde_json::from_value::<PublishedSummary>(bad).expect_err("nonconservative").to_string().contains("conservative"), "{field}");
        }
        for field in ["body", "sites", "transfers", "out_writes"] {
            let mut bad = encoded.clone();
            bad["component"]["result"][field] = serde_json::json!({});
            assert!(serde_json::from_value::<PublishedSummary>(bad).expect_err("success field").to_string().contains("unknown field"), "{field}");
        }
    }

    #[test]
    fn restricted_members_and_recursive_groups_cannot_restore_values() -> Result<(), String> {
        for authority in [ReadAuthority::UnboundStaticOnly, ReadAuthority::BoundDispatchOnly] {
            let mut input = draft(1);
            input.transfers.preserved.push(1);
            assert!(ComponentSummary::success(input, authority).is_err());
            let mut input = draft(1);
            input.sites.calls.computed.push((0, vec![(1, 42)]));
            assert!(ComponentSummary::success(input, authority).is_err());
            let members = vec![ComponentSummary::success(draft(1), authority)?,
                ComponentSummary::success(draft(2), ReadAuthority::Numeric)?];
            assert!(analyze_component(members.into_boxed_slice(), BTreeMap::new(), Vec::new(),
                ComponentResources { variant_nodes: 0, trampoline_lookups: 0 }).is_err());
        }
        Ok(())
    }

    #[test]
    fn only_a_direct_machine_edge_witnesses_a_failed_opaque_boundary() {
        let component = fail_component(draft(1).identity, ReadAuthority::OpaqueStaticCalls,
            RetainedMachineEvidence::default(), ComponentNotes::default(), "failed".into());
        let mut row = PublishedSummary::begin_join(Arc::new(component));
        let edge = CallEdge { source: row.entry, target: Pc(0, 2), kind: EdgeKind::StaticCall,
            args: Vec::new(), reads: None, location: None };
        row.joined.evidence.calls.push(edge);
        assert!(publish(row.clone()).is_err());
        row.joined.evidence.calls[0].kind = EdgeKind::Direct;
        let row = publish(row).expect("publish with direct edge");
        assert!(row.validate_static_closure(|_| false).is_err());
        row.validate_static_closure(|pc| pc == Pc(0, 2)).expect("valid static closure");
    }

    #[test]
    fn publication_does_not_prune_component_call_sites() -> Result<(), String> {
        let mut input = draft(1);
        input.identity.blocks = 1;
        input.sites.calls.computed.push((0, vec![(1, 42)]));
        let local = Arc::new(ComponentSummary::success(input, ReadAuthority::Numeric)?);
        let row = publish(PublishedSummary::begin_join(Arc::clone(&local)))?;
        assert!(row.call_facts().computed.is_empty());
        assert_eq!(local.call_facts().computed, [(0, vec![(1, 42)])]);
        let wire = serde_json::to_vec(&row).expect("encode published");
        let decoded: PublishedSummary = serde_json::from_slice(&wire).expect("decode published");
        assert_eq!(decoded.component(), local.as_ref());
        assert_eq!(decoded.call_facts(), row.call_facts());
        Ok(())
    }

    #[test]
    fn return_site_record_rejects_both_link_bit_and_rejection() {
        let json = r#"{"pc":[0,4096],"link_bit":true,"rejection":"no_web"}"#;
        let err = serde_json::from_str::<ReturnSiteRecord>(json)
            .expect_err("mutually exclusive fields must fail decode");
        assert!(err.to_string().contains("link_bit and rejection"), "{err}");
    }
}
