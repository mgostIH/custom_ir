//! V29 archive / QIDX v12 row encoding. The three reserved wire tokens
//! are decoded here, never inserted into or read from presentation notes.
use super::*;
use serde::{Deserializer, Serializer, de::Error};

const TOKENS: [(ReadAuthority, &str); 3] = [
    (ReadAuthority::UnboundStaticOnly, "static-only executable reads: register transfers and semantic exports withheld"),
    (ReadAuthority::BoundDispatchOnly, "load-bound dispatch only: register transfers and semantic exports withheld"),
    (ReadAuthority::OpaqueStaticCalls, "load-bound callees analyzed as opaque ABI calls"),
];

pub(crate) fn is_reserved_token(note: &str) -> bool {
    TOKENS.iter().any(|(_, token)| note == *token)
}

#[derive(Debug)]
pub(crate) struct SourceAuthority {
    pub(crate) authority: ReadAuthority,
    notes: Vec<String>,
}

impl Default for SourceAuthority {
    fn default() -> Self { Self { authority: ReadAuthority::Numeric, notes: Vec::new() } }
}

impl<'de> Deserialize<'de> for SourceAuthority {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let mut notes = compact::diagnostics::deserialize(d)?;
        let mut authority = None;
        let mut duplicate = false;
        notes.retain(|line| {
            let Some(&(kind, _)) = TOKENS.iter().find(|(_, token)| line == token) else { return true };
            duplicate |= authority.replace(kind).is_some();
            false
        });
        if duplicate { return Err(D::Error::custom("duplicate V29 read authority")); }
        Ok(Self { authority: authority.unwrap_or(ReadAuthority::Numeric), notes })
    }
}

#[derive(Debug)]
pub(crate) struct Notes<'a>(ReadAuthority, &'a [String]);
impl<'a> Notes<'a> {
    pub(crate) fn member(row: &'a ComponentSummary) -> Self { Self(row.authority(), row.diagnostics()) }
}
impl Notes<'_> {
    fn is_empty(&self) -> bool { self.0 == ReadAuthority::Numeric && self.1.is_empty() }
}
impl Serialize for Notes<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if self.1.iter().any(|line| TOKENS.iter().any(|(_, token)| line == token)) {
            return Err(serde::ser::Error::custom("reserved V29 read authority in diagnostic text"));
        }
        let token = TOKENS.iter().find(|(kind, _)| *kind == self.0).map(|&(_, token)| token);
        compact::diagnostics::encode(self.1.iter().map(String::as_str).chain(token), s)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Owned {
    entry: Pc,
    name: String,
    blocks: u32,
    ops: u32,
    #[serde(with = "compact::footprint")]
    direct_globals: GlobalFootprint,
    #[serde(with = "compact::footprint")]
    transitive_globals: GlobalFootprint,
    #[serde(default)]
    arithmetic_candidate: bool,
    #[serde(default)]
    return_range: Option<ReturnRange>,
    #[serde(default)]
    caller_ranges: Option<CallerRanges>,
    #[serde(default)]
    entry_coverage: Option<EntryCoverage>,
    #[serde(default)]
    entry_witness: Option<numeric::EntryWitness>,
    #[serde(default, with = "compact::observations")]
    call_observations: Vec<(u32,Pc,u16,Option<RegisterFact>)>,
    #[serde(default)]
    field_deps: Vec<FieldDep>,
    #[serde(default)]
    field_deps_truncated: bool,
    #[serde(default)]
    field_payload_incomplete: bool,
    #[serde(default)]
    fresh_stores: Vec<FreshStore>,
    #[serde(default)]
    receiver_stores: Vec<FreshStore>,
    #[serde(default)]
    returning_tails: Vec<(u32, Pc, Pc)>,
    #[serde(default)]
    callback_checks: Vec<ownership::CallbackCheck>,
    #[serde(default)]
    callback_actuals: Vec<ownership::Actual>,
    #[serde(default)]
    callback_bindings: Vec<ownership::Binding>,
    #[serde(default)]
    receiver_scopes: Vec<ReceiverScope>,
    #[serde(default)]
    publication_stores: Vec<ir_analysis::memory::Publication>,
    #[serde(default)]
    checked_uses: Vec<ownership::CheckedUses>,
    #[serde(default)]
    confined_loads: Vec<[u8; 32]>,
    #[serde(default)]
    installed_loads: Vec<[u8; 32]>,
    #[serde(default)]
    installed_return: Option<Box<InstalledProducer>>,
    #[serde(default)]
    installations: Vec<Installation>,
    #[serde(default)]
    installed_tables: Vec<DispatchTable>,
    #[serde(default)]
    installed_predecessors: Vec<(u32,u32)>,
    #[serde(default)]
    confined_return: Option<Box<ownership::ConfinedReturn>>,
    #[serde(default)]
    callback_stores: Vec<ownership::CallbackStore>,
    #[serde(default)]
    registry_checks: Vec<ownership::RegistryCheck>,
    #[serde(default)]
    registry_catalog: Option<Box<[u8; 32]>>,
    #[serde(default)]
    inputs: Vec<u16>,
    #[serde(default)]
    direct_inputs: Vec<u16>,
    #[serde(default)]
    direct_inputs_incomplete: bool,
    #[serde(default)]
    outputs: Vec<u16>,
    #[serde(default)]
    preserved: Vec<u16>,
    #[serde(default)]
    must_write_regs: Vec<u16>,
    #[serde(default, with = "ports")]
    input_types: BTreeMap<u16, PortType>,
    #[serde(default, with = "ports")]
    output_types: BTreeMap<u16, PortType>,
    #[serde(default)]
    machine_returns: u32,
    #[serde(default)]
    machine_return_sites: Vec<Pc>,
    #[serde(default, with = "compact::calls")]
    calls: Vec<CallEdge>,
    #[serde(default)]
    call_facts: trace::CallFacts,
    #[serde(default)]
    indirect_sites: Option<Vec<IndirectRecord>>,
    #[serde(default)]
    local_unresolved: bool,
    #[serde(default)]
    diagnostics: SourceAuthority,
    #[serde(default, with = "flow_loss")]
    flow_losses: Vec<FlowLoss>,
    #[serde(default)]
    failure: Option<String>,
    #[serde(default)]
    accesses: Vec<Access>,
    #[serde(default)]
    param_fields: Vec<ParamField>,
    #[serde(default)]
    param_fields_truncated: bool,
    #[serde(default)]
    method_slots: Vec<(u64, u16)>,
    #[serde(default)]
    method_slots_truncated: bool,
    #[serde(default, with = "compact::delegations")]
    delegated_accesses: Vec<DelegatedAccess>,
    #[serde(default)]
    unlisted: RelativePlaces,
    #[serde(default)]
    effects_mode: Option<LinkModeEffects>,
    #[serde(default)]
    delegation_truncated: bool,
    #[serde(default)]
    shapes: Vec<Shape>,
    #[serde(default)]
    indirect_analysis_limits: Vec<Pc>,
    #[serde(default)]
    linkage_stub: bool,
    #[serde(default)]
    receiver_stamps: Vec<ir_analysis::codeptr::flow::Stamp>,
    #[serde(default)]
    effects: EffectFlags,
    #[serde(default)]
    unknown_causes: UnknownCauses,
    #[serde(default)]
    unknown_sites: UnknownSites,
    #[serde(default)]
    caller_dead: Vec<u16>,
    #[serde(default)]
    unknown_callers: bool,
    #[serde(default)]
    returns: Vec<RegisterFact>,
    #[serde(default)]
    returns_mode: Option<bool>,
    #[serde(default)]
    caller_arguments: Vec<CallerArgument>,
    #[serde(default)]
    caller_arguments_incomplete: bool,
    #[serde(default)]
    unmodeled: bool,
    #[serde(default)]
    unmodeled_here: bool,
    #[serde(default)]
    mxcsr_guard_sites: u32,
    #[serde(default)]
    return_origins: Vec<ReturnOrigin>,
    #[serde(default)]
    regular_accesses: Vec<RegularAccess>,
    #[serde(default)]
    return_remainders: Vec<ReturnRemainder>,
    #[serde(default)]
    remainder_uses: Vec<RemainderUse>,
    #[serde(default)]
    out_writes: Vec<OutWrite>,
    #[serde(default)]
    linked_initializers: Vec<ir_analysis::effects::LinkedInitializer>,
    #[serde(default)]
    declared: bool,
    #[serde(default)]
    declared_here: bool,
    #[serde(default)]
    declared_callers: bool,
    #[serde(default)]
    proved_receipt: bool,
    #[serde(default)]
    proved_receipt_here: bool,
    #[serde(default)]
    proved_receipt_callers: bool,
    #[serde(default)]
    linked_library: bool,
    #[serde(default)]
    partial_types: bool,
    #[serde(default, with = "compact::data_refs")]
    data_refs: Vec<DataRef>,
    #[serde(default)]
    data_refs_truncated: bool,
    #[serde(default)]
    call_args_truncated: bool,
}

#[derive(Serialize)]
struct Borrowed<'a> {
    entry: &'a Pc,
    name: &'a String,
    blocks: &'a u32,
    ops: &'a u32,
    #[serde(with = "compact::footprint")]
    direct_globals: &'a GlobalFootprint,
    #[serde(with = "compact::footprint")]
    transitive_globals: &'a GlobalFootprint,
    #[serde(skip_serializing_if = "is_false")]
    arithmetic_candidate: &'a bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    return_range: &'a Option<ReturnRange>,
    #[serde(skip_serializing_if = "Option::is_none")]
    caller_ranges: &'a Option<CallerRanges>,
    #[serde(skip_serializing_if = "Option::is_none")]
    entry_coverage: &'a Option<EntryCoverage>,
    #[serde(skip_serializing_if = "Option::is_none")]
    entry_witness: &'a Option<numeric::EntryWitness>,
    #[serde(skip_serializing_if = "<[_]>::is_empty", with = "compact::observations")]
    call_observations: &'a [(u32,Pc,u16,Option<RegisterFact>)],
    #[serde(skip_serializing_if = "Vec::is_empty")]
    field_deps: &'a Vec<FieldDep>,
    #[serde(skip_serializing_if = "is_false")]
    field_deps_truncated: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    field_payload_incomplete: &'a bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    fresh_stores: &'a Vec<FreshStore>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    receiver_stores: &'a Vec<FreshStore>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    returning_tails: &'a Vec<(u32, Pc, Pc)>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    callback_checks: &'a Vec<ownership::CallbackCheck>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    callback_actuals: &'a Vec<ownership::Actual>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    callback_bindings: &'a Vec<ownership::Binding>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    receiver_scopes: &'a Vec<ReceiverScope>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    publication_stores: &'a Vec<ir_analysis::memory::Publication>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    checked_uses: &'a Vec<ownership::CheckedUses>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    confined_loads: &'a Vec<[u8; 32]>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    installed_loads: &'a Vec<[u8; 32]>,
    #[serde(skip_serializing_if = "Option::is_none")]
    installed_return: &'a Option<Box<InstalledProducer>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    installations: &'a Vec<Installation>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    installed_tables: &'a Vec<DispatchTable>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    installed_predecessors: &'a Vec<(u32,u32)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    confined_return: &'a Option<Box<ownership::ConfinedReturn>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    callback_stores: &'a Vec<ownership::CallbackStore>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    registry_checks: &'a Vec<ownership::RegistryCheck>,
    #[serde(skip_serializing_if = "Option::is_none")]
    registry_catalog: &'a Option<Box<[u8; 32]>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    inputs: &'a Vec<u16>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    direct_inputs: &'a Vec<u16>,
    #[serde(skip_serializing_if = "is_false")]
    direct_inputs_incomplete: &'a bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    outputs: &'a Vec<u16>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    preserved: &'a Vec<u16>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    must_write_regs: &'a Vec<u16>,
    #[serde(with = "ports", skip_serializing_if = "BTreeMap::is_empty")]
    input_types: &'a BTreeMap<u16, PortType>,
    #[serde(with = "ports", skip_serializing_if = "BTreeMap::is_empty")]
    output_types: &'a BTreeMap<u16, PortType>,
    #[serde(skip_serializing_if = "is_zero")]
    machine_returns: u32,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    machine_return_sites: &'a Vec<Pc>,
    #[serde(skip_serializing_if = "Vec::is_empty", with = "compact::calls")]
    calls: &'a Vec<CallEdge>,
    #[serde(skip_serializing_if = "trace::CallFacts::is_empty")]
    call_facts: &'a trace::CallFacts,
    #[serde(skip_serializing_if = "Option::is_none")]
    indirect_sites: &'a Option<Vec<IndirectRecord>>,
    #[serde(skip_serializing_if = "is_false")]
    local_unresolved: &'a bool,
    #[serde(skip_serializing_if = "Notes::is_empty")]
    diagnostics: Notes<'a>,
    #[serde(skip_serializing_if = "Vec::is_empty", with = "flow_loss")]
    flow_losses: &'a Vec<FlowLoss>,
    #[serde(skip_serializing_if = "Option::is_none")]
    failure: Option<&'a str>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    accesses: &'a Vec<Access>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    param_fields: &'a Vec<ParamField>,
    #[serde(skip_serializing_if = "is_false")]
    param_fields_truncated: &'a bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    method_slots: &'a Vec<(u64, u16)>,
    #[serde(skip_serializing_if = "is_false")]
    method_slots_truncated: &'a bool,
    #[serde(skip_serializing_if = "Vec::is_empty", with = "compact::delegations")]
    delegated_accesses: &'a Vec<DelegatedAccess>,
    #[serde(skip_serializing_if = "RelativePlaces::is_empty")]
    unlisted: &'a RelativePlaces,
    #[serde(skip_serializing_if = "Option::is_none")]
    effects_mode: &'a Option<LinkModeEffects>,
    #[serde(skip_serializing_if = "is_false")]
    delegation_truncated: &'a bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    shapes: &'a Vec<Shape>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    indirect_analysis_limits: &'a Vec<Pc>,
    #[serde(skip_serializing_if = "is_false")]
    linkage_stub: &'a bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    receiver_stamps: &'a Vec<ir_analysis::codeptr::flow::Stamp>,
    #[serde(skip_serializing_if = "EffectFlags::is_empty")]
    effects: &'a EffectFlags,
    #[serde(skip_serializing_if = "UnknownCauses::is_empty")]
    unknown_causes: &'a UnknownCauses,
    #[serde(skip_serializing_if = "UnknownSites::is_empty")]
    unknown_sites: &'a UnknownSites,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    caller_dead: &'a Vec<u16>,
    #[serde(skip_serializing_if = "is_false")]
    unknown_callers: &'a bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    returns: &'a Vec<RegisterFact>,
    #[serde(skip_serializing_if = "Option::is_none")]
    returns_mode: &'a Option<bool>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    caller_arguments: &'a Vec<CallerArgument>,
    #[serde(skip_serializing_if = "is_false")]
    caller_arguments_incomplete: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    unmodeled: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    unmodeled_here: &'a bool,
    #[serde(skip_serializing_if = "is_zero")]
    mxcsr_guard_sites: u32,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    return_origins: &'a Vec<ReturnOrigin>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    regular_accesses: &'a Vec<RegularAccess>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    return_remainders: &'a Vec<ReturnRemainder>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    remainder_uses: &'a Vec<RemainderUse>,
    #[serde(skip_serializing_if = "<[_]>::is_empty")]
    out_writes: &'a [OutWrite],
    #[serde(skip_serializing_if = "Vec::is_empty")]
    linked_initializers: &'a Vec<ir_analysis::effects::LinkedInitializer>,
    #[serde(skip_serializing_if = "is_false")]
    declared: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    declared_here: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    declared_callers: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    proved_receipt: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    proved_receipt_here: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    proved_receipt_callers: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    linked_library: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    partial_types: &'a bool,
    #[serde(skip_serializing_if = "Vec::is_empty", with = "compact::data_refs")]
    data_refs: &'a Vec<DataRef>,
    #[serde(skip_serializing_if = "is_false")]
    data_refs_truncated: &'a bool,
    #[serde(skip_serializing_if = "is_false")]
    call_args_truncated: &'a bool,
}

impl<'a> Borrowed<'a> {
    fn new(row: &'a ComponentSummary, joined: &'a JoinedEvidence, calls: &'a trace::CallFacts, notes: &'a [String]) -> Self {
        let (machine, local, transfers) = (row.machine(), row.local(), row.transfers());
        Self {
            entry: &row.entry,
            name: &row.name,
            blocks: &row.blocks,
            ops: &row.ops,
            direct_globals: &joined.direct_globals,
            transitive_globals: &joined.transitive_globals,
            arithmetic_candidate: &local.arithmetic_candidate,
            return_range: &transfers.return_range,
            caller_ranges: &joined.caller_ranges,
            entry_coverage: &joined.entry_coverage,
            entry_witness: &joined.entry_witness,
            call_observations: row.call_observations(),
            field_deps: &local.field_deps,
            field_deps_truncated: &local.field_deps_truncated,
            field_payload_incomplete: &local.field_payload_incomplete,
            fresh_stores: &joined.fresh_stores,
            receiver_stores: &joined.receiver_stores,
            returning_tails: &joined.returning_tails,
            callback_checks: &joined.callback_checks,
            callback_actuals: &joined.callback_actuals,
            callback_bindings: &joined.callback_bindings,
            receiver_scopes: &joined.receiver_scopes,
            publication_stores: &joined.publication_stores,
            checked_uses: &joined.checked_uses,
            confined_loads: &joined.confined_loads,
            installed_loads: &joined.installed_loads,
            installed_return: &joined.installed_return,
            installations: &joined.installations,
            installed_tables: &joined.installed_tables,
            installed_predecessors: &joined.installed_predecessors,
            confined_return: &joined.confined_return,
            callback_stores: &joined.callback_stores,
            registry_checks: &joined.registry_checks,
            registry_catalog: &joined.registry_catalog,
            inputs: &local.inputs,
            direct_inputs: &local.direct_inputs,
            direct_inputs_incomplete: &local.direct_inputs_incomplete,
            outputs: &local.outputs,
            preserved: &transfers.preserved,
            must_write_regs: &transfers.must_write_regs,
            input_types: &local.input_types,
            output_types: &local.output_types,
            machine_returns: local.machine_returns,
            machine_return_sites: &local.machine_return_sites,
            calls: &joined.calls,
            call_facts: calls,
            indirect_sites: &joined.indirect_sites,
            local_unresolved: &machine.local_unresolved,
            diagnostics: Notes(row.authority(), notes),
            flow_losses: &joined.flow_losses,
            failure: row.failure(),
            accesses: &local.accesses,
            param_fields: &local.param_fields,
            param_fields_truncated: &local.param_fields_truncated,
            method_slots: &joined.method_slots,
            method_slots_truncated: &joined.method_slots_truncated,
            delegated_accesses: &local.delegated_accesses,
            unlisted: &local.unlisted,
            effects_mode: &local.effects_mode,
            delegation_truncated: &row.delegation_truncated,
            shapes: &local.shapes,
            indirect_analysis_limits: &machine.indirect_analysis_limits,
            linkage_stub: &machine.linkage_stub,
            receiver_stamps: &joined.receiver_stamps,
            effects: &machine.effects,
            unknown_causes: &local.unknown_causes,
            unknown_sites: &local.unknown_sites,
            caller_dead: &joined.caller_dead,
            unknown_callers: &joined.unknown_callers,
            returns: &transfers.returns,
            returns_mode: &transfers.returns_mode,
            caller_arguments: &joined.caller_arguments,
            caller_arguments_incomplete: &joined.caller_arguments_incomplete,
            unmodeled: &local.unmodeled,
            unmodeled_here: &local.unmodeled_here,
            mxcsr_guard_sites: local.mxcsr_guard_sites,
            return_origins: &transfers.return_origins,
            regular_accesses: &local.regular_accesses,
            return_remainders: &transfers.return_remainders,
            remainder_uses: &transfers.remainder_uses,
            out_writes: row.out_writes(),
            linked_initializers: &local.linked_initializers,
            declared: &machine.declared,
            declared_here: &joined.declared_here,
            declared_callers: &joined.declared_callers,
            proved_receipt: &local.proved_receipt,
            proved_receipt_here: &joined.proved_receipt_here,
            proved_receipt_callers: &joined.proved_receipt_callers,
            linked_library: &local.linked_library,
            partial_types: &local.partial_types,
            data_refs: &local.data_refs,
            data_refs_truncated: &local.data_refs_truncated,
            call_args_truncated: &local.call_args_truncated,
        }
    }
}

impl Owned {
    fn split(self) -> Result<(ComponentSummary, JoinedEvidence, Vec<String>), String> {
        let Self {
            entry, name, blocks, ops, direct_globals, transitive_globals, arithmetic_candidate, return_range,
            caller_ranges, entry_coverage, entry_witness, call_observations, field_deps, field_deps_truncated,
            field_payload_incomplete, fresh_stores, receiver_stores, returning_tails, callback_checks,
            callback_actuals, callback_bindings, receiver_scopes, publication_stores, checked_uses, confined_loads,
            installed_loads, installed_return, installations, installed_tables, installed_predecessors,
            confined_return, callback_stores, registry_checks, registry_catalog, inputs, direct_inputs,
            direct_inputs_incomplete, outputs, preserved, must_write_regs, input_types, output_types,
            machine_returns, machine_return_sites, calls, call_facts, indirect_sites, local_unresolved,
            diagnostics, flow_losses, failure, accesses, param_fields, param_fields_truncated, method_slots,
            method_slots_truncated, delegated_accesses, unlisted, effects_mode, delegation_truncated, shapes,
            indirect_analysis_limits, linkage_stub, receiver_stamps, effects, unknown_causes, unknown_sites,
            caller_dead, unknown_callers, returns, returns_mode, caller_arguments, caller_arguments_incomplete,
            unmodeled, unmodeled_here, mxcsr_guard_sites, return_origins, regular_accesses, return_remainders,
            remainder_uses, out_writes, linked_initializers, declared, declared_here, declared_callers,
            proved_receipt, proved_receipt_here, proved_receipt_callers, linked_library, partial_types, data_refs,
            data_refs_truncated, call_args_truncated,
        } = self;
        let identity = FunctionIdentity { entry, name, blocks, ops };
        let machine = RetainedMachineEvidence { effects, linkage_stub, local_unresolved, indirect_analysis_limits, declared };
        let local = LocalFacts {
            arithmetic_candidate, field_deps, field_deps_truncated, field_payload_incomplete, inputs,
            direct_inputs, direct_inputs_incomplete, outputs, input_types, output_types, machine_returns,
            machine_return_sites, accesses, param_fields, param_fields_truncated, delegated_accesses, unlisted,
            effects_mode, shapes, unknown_causes, unknown_sites, unmodeled, unmodeled_here, mxcsr_guard_sites,
            regular_accesses, linked_initializers, proved_receipt, linked_library, partial_types, data_refs,
            data_refs_truncated, call_args_truncated,
        };
        let transfers = Transfers {
            return_range, preserved, must_write_regs, returns, returns_mode, return_origins, return_remainders,
            remainder_uses,
        };
        let joined = JoinedEvidence {
            direct_globals, transitive_globals, caller_ranges, entry_coverage, entry_witness, fresh_stores,
            receiver_stores, returning_tails, callback_checks, callback_actuals, callback_bindings,
            receiver_scopes, publication_stores, checked_uses, confined_loads, installed_loads, installed_return,
            installations, installed_tables, installed_predecessors, confined_return, callback_stores,
            registry_checks, registry_catalog, calls, indirect_sites, flow_losses, method_slots,
            method_slots_truncated, receiver_stamps, caller_dead, unknown_callers, caller_arguments,
            caller_arguments_incomplete, declared_here, declared_callers, proved_receipt_here,
            proved_receipt_callers,
        };
        let sites = SiteFacts { calls: call_facts, observations: call_observations };
        let SourceAuthority { authority, notes } = diagnostics;
        let component = if let Some(error) = failure {
            if local.partial_types { return Err(format!("failed function {entry} cannot have partial types")); }
            if local.call_args_truncated { return Err(format!("invalid call-site argument truncation in {entry}")); }
            if local.data_refs_truncated || !local.data_refs.is_empty() { return Err(format!("invalid exact data references in {entry}")); }
            if local != LocalFacts::default() || sites != SiteFacts::default() || transfers != Transfers::default()
                || !out_writes.is_empty() || delegation_truncated {
                return Err(format!("a failed function certifies none at {entry}"));
            }
            if !machine.local_unresolved || !machine.effects.unknown_call || !machine.effects.unknown_read
                || !machine.effects.unknown_write || !machine.effects.host_observer || machine.effects.arch_host_observer {
                return Err(format!("failed function {entry} lacks conservative unknown effects"));
            }
            failed_member(identity, authority, machine, ComponentNotes::default(), error)
        } else {
            ComponentSummary::success(Analysis { identity, machine, local, sites, transfers, out_writes,
                delegation_truncated, notes: ComponentNotes::default() }, authority)?
        };
        Ok((component, joined, notes))
    }
}

impl Serialize for PublishedSummary {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        Borrowed::new(&self.component, self.joined(), self.call_facts(), self.diagnostics()).serialize(s)
    }
}
impl<'de> Deserialize<'de> for PublishedSummary {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let (component, joined, notes) = Owned::deserialize(d)?.split().map_err(D::Error::custom)?;
        component.validate_static_only(&joined, joined.calls.iter()).map_err(D::Error::custom)?;
        Ok(Self { component: Arc::new(component), joined: JoinedFacts { evidence: joined, projected: None },
            notes: PublicationNotes(notes) })
    }
}

#[derive(Debug)]
pub(crate) struct WireComponentRef<'a>(pub(crate) &'a ComponentSummary);

impl Serialize for WireComponentRef<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let empty = JoinedEvidence { unknown_callers: true, ..JoinedEvidence::default() };
        Borrowed::new(self.0, &empty, self.0.call_facts(), self.0.diagnostics()).serialize(s)
    }
}

#[derive(Debug)]
pub(crate) struct WireComponent(pub(crate) ComponentSummary);

impl<'de> Deserialize<'de> for WireComponent {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let (mut row, joined, notes) = Owned::deserialize(d)?.split().map_err(D::Error::custom)?;
        if joined != (JoinedEvidence { unknown_callers: true, ..JoinedEvidence::default() }) {
            return Err(D::Error::custom("post-join fields in component"));
        }
        row.notes = ComponentNotes(notes);
        Ok(Self(row))
    }
}

pub(crate) fn serialize_component<S: Serializer>(row: &ComponentSummary, s: S) -> Result<S::Ok, S::Error> {
    WireComponentRef(row).serialize(s)
}

pub(crate) fn deserialize_component<'de, D: Deserializer<'de>>(d: D) -> Result<ComponentSummary, D::Error> {
    WireComponent::deserialize(d).map(|w| w.0)
}

impl ComponentSummary {
    pub(crate) fn shares_payload(&self, row: &PublishedSummary) -> bool {
        self.entry == row.entry && self.blocks == row.blocks && self.ops == row.ops && self.result == row.component.result
            && self.delegation_truncated == row.component.delegation_truncated && row.joined.projected.is_none()
    }
}

impl SourceAuthority {
    /// A shared V29 payload still has a separate member name, authority and
    /// local notes. The enclosing SCC verifies its digest after expansion.
    pub(crate) fn decode_shared(self, name: String, shared: &PublishedSummary) -> Result<ComponentSummary, String> {
        if self.authority != shared.authority() { return Err("inconsistent shared member authority".into()); }
        let mut local = (*shared.component).clone();
        local.identity.name = name;
        local.notes = ComponentNotes(self.notes);
        Ok(local)
    }
}
