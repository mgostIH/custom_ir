//! V31. Only the checked conversions below can construct a component from
//! archive data. The same product is embedded in function and replay rows.
use super::*;
use serde::{Deserializer, Serializer, de::Error};

// Remote derives keep the compact codecs private without duplicating the
// borrowed and owned field lists or exposing Deserialize on domain products.
#[derive(Serialize, Deserialize)]
#[serde(remote = "RetainedMachineEvidence", deny_unknown_fields)]
struct Machine {
    #[serde(default, skip_serializing_if = "is_false")]
    local_unresolved: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    discovery_unsupported: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    indirect_analysis_limits: Vec<Pc>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    local_blockers: Vec<String>,
    #[serde(default, skip_serializing_if = "is_false")]
    linkage_stub: bool,
    #[serde(default, skip_serializing_if = "EffectFlags::is_empty")]
    effects: EffectFlags,
    #[serde(default, skip_serializing_if = "is_false")]
    declared: bool,
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "LocalFacts", deny_unknown_fields)]
struct Local {
    #[serde(default, skip_serializing_if = "is_false")]
    arithmetic_candidate: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    field_deps: Vec<FieldDep>,
    #[serde(default, skip_serializing_if = "is_false")]
    field_deps_truncated: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    field_payload_incomplete: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    inputs: Vec<u16>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    direct_inputs: Vec<u16>,
    #[serde(default, skip_serializing_if = "is_false")]
    direct_inputs_incomplete: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    outputs: Vec<u16>,
    #[serde(default, with = "ports", skip_serializing_if = "BTreeMap::is_empty")]
    input_types: BTreeMap<u16, PortType>,
    #[serde(default, with = "ports", skip_serializing_if = "BTreeMap::is_empty")]
    output_types: BTreeMap<u16, PortType>,
    #[serde(default, skip_serializing_if = "is_zero")]
    machine_returns: u32,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    machine_return_sites: Vec<Pc>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    accesses: Vec<Access>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    param_fields: Vec<ParamField>,
    #[serde(default, skip_serializing_if = "is_false")]
    param_fields_truncated: bool,
    #[serde(default, with = "compact::delegations", skip_serializing_if = "Vec::is_empty")]
    delegated_accesses: Vec<DelegatedAccess>,
    #[serde(default, skip_serializing_if = "RelativePlaces::is_empty")]
    unlisted: RelativePlaces,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    effects_mode: Option<LinkModeEffects>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    shapes: Vec<Shape>,
    #[serde(default, skip_serializing_if = "UnknownCauses::is_empty")]
    unknown_causes: UnknownCauses,
    #[serde(default, skip_serializing_if = "UnknownSites::is_empty")]
    unknown_sites: UnknownSites,
    #[serde(default, skip_serializing_if = "is_false")]
    unmodeled: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    unmodeled_here: bool,
    #[serde(default, skip_serializing_if = "is_zero")]
    mxcsr_guard_sites: u32,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    regular_accesses: Vec<RegularAccess>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    linked_initializers: Vec<ir_analysis::effects::LinkedInitializer>,
    #[serde(default, skip_serializing_if = "is_false")]
    proved_receipt: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    linked_library: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    partial_types: bool,
    #[serde(default, with = "compact::data_refs", skip_serializing_if = "Vec::is_empty")]
    data_refs: Vec<DataRef>,
    #[serde(default, skip_serializing_if = "is_false")]
    data_refs_truncated: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    call_args_truncated: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    return_encodings: Vec<ReturnSiteRecord>,
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "Transfers", deny_unknown_fields)]
struct Transfer {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    return_range: Option<ReturnRange>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    preserved: Vec<u16>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    must_write_regs: Vec<u16>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    returns: Vec<RegisterFact>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    returns_mode: Option<bool>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    return_origins: Vec<ReturnOrigin>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    return_remainders: Vec<ReturnRemainder>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    remainder_uses: Vec<RemainderUse>,
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "JoinedEvidence", deny_unknown_fields)]
struct Joined {
    #[serde(with = "compact::footprint")]
    direct_globals: GlobalFootprint,
    #[serde(with = "compact::footprint")]
    transitive_globals: GlobalFootprint,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    caller_ranges: Option<CallerRanges>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    entry_coverage: Option<EntryCoverage>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    entry_witness: Option<numeric::EntryWitness>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    fresh_stores: Vec<FreshStore>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    receiver_stores: Vec<FreshStore>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    secondary_tables: Vec<DispatchTable>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    returning_tails: Vec<(u32, Pc, Pc)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    callback_checks: Vec<ownership::CallbackCheck>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    callback_actuals: Vec<ownership::Actual>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    callback_bindings: Vec<ownership::Binding>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    receiver_scopes: Vec<ReceiverScope>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    publication_stores: Vec<ir_analysis::memory::Publication>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    checked_uses: Vec<ownership::CheckedUses>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    confined_loads: Vec<[u8; 32]>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    installed_loads: Vec<[u8; 32]>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    installed_return: Option<Box<InstalledProducer>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    installations: Vec<Installation>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    installed_tables: Vec<DispatchTable>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    installed_predecessors: Vec<(u32,u32)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    captured_reads: Vec<CapturedRead>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    confined_return: Option<Box<ownership::ConfinedReturn>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    callback_stores: Vec<ownership::CallbackStore>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    registry_checks: Vec<ownership::RegistryCheck>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    registry_catalog: Option<Box<[u8; 32]>>,
    #[serde(default, with = "compact::calls", skip_serializing_if = "Vec::is_empty")]
    calls: Vec<CallEdge>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    indirect_sites: Option<Vec<IndirectRecord>>,
    #[serde(default, with = "flow_loss", skip_serializing_if = "Vec::is_empty")]
    flow_losses: Vec<FlowLoss>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    method_slots: Vec<(u64, u16)>,
    #[serde(default, skip_serializing_if = "is_false")]
    method_slots_truncated: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    receiver_stamps: Vec<ir_analysis::codeptr::flow::Stamp>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    caller_dead: Vec<u16>,
    #[serde(default, skip_serializing_if = "is_false")]
    unknown_callers: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    caller_arguments: Vec<CallerArgument>,
    #[serde(default, skip_serializing_if = "is_false")]
    caller_arguments_incomplete: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    declared_here: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    declared_callers: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    proved_receipt_here: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    proved_receipt_callers: bool,
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "SiteFacts", deny_unknown_fields)]
struct Sites {
    #[serde(default, skip_serializing_if = "trace::CallFacts::is_empty")]
    calls: trace::CallFacts,
    #[serde(default, with = "compact::observations", skip_serializing_if = "Vec::is_empty")]
    observations: Vec<(u32, Pc, u16, Option<RegisterFact>)>,
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "Body", deny_unknown_fields)]
struct BodyWire {
    #[serde(with = "Machine")]
    machine: RetainedMachineEvidence,
    #[serde(with = "Local")]
    local: LocalFacts,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum ResultRef<'a> {
    Complete {
        #[serde(with = "BodyWire")] body: &'a Body,
        #[serde(with = "Sites")] sites: &'a SiteFacts,
        #[serde(with = "Transfer")] transfers: &'a Transfers,
        #[serde(skip_serializing_if = "<[_]>::is_empty")] out_writes: &'a [OutWrite],
    },
    Opaque {
        #[serde(with = "BodyWire")] body: &'a Body,
        #[serde(with = "Sites")] sites: &'a SiteFacts,
        #[serde(with = "Transfer")] transfers: &'a Transfers,
    },
    BoundDispatch { #[serde(with = "BodyWire")] body: &'a Body, #[serde(with = "Sites")] sites: &'a SiteFacts },
    UnboundStatic { #[serde(with = "BodyWire")] body: &'a Body, #[serde(with = "Sites")] sites: &'a SiteFacts },
    Failed { failure: &'a str, #[serde(with = "Machine")] retained: &'a RetainedMachineEvidence },
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum ResultOwned {
    Complete {
        #[serde(with = "BodyWire")] body: Body,
        #[serde(with = "Sites")] sites: SiteFacts,
        #[serde(with = "Transfer")] transfers: Transfers,
        #[serde(default)] out_writes: Vec<OutWrite>,
    },
    Opaque {
        #[serde(with = "BodyWire")] body: Body,
        #[serde(with = "Sites")] sites: SiteFacts,
        #[serde(with = "Transfer")] transfers: Transfers,
    },
    BoundDispatch { #[serde(with = "BodyWire")] body: Body, #[serde(with = "Sites")] sites: SiteFacts },
    UnboundStatic { #[serde(with = "BodyWire")] body: Body, #[serde(with = "Sites")] sites: SiteFacts },
    Failed { failure: String, #[serde(with = "Machine")] retained: RetainedMachineEvidence },
}

#[derive(Serialize)]
struct ComponentRef<'a> {
    read_authority: ReadAuthority,
    result: ResultRef<'a>,
    #[serde(with = "compact::diagnostics")]
    diagnostics: &'a [String],
    delegation_truncated: bool,
}

impl<'a> From<&'a ComponentSummary> for ComponentRef<'a> {
    fn from(row: &'a ComponentSummary) -> Self {
        let result = match &row.result {
            ComponentResult::Complete(f) => ResultRef::Complete { body: &f.body, sites: &f.sites,
                transfers: &f.transfers, out_writes: &f.out_writes },
            ComponentResult::Opaque(f) => ResultRef::Opaque { body: &f.body, sites: &f.sites, transfers: &f.transfers },
            ComponentResult::BoundDispatch(f) => ResultRef::BoundDispatch { body: &f.body, sites: &f.sites.0 },
            ComponentResult::UnboundStatic(f) => ResultRef::UnboundStatic { body: &f.body, sites: &f.sites.0 },
            ComponentResult::Failed(f) => ResultRef::Failed { failure: &f.failure.0, retained: &f.retained },
        };
        Self { read_authority: row.authority(), result, diagnostics: row.diagnostics(), delegation_truncated: row.delegation_truncated }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ComponentOwned {
    read_authority: ReadAuthority,
    result: ResultOwned,
    #[serde(with = "compact::diagnostics")]
    diagnostics: Vec<String>,
    delegation_truncated: bool,
}

impl ComponentOwned {
    fn finish(self, identity: FunctionIdentity) -> Result<ComponentSummary, String> {
        let Self { read_authority, result, diagnostics, delegation_truncated } = self;
        let notes = ComponentNotes(diagnostics);
        let entry = identity.entry;
        let (expected, Body { machine, local }, sites, transfers, out_writes) = match result {
            ResultOwned::Complete { body, sites, transfers, out_writes } =>
                (ReadAuthority::Numeric, body, sites, transfers, out_writes),
            ResultOwned::Opaque { body, sites, transfers } =>
                (ReadAuthority::OpaqueStaticCalls, body, sites, transfers, Vec::new()),
            ResultOwned::BoundDispatch { body, sites } =>
                (ReadAuthority::BoundDispatchOnly, body, sites, Transfers::default(), Vec::new()),
            ResultOwned::UnboundStatic { body, sites } =>
                (ReadAuthority::UnboundStaticOnly, body, sites, Transfers::default(), Vec::new()),
            ResultOwned::Failed { failure, retained } => {
                if delegation_truncated { return Err(format!("failed function {entry} cannot truncate delegations")); }
                let effects = &retained.effects;
                if !retained.local_unresolved || !effects.unknown_call || !effects.unknown_read
                    || !effects.unknown_write || !effects.host_observer || effects.arch_host_observer {
                    return Err(format!("failed function {entry} lacks conservative unknown effects"));
                }
                return Ok(failed_member(identity, read_authority, retained, notes, failure));
            }
        };
        if read_authority != expected { return Err(format!("read_authority disagrees with component result at {entry}")); }
        ComponentSummary::success(Analysis { identity, machine, local, sites, transfers, out_writes, notes, delegation_truncated }, read_authority)
    }
}

#[derive(Serialize)]
struct PublicationRef<'a> {
    entry: Pc,
    name: &'a str,
    blocks: u32,
    ops: u32,
    component: ComponentRef<'a>,
    #[serde(with = "Joined")]
    joined: &'a JoinedEvidence,
    #[serde(with = "compact::diagnostics")]
    publication_diagnostics: &'a [String],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Publication {
    entry: Pc,
    name: String,
    blocks: u32,
    ops: u32,
    component: ComponentOwned,
    #[serde(with = "Joined")]
    joined: JoinedEvidence,
    #[serde(with = "compact::diagnostics")]
    publication_diagnostics: Vec<String>,
}

impl Serialize for PublishedSummary {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        PublicationRef { entry: self.entry, name: &self.name, blocks: self.blocks, ops: self.ops,
            component: self.component().into(), joined: self.joined(), publication_diagnostics: self.diagnostics() }.serialize(s)
    }
}

impl<'de> Deserialize<'de> for PublishedSummary {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let Publication { entry, name, blocks, ops, component, joined, publication_diagnostics } = Publication::deserialize(d)?;
        let component = component.finish(FunctionIdentity { entry, name, blocks, ops }).map_err(D::Error::custom)?;
        component.validate_static_only(&joined, joined.calls.iter()).map_err(D::Error::custom)?;
        let projected = component.call_facts().project(joined.indirect_sites.as_deref().unwrap_or_default(), &joined.calls);
        Ok(Self { component: Arc::new(component), joined: JoinedFacts { evidence: joined, projected },
            notes: PublicationNotes(publication_diagnostics) })
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Member<N, C> { entry: Pc, name: N, blocks: u32, ops: u32, component: C }

#[derive(Debug)]
pub(crate) struct WireComponentRef<'a>(pub(crate) &'a ComponentSummary);

impl Serialize for WireComponentRef<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let row = self.0;
        Member { entry: row.entry, name: &row.name, blocks: row.blocks, ops: row.ops, component: ComponentRef::from(row) }.serialize(s)
    }
}

#[derive(Debug)]
pub(crate) struct WireComponent(pub(crate) ComponentSummary);

impl<'de> Deserialize<'de> for WireComponent {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let Member { entry, name, blocks, ops, component } = Member::<String, ComponentOwned>::deserialize(d)?;
        component.finish(FunctionIdentity { entry, name, blocks, ops }).map(Self).map_err(D::Error::custom)
    }
}

pub(crate) fn serialize_component<S: Serializer>(row: &ComponentSummary, s: S) -> Result<S::Ok, S::Error> {
    WireComponentRef(row).serialize(s)
}

pub(crate) fn deserialize_component<'de, D: Deserializer<'de>>(d: D) -> Result<ComponentSummary, D::Error> {
    WireComponent::deserialize(d).map(|w| w.0)
}
