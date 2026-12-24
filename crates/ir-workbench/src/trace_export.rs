//! Export the evidence fields supported by the frozen ir-trace v2 schema.
//! Epochs, probe IDs, hit register values, write bytes, and stops have no v2
//! fields; keep the original events in an EventJournal for lossless evidence.
//! Watch hits (including their post-trap locations) are not precise accesses.
//! External destinations are not image edges and are omitted, never rebased.
//! External vptr evidence requires a companion sample at the same occurrence.
//! V2 cannot faithfully carry MIPS snapshot context; the exporter rejects them.

use std::{collections::{BTreeMap, BTreeSet}, fmt::Write};

use ir_core::ast::{Bits, RegId};
use ir_index::trace::{EdgeKind, Trace};
use serde::Serialize;

use arch_common::MachineTarget;
use ir_protocol::{AddrSpan, CodeGeneration, Completeness, Coord, EventPayload, EvidenceLevel, ImageContract, MemoryOp, ObservedVptr, Recording, RuntimeError, RuntimeEvent, TargetAddr, TraceLoss, TransferKind};

/// Counts and branch-lineage disclosure for a successful IR trace v2 projection.
/// Several events can be represented by a single count-bearing record; unsupported
/// fields on a represented event are not counted as dropped events.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TraceProjectionReport {
    pub input_events: usize,
    pub projected_records: usize,
    /// Events omitted entirely, including duplicate observations of one occurrence.
    pub dropped_events: usize,
    /// Distinct branches present in the source journal (1 for flat recordings).
    pub branch_count: usize,
    /// True when multiple branches were flattened into a single v2 document without branch selection.
    pub branches_flattened: bool,
    /// Explicit branch selected for projection, when using [`to_ir_trace_v2_branch_with_report`].
    pub selected_branch: Option<ir_runtime::journal::BranchId>,
}

#[derive(Serialize)]
struct Document {
    trace_version: u32,
    truncated: bool,
    image_sha1: String,
    module_base: u64,
    arch: &'static str,
    records: Vec<Record>,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Edge {
    src_rva: u64,
    dst_rva: u64,
    edge_kind: EdgeKind,
    src_context: u32,
    dst_context: u32,
    vptr_rva: Option<u64>,
    vptr_offset: Option<i64>,
    owner_rva: Option<u64>,
    owner_context: Option<u32>,
}

#[derive(Serialize)]
struct Memory { addr: u64, bytes_hex: String, writable: bool }

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Record {
    Edge { #[serde(flatten)] edge: Edge, count: u64 },
    Hit { rva: u64, count: u64, context: u32 },
    Snapshot { id: String, entry_rva: u64, regs: BTreeMap<&'static str, String>, memory: Vec<Memory>, note: Option<String> },
    CallSample { site_rva: u64, callee_rva: u64, regs: BTreeMap<&'static str, u64>, return_reg: Option<u64>, site_context: u32, callee_context: u32, owner_rva: Option<u64>, owner_context: Option<u32> },
    MemRange { pc_rva: u64, min_addr: u64, max_addr: u64, write: bool, context: u32 },
    VptrSample { site_rva: u64, receiver_addr: u64, vptr_rva: Option<u64>, vptr_value: Option<u64>, site_context: u32, vptr_offset: Option<i64>, vptr_at_load: bool, owner_rva: Option<u64>, owner_context: Option<u32> },
}

fn hex(bytes: impl IntoIterator<Item = u8>, capacity: usize) -> String {
    let mut result = String::with_capacity(capacity);
    for b in bytes { write!(result, "{b:02x}").expect("writing to String"); }
    result
}

fn reg_hex(value: &Bits) -> String {
    if let Some(value) = value.as_biguint() { format!("0x{value:x}") } else { format!("0x{:x}", value.low_u64()) }
}

fn named<V, R>(arch: MachineTarget, regs: &BTreeMap<RegId, V>, encode: impl Fn(&V) -> R) -> Result<BTreeMap<&'static str, R>, RuntimeError> {
    regs.iter().map(|(&reg, value)| {
        let name = arch.bank().name(reg).ok_or(RuntimeError::UnknownRegister(reg))?;
        Ok((name, encode(value)))
    }).collect()
}

fn serialize<'a>(
    contract: &ImageContract,
    events: impl Iterator<Item = (ir_runtime::journal::BranchId, u64, &'a RuntimeEvent)> + Clone,
    completeness: Completeness,
    branch_count: usize,
    selected_branch: Option<ir_runtime::journal::BranchId>,
) -> Result<(String, TraceProjectionReport), RuntimeError> {
    contract.placement.validate()?;
    let rva = |addr| contract.placement.module_rva(addr).ok_or(RuntimeError::InvalidAddress(addr));
    let owner_fields = |owner: Option<Coord>| -> Result<_, RuntimeError> { Ok((owner.map(|o| rva(o.addr)).transpose()?, owner.map(|o| o.context))) };
    let mut records = Vec::new();
    let mut represented_events = 0;
    let mut contributing_branches = BTreeSet::new();
    let mut occurrences = BTreeSet::new();
    let mut edges = BTreeMap::<Edge, u64>::new();
    let mut hits = BTreeSet::new();
    let samples: BTreeSet<_> = events.clone().filter_map(|(_, occurrence, event)| {
        if let EventPayload::VptrSample { site, vptr: ObservedVptr::External(raw), vptr_offset, owner, .. } = event.payload {
            Some((occurrence, site, raw, vptr_offset, owner))
        } else { None }
    }).collect();
    let mut input_events = 0;
    for (branch, occurrence, event) in events {
        input_events += 1;
        let record = match &event.payload {
            EventPayload::Hit { coord, .. } => {
                if !hits.insert((occurrence, *coord)) { continue; }
                Record::Hit { rva: rva(coord.addr)?, count: 1, context: coord.context }
            }
            EventPayload::Transfer { src, dst, kind, vptr, vptr_offset, owner } => {
                if let Some(ObservedVptr::External(raw)) = *vptr
                    && !samples.contains(&(occurrence, *src, raw, *vptr_offset, *owner))
                {
                    return Err(RuntimeError::UnexportableEvent { epoch: event.epoch, reason: TraceLoss::ExternalVptrWithoutSample });
                }
                let TargetAddr::Module(dst) = dst else { continue; };
                let (owner_rva, owner_context) = owner_fields(*owner)?;
                let vptr_rva = match vptr { Some(ObservedVptr::Module(addr)) => Some(rva(*addr)?), Some(ObservedVptr::External(_)) | None => None };
                let edge = Edge { src_rva: rva(src.addr)?, dst_rva: rva(dst.addr)?, edge_kind: match kind {
                    TransferKind::DirectCall => EdgeKind::DirectCall,
                    TransferKind::IndirectCall => EdgeKind::IndirectCall,
                    TransferKind::IndirectJump => EdgeKind::IndirectJump,
                }, src_context: src.context, dst_context: dst.context, vptr_rva, vptr_offset: vptr_offset.filter(|_| vptr_rva.is_some()), owner_rva, owner_context };
                if occurrences.insert((occurrence, edge)) {
                    let count = edges.entry(edge).or_default();
                    *count = count.checked_add(1).ok_or_else(|| RuntimeError::Trace("edge count overflow".into()))?;
                    represented_events += 1;
                    contributing_branches.insert(branch);
                }
                continue;
            }
            EventPayload::CallSample { site, callee, regs, return_reg, owner } => {
                let TargetAddr::Module(callee) = callee else { continue; };
                let (owner_rva, owner_context) = owner_fields(*owner)?;
                Record::CallSample { site_rva: rva(site.addr)?, callee_rva: rva(callee.addr)?, regs: named(contract.target, regs, |n| *n)?, return_reg: *return_reg, site_context: site.context, callee_context: callee.context, owner_rva, owner_context }
            }
            EventPayload::VptrSample { site, receiver_addr, vptr, vptr_offset, vptr_at_load, owner } => {
                let (owner_rva, owner_context) = owner_fields(*owner)?;
                let (vptr_rva, vptr_value) = match *vptr {
                    ObservedVptr::Module(addr) => (Some(rva(addr)?), None),
                    ObservedVptr::External(value) => (None, Some(value)),
                };
                Record::VptrSample { site_rva: rva(site.addr)?, receiver_addr: *receiver_addr, vptr_rva, vptr_value, site_context: site.context, vptr_offset: *vptr_offset, vptr_at_load: *vptr_at_load, owner_rva, owner_context }
            }
            EventPayload::MemAccess { coord, addr, width, kind, .. } => {
                let span = AddrSpan::new(*addr, u64::from(*width))?;
                Record::MemRange { pc_rva: rva(coord.addr)?, min_addr: span.start, max_addr: span.start + (span.len - 1), write: *kind == MemoryOp::Write, context: coord.context }
            }
            EventPayload::Snapshot { id, state, note } => {
                let TargetAddr::Module(coord) = state.location else { continue; };
                if contract.target.profile().isa() == arch_common::Isa::MipsO32 {
                    return Err(RuntimeError::UnexportableEvent { epoch: event.epoch, reason: TraceLoss::MipsSnapshot });
                }
                ir_protocol::contract::validate_regs(contract.target, &state.regs)?;
                ir_protocol::contract::validate_position(contract.target, coord, &state.regs, Some(&contract.placement))?;
                let mut regs = named(contract.target, &state.regs, reg_hex)?;
                // V2 keeps the ARM/Thumb snapshot mode in the architectural T bit.
                if contract.target.profile().isa() == arch_common::Isa::Gba {
                    let name = contract.target.bank().name(arch_common::registers::gba::T).ok_or(RuntimeError::UnknownRegister(arch_common::registers::gba::T))?;
                    let mode = coord.context;
                    regs.entry(name).or_insert_with(|| format!("0x{mode:x}"));
                }
                Record::Snapshot { id: id.clone(), entry_rva: rva(coord.addr)?, regs, memory: state.mem.segments().map(|(addr, s)| Memory { addr, bytes_hex: hex(s.bytes.iter().copied(), s.bytes.len() * 2), writable: s.writable }).collect(), note: note.clone() }
            }
            EventPayload::WatchHit { .. } | EventPayload::RegCapture { .. } | EventPayload::Stop { .. } | EventPayload::ProjectionOmitted { .. } | EventPayload::ObjectMapped { .. } => continue,
        };
        records.push(record);
        represented_events += 1;
        contributing_branches.insert(branch);
    }
    records.extend(edges.into_iter().map(|(edge, count)| Record::Edge { edge, count }));
    let report = TraceProjectionReport {
        input_events,
        projected_records: records.len(),
        dropped_events: input_events - represented_events,
        branch_count,
        branches_flattened: selected_branch.is_none() && contributing_branches.len() > 1,
        selected_branch,
    };
    let text = serde_json::to_string(&Document { trace_version: 2, truncated: completeness != Completeness::Complete, image_sha1: contract.sha1.to_string(), module_base: contract.placement.runtime_base, arch: contract.target.profile().isa().as_str(), records }).map_err(|e| RuntimeError::Trace(e.to_string()))?;
    Ok((text, report))
}

fn parse(contract: &ImageContract, text: &str) -> Result<Trace, RuntimeError> {
    Trace::parse(text, &contract.sha1.to_string(), contract.placement.static_base)
        .and_then(|trace| trace.bind_isa(contract.target.profile().isa().as_str())).map_err(RuntimeError::Trace)
}

fn require_unpatched_evidence(level: EvidenceLevel, code_generation: CodeGeneration) -> Result<(), RuntimeError> {
    if !level.allows_attribution() {
        return Err(RuntimeError::Trace(format!(
            "refusing unpatched Trace v2 export: runtime evidence level is {} (requires verified_at_stop or verified_interval)",
            level.as_str()
        )));
    }
    if !code_generation.is_initial() {
        return Err(RuntimeError::Trace(format!(
            "refusing unpatched Trace v2 export: code generation {} is mutated (base image_sha1 is not authoritative)",
            code_generation.0
        )));
    }
    Ok(())
}

/// Preserve journal truncation and disclose projection omissions and multi-branch flattening.
/// `branch_count` reports total source branches; `branches_flattened` is true only when
/// more than one branch actually contributed a retained record or edge occurrence.
pub fn to_ir_trace_v2_with_report(journal: &ir_runtime::EventJournal) -> Result<(String, TraceProjectionReport), RuntimeError> {
    let att = journal.attestation();
    require_unpatched_evidence(att.evidence_level, att.code_generation)?;
    if journal.branches().values().any(|b| matches!(b.cause, ir_runtime::journal::BranchCause::Mutation { .. })) {
        return Err(RuntimeError::Trace(
            "refusing unpatched Trace v2 export: journal contains live mutation branch(es)".into(),
        ));
    }
    for s in journal.segments() {
        require_unpatched_evidence(s.evidence, s.code_generation)?;
    }
    for o in journal.occurrences() {
        require_unpatched_evidence(o.evidence, o.code_generation)?;
    }
    let branch_count = journal.branches().len();
    let events = journal.occurrences().iter()
        .flat_map(|o| o.projections.iter().map(|e| (o.cursor.branch, o.cursor.sequence.get(), e)));
    let result = serialize(journal.contract(), events, journal.completeness(), branch_count, None)?;
    parse(journal.contract(), &result.0)?;
    Ok(result)
}

/// Project strictly one branch's inclusive root-to-tip ancestry into IR trace v2.
pub fn to_ir_trace_v2_branch_with_report(
    journal: &ir_runtime::EventJournal,
    branch: ir_runtime::journal::BranchId,
) -> Result<(String, TraceProjectionReport), RuntimeError> {
    let path = journal.ancestry(branch)?;
    let branches = journal.branches();
    for limit in &path {
        if matches!(branches[&limit.branch].cause, ir_runtime::journal::BranchCause::Mutation { .. }) {
            return Err(RuntimeError::Trace(format!(
                "refusing unpatched Trace v2 export: selected lineage includes mutated branch {}",
                limit.branch.get()
            )));
        }
    }
    let spans: Vec<_> = path.iter()
        .map(|limit| (limit.branch, limit.session, branches[&limit.branch].start.sequence, limit.sequence))
        .collect();
    let on_path = |at: ir_runtime::journal::Cursor| {
        spans.binary_search_by_key(&at.branch, |&(b, _, _, _)| b).is_ok_and(|i| {
            let (_, session, start, limit) = spans[i];
            at.session == session && start <= at.sequence && at.sequence <= limit
        })
    };
    let mut saw_segment = false;
    for s in journal.segments().iter().filter(|s| on_path(s.through)) {
        saw_segment = true;
        require_unpatched_evidence(s.evidence, s.code_generation)?;
    }
    let mut saw_occ = false;
    for o in journal.occurrences().iter().filter(|o| on_path(o.cursor)) {
        saw_occ = true;
        require_unpatched_evidence(o.evidence, o.code_generation)?;
    }
    if !saw_segment && !saw_occ {
        let att = journal.attestation();
        require_unpatched_evidence(att.evidence_level, att.code_generation)?;
    }
    let completeness = journal.segments().iter()
        .filter(|s| on_path(s.through))
        .map(|s| s.completeness)
        .find(|c| *c != Completeness::Complete)
        .unwrap_or(Completeness::Complete);
    let events = journal.occurrences().iter()
        .filter(|o| on_path(o.cursor))
        .flat_map(|o| o.projections.iter().map(|e| (o.cursor.branch, o.cursor.sequence.get(), e)));
    let result = serialize(journal.contract(), events, completeness, branches.len(), Some(branch))?;
    parse(journal.contract(), &result.0)?;
    Ok(result)
}

fn recording_text(recording: &Recording) -> Result<String, RuntimeError> {
    recording.attestation.validate()?;
    require_unpatched_evidence(recording.attestation.evidence_level, recording.attestation.code_generation)?;
    let events = recording.events.iter().map(|e| (ir_runtime::journal::BranchId::FIRST, e.epoch.0, e));
    serialize(&recording.contract, events, recording.completeness, 1, None).map(|(text, _)| text)
}

pub fn to_ir_trace_v2_json(recording: &Recording) -> Result<String, RuntimeError> {
    let text = recording_text(recording)?;
    parse(&recording.contract, &text)?;
    Ok(text)
}

pub fn to_ir_trace_v2(recording: &Recording) -> Result<Trace, RuntimeError> {
    let text = recording_text(recording)?;
    parse(&recording.contract, &text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_protocol::{AccessKind, AttestationReport, Epoch, ImageDigest, MemoryMap, PartialState, Placement, ProbeId, RuntimeEvent, StopReason, StopReport, TruncationReason};

    fn recording(contract: &ImageContract, events: &[RuntimeEvent]) -> Recording {
        let stop = StopReport { location: events[0].payload.location(), epoch: Epoch(99), reason: StopReason::Exited(0), steps: 1, events_truncated: false };
        Recording::with_attestation(contract.clone(), AttestationReport::verified_interval(0), vec![], events.to_vec(), stop, TruncationReason::EventLimit)
    }

    fn export(contract: &ImageContract, events: &[RuntimeEvent]) -> Result<Trace, RuntimeError> {
        to_ir_trace_v2(&recording(contract, events))
    }
    use ir_core::ast::Width;

    fn verify(static_base: u64, runtime_base: u64) {
        let c = ImageContract { target: MachineTarget::X86_SYSV, sha1: ImageDigest([0xab; 20]), placement: Placement { static_base, runtime_base, mapping_spans: vec![] } };
        let at = |rva| Coord { context: 0, addr: static_base + rva };
        let event = |epoch, payload| RuntimeEvent { epoch: Epoch(epoch), probe_id: ProbeId(1), payload };
        let transfer = EventPayload::Transfer { src: at(4), dst: at(8).into(), kind: TransferKind::IndirectCall, vptr: Some(ObservedVptr::Module(at(24).addr)), vptr_offset: Some(-8), owner: Some(at(1)) };
        let mut mem = MemoryMap::default();
        mem.insert(runtime_base + 32, vec![0x12, 0xab], true).expect("capture span");
        let events = [event(1, EventPayload::Hit { coord: at(4), regs: BTreeMap::new() }), event(2, transfer.clone()),
            RuntimeEvent { probe_id: ProbeId(2), ..event(2, transfer.clone()) }, event(3, transfer),
            event(4, EventPayload::CallSample { site: at(4), callee: at(8).into(), regs: [(RegId(7), 99)].into(), return_reg: Some(6), owner: Some(at(1)) }),
            event(5, EventPayload::VptrSample { site: at(4), receiver_addr: runtime_base + 32, vptr: ObservedVptr::External(0x7000_0000_0000), vptr_offset: None, vptr_at_load: true, owner: Some(at(1)) }),
            event(6, EventPayload::MemAccess { coord: at(12), addr: runtime_base + 32, width: 2, kind: MemoryOp::Read, delta: None }),
            event(6, EventPayload::MemAccess { coord: at(12), addr: runtime_base + 32, width: 2, kind: MemoryOp::Write, delta: None }),
            event(7, EventPayload::Snapshot { id: "capture".into(), state: PartialState { chase_ends: vec![], location: at(4).into(), regs: [(RegId(0), Bits::from_u64(Width::B64, 42))].into(), mem, epoch: Epoch(7) }, note: Some("observed".into()) })];
        let text = to_ir_trace_v2_json(&recording(&c, &events)).expect("export");
        let json: serde_json::Value = serde_json::from_str(&text).expect("document");
        assert_eq!(json["module_base"], runtime_base);
        let row = json["records"].as_array().expect("records").iter().find(|row| row["kind"] == "edge").expect("edge");
        assert_eq!(row["src_rva"], 4);
        assert_eq!(row["count"], 2);
        let trace = Trace::parse(&text, &c.sha1.to_string(), static_base).expect("parse").bind_isa("x86").expect("bind");
        assert_eq!(trace.hits_at(crate::pc_from_coord(at(4))), Some(1));
        let (edge, count) = trace.edges[&at(4).addr].first_key_value().expect("aggregated edge");
        assert_eq!((*count, edge.dst, edge.vptr, edge.vptr_offset), (2, at(8).addr, Some(at(24).addr), Some(-8)));
        assert_eq!(trace.call_samples[&at(4).addr][0].regs["rdi"], 99);
        assert_eq!(trace.vptr_samples[&at(4).addr][0].vptr, ir_index::trace::Vptr::External(0x7000_0000_0000));
        assert_eq!(trace.mem_ranges[&at(12).addr].iter().map(|m| (m.min_addr, m.max_addr, m.write)).collect::<Vec<_>>(), [(runtime_base + 32, runtime_base + 33, false), (runtime_base + 32, runtime_base + 33, true)]);
        assert_eq!(trace.snapshots["capture"].memory[0].addr, runtime_base + 32);
        assert_eq!(trace.snapshots["capture"].regs["rax"], "0x2a");
        assert_eq!(export(&c, &events).expect("typed trace").module_base, runtime_base);
    }

    #[test]
    fn bounded_watch_recording_has_no_decoded_operations() {
        let contract = ImageContract { target: MachineTarget::X86_SYSV, sha1: ImageDigest([7; 20]), placement: Placement { static_base: 0x1000, runtime_base: 0x5000, mapping_spans: vec![] } };
        let location = TargetAddr::External { context: 0, addr: 0x70 };
        let event = RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(1), payload: EventPayload::WatchHit {
            stop_location: location, watched: AddrSpan { start: 0x5030, len: 8 }, trigger: AccessKind::ReadWrite, delta: None,
        } };
        let stop = StopReport { location, epoch: Epoch(2), reason: StopReason::StepLimit, steps: 1, events_truncated: false };
        let recording = Recording::with_attestation(contract, AttestationReport::verified_interval(0), vec![], vec![event], stop, TruncationReason::EventLimit);
        let text = to_ir_trace_v2_json(&recording).expect("export");
        let doc: serde_json::Value = serde_json::from_str(&text).expect("json");
        assert_eq!(doc["truncated"], true);
        assert!(to_ir_trace_v2(&recording).expect("typed trace").mem_ranges.is_empty());
    }

    #[test]
    fn fixed_image_round_trip() { verify(0, 0); }

    #[test]
    fn exact_transfer_evidence_is_preserved_and_register_captures_are_not_hits() {
        let c = ImageContract { target: MachineTarget::X86_SYSV, sha1: ImageDigest([0xab; 20]), placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] } };
        let at = |addr| Coord { context: 0, addr };
        let event = |epoch, payload| RuntimeEvent { epoch: Epoch(epoch), probe_id: ProbeId(1), payload };
        let edge = |vptr, off, owner| EventPayload::Transfer { src: at(4), dst: at(8).into(), kind: TransferKind::IndirectCall, vptr: Some(ObservedVptr::Module(vptr)), vptr_offset: Some(off), owner: Some(at(owner)) };
        let a = edge(24, -4, 1);
        let b = edge(28, -8, 2);
        let trace = export(&c, &[
            event(1, EventPayload::Hit { coord: at(4), regs: BTreeMap::new() }),
            event(2, EventPayload::RegCapture { location: at(4).into(), regs: [(RegId(0), Bits::from_u64(Width::B64, 42))].into() }),
            event(2, a.clone()), event(2, a.clone()), event(2, b), event(3, a),
        ]).expect("exact projected evidence");
        assert_eq!(trace.hits_at(crate::pc_from_coord(at(4))), Some(1));
        assert_eq!(trace.edges[&4].iter().map(|(edge, count)| (edge.vptr, edge.vptr_offset, edge.owner, *count)).collect::<Vec<_>>(),
            [(Some(24), Some(-4), Some(1), 2), (Some(28), Some(-8), Some(2), 1)]);
    }

    #[test]
    fn pie_relaxes_only_image_coordinates() { verify(0x5555_5555_4000, 0x5600_0000_0000); }

    #[test]
    fn thumb_snapshot_retains_the_coordinate_when_t_was_not_queried() {
        let c = ImageContract { target: MachineTarget::GBA, sha1: ImageDigest([7; 20]), placement: Placement { static_base: 0x0800_0000, runtime_base: 0x0800_0000, mapping_spans: vec![] } };
        let coord = Coord { context: 1, addr: 0x0800_0020 };
        let state = PartialState { chase_ends: vec![], location: coord.into(), epoch: Epoch(1), regs: BTreeMap::new(), mem: MemoryMap::default() };
        let event = RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(1), payload: EventPayload::Snapshot { id: "capture".into(), state, note: None } };
        let trace = export(&c, &[event]).expect("Thumb snapshot");
        assert_eq!(trace.exact(trace.snapshot_pc(&trace.snapshots["capture"])), Some(crate::pc_from_coord(coord)));
    }

    #[test]
    fn snapshot_pc_must_match_the_rebased_coordinate() {
        let c = ImageContract { target: MachineTarget::X86_SYSV, sha1: ImageDigest([8; 20]), placement: Placement { static_base: 0x1000, runtime_base: 0x5000, mapping_spans: vec![] } };
        let coord = Coord { context: 0, addr: 0x1010 };
        let event = |pc| RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(1), payload: EventPayload::Snapshot {
            id: "capture".into(), note: None,
            state: PartialState { chase_ends: vec![], location: coord.into(), epoch: Epoch(1), regs: [(arch_common::registers::x86::RIP, Bits::from_u64(Width::B64, pc))].into(), mem: MemoryMap::default() },
        } };
        let trace = export(&c, &[event(0x5010)]).expect("relocated snapshot");
        assert_eq!(trace.exact(trace.snapshot_pc(&trace.snapshots["capture"])), Some(crate::pc_from_coord(coord)));
        assert!(matches!(export(&c, &[event(coord.addr)]), Err(RuntimeError::InconsistentPosition(at)) if at == coord));
    }

    #[test]
    fn external_coordinates_and_v2_losses_are_not_silently_rebased() {
        let arch = MachineTarget::X86_SYSV;
        let placement = Placement { static_base: 0x1000, runtime_base: 0x5000, mapping_spans: vec![AddrSpan { start: 0x5000, len: 0x20 }] };
        let contract = ImageContract { target: arch, sha1: ImageDigest([8; 20]), placement };
        let src = Coord { context: 0, addr: 0x1004 };
        let mk = |dst, vptr| RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(1), payload: EventPayload::Transfer { src, dst, kind: TransferKind::IndirectCall, vptr, vptr_offset: None, owner: None } };
        let trace = export(&contract, &[mk(TargetAddr::External { context: 0, addr: 0x1008 }, None)]).expect("external edge omitted");
        assert!(trace.edges.is_empty());
        assert!(matches!(export(&contract, &[mk(Coord { addr: 0x1020, ..src }.into(), None)]), Err(RuntimeError::InvalidAddress(0x1020))));
        let vptr = ObservedVptr::External(0x1008);
        let transfer = mk(Coord { addr: 0x1008, ..src }.into(), Some(vptr));
        assert!(matches!(export(&contract, std::slice::from_ref(&transfer)), Err(RuntimeError::UnexportableEvent { reason: TraceLoss::ExternalVptrWithoutSample, .. })));
        let sample = RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(1), payload: EventPayload::VptrSample { site: src, receiver_addr: 0x6000, vptr, vptr_offset: None, vptr_at_load: false, owner: None } };
        let plain = mk(Coord { addr: 0x1008, ..src }.into(), None);
        let trace = export(&contract, &[plain, transfer, sample]).expect("paired evidence");
        assert_eq!(trace.vptr_samples[&src.addr][0].vptr, ir_index::trace::Vptr::External(0x1008));
        assert_eq!(trace.edges[&src.addr].values().copied().collect::<Vec<_>>(), [1]);
        let mips = ImageContract { target: MachineTarget::MIPS_O32, ..contract };
        for context in [0, 1] {
            let state = PartialState { chase_ends: vec![], location: Coord { context, ..src }.into(), epoch: Epoch(1), regs: BTreeMap::new(), mem: MemoryMap::default() };
            let event = RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(1), payload: EventPayload::Snapshot { id: "capture".into(), state, note: None } };
            assert!(matches!(export(&mips, &[event]), Err(RuntimeError::UnexportableEvent { reason: TraceLoss::MipsSnapshot, .. })));
        }
    }
}

#[cfg(test)]
mod journal_tests {
    use super::*;
    use ir_core::ast::Width;
    use ir_protocol::{AttestationReport, Epoch, ImageDigest, Placement, StopReport, StopReason, TruncationReason, WriteDelta};
    use ir_runtime::EventJournal;

    const SITE: Coord = Coord { context: 0, addr: 0x1010 };
    const DESTINATION: Coord = Coord { context: 0, addr: 0x1020 };

    fn contract() -> ImageContract {
        ImageContract { target: MachineTarget::X86_SYSV, sha1: ImageDigest([0x42; 20]), placement: Placement {
            static_base: 0x1000, runtime_base: 0x2000, mapping_spans: vec![AddrSpan { start: 0x2010, len: 0x20 }],
        } }
    }

    fn event(epoch: u64, probe: u64, payload: EventPayload) -> RuntimeEvent {
        RuntimeEvent { epoch: Epoch(epoch), probe_id: ir_protocol::ProbeId(probe), payload }
    }

    fn stop(epoch: u64) -> RuntimeEvent {
        event(epoch, 0, EventPayload::Stop { location: SITE.into(), reason: StopReason::Exited(0) })
    }

    #[test]
    fn projection_reports_actual_records_and_drops_without_altering_evidence() {
        let contract = contract();
        let transfer = |dst| EventPayload::Transfer { src: SITE, dst, kind: TransferKind::DirectCall, vptr: None, vptr_offset: None, owner: Some(SITE) };
        let hit = |value| EventPayload::Hit { coord: SITE, regs: [(RegId(0), Bits::from_u64(Width::B64, value))].into() };
        let events = vec![
            event(1, 1, hit(10)),
            event(1, 2, hit(20)),
            event(2, 1, transfer(DESTINATION.into())),
            event(2, 2, transfer(DESTINATION.into())),
            event(3, 1, transfer(DESTINATION.into())),
            event(4, 1, transfer(TargetAddr::External { context: 0, addr: 0x7000 })),
            event(5, 3, EventPayload::MemAccess { coord: SITE, addr: 0x4000, width: 1, kind: MemoryOp::Write,
                delta: Some(WriteDelta { old_bytes: vec![0x42], new_bytes: vec![0x93] }) }),
            stop(6),
        ];
        let journal = EventJournal::from_events_with_attestation(contract.clone(), AttestationReport::verified_interval(0), events.clone(), Completeness::Complete).expect("journal");
        let (text, report) = to_ir_trace_v2_with_report(&journal).expect("projection");
        assert_eq!(report, TraceProjectionReport {
            input_events: 8, projected_records: 3, dropped_events: 4,
            branch_count: 1, branches_flattened: false, selected_branch: None,
        });
        let json: serde_json::Value = serde_json::from_str(&text).expect("v2 document");
        let records = json["records"].as_array().expect("record list");
        assert_eq!(records.len(), report.projected_records);
        assert_eq!(records.last().expect("aggregated edge")["count"], 2);
        assert_eq!(journal.contract(), &contract);
        assert!(journal.events().eq(&events));
        let recording = Recording::with_attestation(contract, AttestationReport::verified_interval(0), vec![], events, StopReport {
            location: SITE.into(), epoch: Epoch(6), reason: StopReason::Exited(0), steps: 6, events_truncated: false,
        }, TruncationReason::EventLimit);
        assert_eq!(text, to_ir_trace_v2_json(&recording).expect("existing exporter"));
    }

    #[test]
    fn projection_preserves_both_recording_truncation_reasons() {
        for reason in [TruncationReason::StepLimit, TruncationReason::EventLimit] {
            let recording = Recording::with_attestation(contract(), AttestationReport::verified_interval(0), vec![], vec![], StopReport {
                location: SITE.into(), epoch: Epoch(6), reason: StopReason::StepLimit, steps: 6, events_truncated: false,
            }, reason);
            let expected = to_ir_trace_v2_json(&recording).expect("direct projection");
            let journal = EventJournal::from_recording(recording).expect("journal");
            assert_eq!(journal.completeness(), Completeness::Truncated(reason));
            let (text, _) = to_ir_trace_v2_with_report(&journal).expect("projection");
            assert_eq!(text, expected);
            let json: serde_json::Value = serde_json::from_str(&text).expect("v2 document");
            assert_eq!(json["truncated"], true);
        }
    }

    #[test]
    fn multi_branch_journal_discloses_flattening_and_supports_branch_selection() {
        let mut journal = EventJournal::new_with_attestation(ir_runtime::journal::SessionId::FIRST, contract(), vec![], AttestationReport::verified_interval(0)).expect("journal");
        let root_branch = journal.cursor().branch;
        let hit = |epoch| event(epoch, 1, EventPayload::Hit { coord: SITE, regs: BTreeMap::new() });
        let sibling_transfer = event(2, 1, EventPayload::Transfer {
            src: SITE, dst: DESTINATION.into(), kind: TransferKind::DirectCall, vptr: None, vptr_offset: None, owner: Some(SITE),
        });
        let branch_transfer = event(3, 1, EventPayload::Transfer {
            src: SITE, dst: Coord { context: 0, addr: 0x1028 }.into(), kind: TransferKind::IndirectCall, vptr: None, vptr_offset: None, owner: Some(SITE),
        });
        journal.append(vec![hit(1)], None, Completeness::Complete, None).expect("root hit");
        journal.checkpoint(ir_protocol::CheckpointId(1)).expect("checkpoint");
        journal.append(vec![sibling_transfer], None, Completeness::Complete, None).expect("sibling");
        let forked = journal.restore(ir_protocol::CheckpointId(1)).expect("fork");
        journal.append(vec![branch_transfer], None, Completeness::Complete, None).expect("forked transfer");

        let (flat_text, flat_report) = to_ir_trace_v2_with_report(&journal).expect("flat export");
        assert_eq!(flat_report.branch_count, 2);
        assert!(flat_report.branches_flattened);
        assert_eq!(flat_report.selected_branch, None);
        let flat_json: serde_json::Value = serde_json::from_str(&flat_text).expect("flat json");
        let flat_edges = flat_json["records"].as_array().expect("records").iter().filter(|r| r["kind"] == "edge").count();
        assert_eq!(flat_edges, 2);

        let (sel_text, sel_report) = to_ir_trace_v2_branch_with_report(&journal, forked.branch).expect("branch export");
        assert_eq!(sel_report.branch_count, 2);
        assert!(!sel_report.branches_flattened);
        assert_eq!(sel_report.selected_branch, Some(forked.branch));
        assert_eq!(sel_report.input_events, 2, "must include root hit + forked transfer, not sibling");
        let sel_json: serde_json::Value = serde_json::from_str(&sel_text).expect("sel json");
        let edges: Vec<_> = sel_json["records"].as_array().expect("records").iter().filter(|r| r["kind"] == "edge").collect();
        assert_eq!(edges.len(), 1);
        assert_eq!(edges[0]["dst_rva"], 0x28);

        let (_, root_report) = to_ir_trace_v2_branch_with_report(&journal, root_branch).expect("root export");
        assert_eq!(root_report.selected_branch, Some(root_branch));
        assert!(!root_report.branches_flattened);
        assert_eq!(root_report.input_events, 2);
    }
}
