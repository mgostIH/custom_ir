//! Export the evidence fields supported by the frozen ir-trace v2 schema.
//! Epochs, probe IDs, hit register values, write bytes, and stops have no v2
//! fields; retain the IRPB stream when these execution details are needed.

use std::{collections::BTreeMap, fmt::Write};

use ir_core::ast::{Bits, RegId};
use ir_index::trace::{EdgeKind, Trace};
use serde::Serialize;

use crate::{AccessKind, AddrSpan, Arch, Coord, EventPayload, ImageContract, ObservedVptr, RuntimeError, RuntimeEvent, TransferKind};

#[derive(Serialize)]
struct Document {
    trace_version: u32,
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

fn named<V, R>(arch: Arch, regs: &BTreeMap<RegId, V>, encode: impl Fn(&V) -> R) -> Result<BTreeMap<&'static str, R>, RuntimeError> {
    regs.iter().map(|(&reg, value)| {
        let name = arch.register_name(reg).ok_or(RuntimeError::UnknownRegister(reg))?;
        Ok((name, encode(value)))
    }).collect()
}

fn serialize(contract: &ImageContract, events: &[RuntimeEvent]) -> Result<String, RuntimeError> {
    contract.placement.validate()?;
    let rva = |addr| contract.placement.static_to_rva(addr).filter(|&rva| contract.placement.rva_to_runtime(rva).is_some()).ok_or(RuntimeError::InvalidAddress(addr));
    let owner_fields = |owner: Option<Coord>| -> Result<_, RuntimeError> { Ok((owner.map(|o| rva(o.addr)).transpose()?, owner.map(|o| o.context))) };
    let mut records = Vec::new();
    let mut edges = BTreeMap::<Edge, usize>::new();
    for event in events {
        let record = match &event.payload {
            EventPayload::Hit { coord, .. } => Record::Hit { rva: rva(coord.addr)?, count: 1, context: coord.context },
            EventPayload::Transfer { src, dst, kind, vptr, vptr_offset, owner } => {
                let (owner_rva, owner_context) = owner_fields(*owner)?;
                let vptr_rva = match vptr { Some(ObservedVptr::Module(addr)) => Some(rva(*addr)?), Some(ObservedVptr::External(_)) | None => None };
                let edge = Edge { src_rva: rva(src.addr)?, dst_rva: rva(dst.addr)?, edge_kind: match kind {
                    TransferKind::DirectCall => EdgeKind::DirectCall,
                    TransferKind::IndirectCall => EdgeKind::IndirectCall,
                    TransferKind::IndirectJump => EdgeKind::IndirectJump,
                }, src_context: src.context, dst_context: dst.context, vptr_rva, vptr_offset: vptr_offset.filter(|_| vptr_rva.is_some()), owner_rva, owner_context };
                match edges.entry(edge) {
                    std::collections::btree_map::Entry::Vacant(slot) => { slot.insert(records.len()); Record::Edge { edge, count: 1 } }
                    std::collections::btree_map::Entry::Occupied(slot) => {
                        if let Record::Edge { count, .. } = &mut records[*slot.get()] {
                            *count = count.checked_add(1).ok_or_else(|| RuntimeError::Trace("edge count overflow".into()))?;
                        }
                        continue;
                    }
                }
            }
            EventPayload::CallSample { site, callee, regs, return_reg, owner } => {
                let (owner_rva, owner_context) = owner_fields(*owner)?;
                Record::CallSample { site_rva: rva(site.addr)?, callee_rva: rva(callee.addr)?, regs: named(contract.arch, regs, |n| *n)?, return_reg: *return_reg, site_context: site.context, callee_context: callee.context, owner_rva, owner_context }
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
                let range = |write| Ok::<_, RuntimeError>(Record::MemRange { pc_rva: rva(coord.addr)?, min_addr: span.start, max_addr: span.start + (span.len - 1), write, context: coord.context });
                if *kind == AccessKind::ReadWrite { records.push(range(false)?); }
                range(kind.writes())?
            }
            EventPayload::Snapshot { id, state, note } => {
                let mut regs = named(contract.arch, &state.regs, reg_hex)?;
                // V2 keeps the ARM/Thumb snapshot mode in the architectural T bit.
                if contract.arch == Arch::Gba {
                    let name = contract.arch.register_name(arch_gba::T).ok_or(RuntimeError::UnknownRegister(arch_gba::T))?;
                    let mode = state.coord.context;
                    if mode > 1 || state.regs.get(&arch_gba::T).is_some_and(|t| t.low_u64() != u64::from(mode)) {
                        return Err(RuntimeError::Trace("snapshot coordinate disagrees with ARM/Thumb state".into()));
                    }
                    regs.entry(name).or_insert_with(|| format!("0x{mode:x}"));
                }
                Record::Snapshot { id: id.clone(), entry_rva: rva(state.coord.addr)?, regs, memory: state.mem.segments().map(|(addr, s)| Memory { addr, bytes_hex: hex(s.bytes.iter().copied(), s.bytes.len() * 2), writable: s.writable }).collect(), note: note.clone() }
            }
            EventPayload::Stop { .. } => continue,
        };
        records.push(record);
    }
    serde_json::to_string(&Document { trace_version: 2, image_sha1: contract.sha1.to_string(), module_base: contract.placement.runtime_base, arch: contract.arch.isa(), records }).map_err(|e| RuntimeError::Trace(e.to_string()))
}

fn parse(contract: &ImageContract, text: &str) -> Result<Trace, RuntimeError> {
    Trace::parse(text, &contract.sha1.to_string(), contract.placement.static_base)
        .and_then(|trace| trace.bind_isa(contract.arch.isa())).map_err(RuntimeError::Trace)
}

pub fn to_ir_trace_v2_json(contract: &ImageContract, events: &[RuntimeEvent]) -> Result<String, RuntimeError> {
    let text = serialize(contract, events)?;
    parse(contract, &text)?;
    Ok(text)
}

pub fn to_ir_trace_v2(contract: &ImageContract, events: &[RuntimeEvent]) -> Result<Trace, RuntimeError> {
    parse(contract, &serialize(contract, events)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Epoch, ImageDigest, MemoryMap, PartialState, Placement, ProbeId};
    use ir_core::ast::Width;

    fn verify(static_base: u64, runtime_base: u64) {
        let c = ImageContract { arch: Arch::X86_64, sha1: ImageDigest([0xab; 20]), placement: Placement { static_base, runtime_base, mapping_spans: vec![] } };
        let at = |rva| Coord { context: 0, addr: static_base + rva };
        let event = |epoch, payload| RuntimeEvent { epoch: Epoch(epoch), probe_id: ProbeId(1), payload };
        let transfer = EventPayload::Transfer { src: at(4), dst: at(8), kind: TransferKind::IndirectCall, vptr: Some(ObservedVptr::Module(at(24).addr)), vptr_offset: Some(-8), owner: Some(at(1)) };
        let mut mem = MemoryMap::default();
        mem.insert(runtime_base + 32, vec![0x12, 0xab], true).expect("capture span");
        let events = [event(1, EventPayload::Hit { coord: at(4), regs: BTreeMap::new() }), event(2, transfer.clone()), event(3, transfer),
            event(4, EventPayload::CallSample { site: at(4), callee: at(8), regs: [(RegId(7), 99)].into(), return_reg: Some(6), owner: Some(at(1)) }),
            event(5, EventPayload::VptrSample { site: at(4), receiver_addr: runtime_base + 32, vptr: ObservedVptr::External(0x7000_0000_0000), vptr_offset: None, vptr_at_load: true, owner: Some(at(1)) }),
            event(6, EventPayload::MemAccess { coord: at(12), addr: runtime_base + 32, width: 2, kind: AccessKind::ReadWrite, old_bytes: None, new_bytes: None }),
            event(7, EventPayload::Snapshot { id: "capture".into(), state: PartialState { coord: at(4), regs: [(RegId(0), Bits::from_u64(Width::B64, 42))].into(), mem, epoch: Epoch(7) }, note: Some("observed".into()) })];
        let text = to_ir_trace_v2_json(&c, &events).expect("export");
        let json: serde_json::Value = serde_json::from_str(&text).expect("document");
        assert_eq!(json["module_base"], runtime_base);
        assert_eq!(json["records"][1]["src_rva"], 4);
        assert_eq!(json["records"][1]["count"], 2);
        let trace = Trace::parse(&text, &c.sha1.to_string(), static_base).expect("parse").bind_isa("x86").expect("bind");
        assert_eq!(trace.hits_at(at(4).into()), Some(1));
        let (edge, count) = trace.edges[&at(4).addr].first_key_value().expect("aggregated edge");
        assert_eq!((*count, edge.dst, edge.vptr, edge.vptr_offset), (2, at(8).addr, Some(at(24).addr), Some(-8)));
        assert_eq!(trace.call_samples[&at(4).addr][0].regs["rdi"], 99);
        assert_eq!(trace.vptr_samples[&at(4).addr][0].vptr, ir_index::trace::Vptr::External(0x7000_0000_0000));
        assert_eq!(trace.mem_ranges[&at(12).addr].iter().map(|m| (m.min_addr, m.max_addr, m.write)).collect::<Vec<_>>(), [(runtime_base + 32, runtime_base + 33, false), (runtime_base + 32, runtime_base + 33, true)]);
        assert_eq!(trace.snapshots["capture"].memory[0].addr, runtime_base + 32);
        assert_eq!(trace.snapshots["capture"].regs["rax"], "0x2a");
        assert_eq!(to_ir_trace_v2(&c, &events).expect("typed trace").module_base, runtime_base);
    }

    #[test]
    fn fixed_image_round_trip() { verify(0, 0); }

    #[test]
    fn pie_relaxes_only_image_coordinates() { verify(0x5555_5555_4000, 0x5600_0000_0000); }

    #[test]
    fn thumb_snapshot_retains_the_coordinate_when_t_was_not_queried() {
        let c = ImageContract { arch: Arch::Gba, sha1: ImageDigest([7; 20]), placement: Placement { static_base: 0x0800_0000, runtime_base: 0x0800_0000, mapping_spans: vec![] } };
        let coord = Coord { context: 1, addr: 0x0800_0020 };
        let state = PartialState { coord, epoch: Epoch(1), regs: BTreeMap::new(), mem: MemoryMap::default() };
        let event = RuntimeEvent { epoch: Epoch(1), probe_id: ProbeId(1), payload: EventPayload::Snapshot { id: "capture".into(), state, note: None } };
        let trace = to_ir_trace_v2(&c, &[event]).expect("Thumb snapshot");
        assert_eq!(trace.exact(trace.snapshot_pc(&trace.snapshots["capture"])), Some(coord.into()));
    }
}
