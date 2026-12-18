use std::collections::{BTreeMap, BTreeSet};

use ir_core::ast::RegId;
use ir_index::{Completeness, GlobalSpan, Index, SiteKind};

use crate::{AccessKind, AddrSpan, Coord, ProbeMode, ProbeSpec, Projection, TransferKind, Trigger};

#[derive(Clone, Debug)]
pub struct ProbePlanOptions {
    pub function_entry: Option<Coord>,
    pub include_open_sites: bool,
    pub include_corroborated_sites: bool,
    pub include_global_writes: bool,
    pub max_probes: usize,
    /// Defaults to the static load bias. Supply the actual load bias for relocated watchpoints.
    pub runtime_base: Option<u64>,
}

impl Default for ProbePlanOptions {
    fn default() -> Self {
        Self { function_entry: None, include_open_sites: true, include_corroborated_sites: true, include_global_writes: false, max_probes: 256, runtime_base: None }
    }
}

/// Prefer control observations before data watches. Deduplicate and order each
/// class independently of the index's construction and input ordering.
pub fn plan_probes(index: &Index, options: &ProbePlanOptions) -> Vec<ProbeSpec> {
    if options.max_probes == 0 { return vec![]; }
    let contract = &index.header.semantic_contract;
    let static_base = contract.placement.load_base();
    let runtime_base = options.runtime_base.unwrap_or(static_base);
    let abi = match (contract.isa.as_str(), contract.abi.as_str()) {
        ("x86", "sysv") => Some(&arch_x86::SYSV),
        ("x86", "win64") => Some(&arch_x86::WIN64),
        ("gba", _) => Some(&arch_gba::AAPCS),
        ("mips", _) => Some(&arch_mips::O32),
        _ => None,
    };
    let rows = || index.functions.iter().filter(|row| options.function_entry.is_none_or(|entry| entry == Coord::from(row.entry)));
    let mut transfers = BTreeMap::<Trigger, Option<Projection>>::new();
    let mut conflicting = BTreeSet::new();
    for site in rows().flat_map(|row| row.indirect_sites.iter().flatten()) {
        if !match site.completeness {
            Completeness::Open => options.include_open_sites,
            Completeness::Corroborated => options.include_corroborated_sites,
            Completeness::Exhaustive => false,
        } { continue; }
        let Some(at) = site.source.map(Coord::from) else { continue; };
        let kind = match site.kind { SiteKind::ComputedCall | SiteKind::TrampolineCall => TransferKind::IndirectCall, SiteKind::IndirectJump => TransferKind::IndirectJump };
        let trigger = Trigger::Transfer { at, kind };
        if transfers.len() == options.max_probes && transfers.last_key_value().is_some_and(|(last, _)| trigger > *last) {
            continue;
        }
        let evidence = &site.evidence;
        // A per-site parameter table records the register explicitly; otherwise
        // a known vptr displacement is sampled using the ABI receiver argument.
        let projection = if let Some(vptr_offset) = evidence.slot.and_then(|slot| slot.vptr) {
            let parameter = evidence.parameter_table.as_ref();
            parameter.map(|table| RegId(table.register)).or_else(|| abi.and_then(|abi| abi.args.first().copied()))
                .map(|reg| Projection::ReceiverVptr { reg, offset: 0, vptr_offset: Some(vptr_offset) })
        } else { None };
        let saved = transfers.entry(trigger).or_insert(None);
        if let Some(projection) = projection {
            if saved.as_ref().is_some_and(|p| p != &projection) { conflicting.insert(trigger); }
            *saved = Some(projection);
        }
        if transfers.len() > options.max_probes && let Some((removed, _)) = transfers.pop_last() {
            conflicting.remove(&removed);
        }
    }
    let mut result: Vec<_> = transfers.into_iter().take(options.max_probes).map(|(trigger, receiver)| {
        let mut projections = vec![Projection::TransferTarget];
        if !conflicting.contains(&trigger) { projections.extend(receiver); }
        ProbeSpec { trigger, projections, mode: ProbeMode::Stream }
    }).collect();
    let remaining = options.max_probes - result.len();
    if !options.include_global_writes || remaining == 0 { return result; }
    let mut writes = BTreeSet::new();
    let mut add_span = |span| {
        let mut admit = |start: u64, len| {
            let addr = if runtime_base == static_base { Some(start) } else { start.checked_sub(static_base).and_then(|rva| runtime_base.checked_add(rva)) };
            if let Some(span) = addr.and_then(|addr| AddrSpan::new(addr, len).ok()) {
                writes.insert(span);
                if writes.len() > remaining { writes.pop_last(); }
            }
        };
        match span {
            GlobalSpan::ExactRange { start, end } => if let Some(len) = end.checked_sub(start) { admit(start, len); },
            GlobalSpan::StridedRange { base, stride, count_bound, width } if stride <= u64::from(width) => {
                if let Some(len) = count_bound.checked_sub(1).and_then(|n| n.checked_mul(stride)).and_then(|n| n.checked_add(u64::from(width))) { admit(base, len); }
            }
            GlobalSpan::StridedRange { base, stride, count_bound, width } => {
                for i in 0..count_bound.min(remaining as u64) {
                    if let Some(addr) = i.checked_mul(stride).and_then(|delta| base.checked_add(delta)) { admit(addr, u64::from(width)); }
                }
            }
            GlobalSpan::UnboundedRegion { .. } | GlobalSpan::UnknownGlobal => {}
        }
    };
    for row in rows() {
        for &span in &row.direct_globals.writes { add_span(span); }
        for field in row.accesses.iter().filter(|access| access.write) {
            field.visit_absolute_spans(&mut add_span);
        }
    }
    result.extend(writes.into_iter().map(|span| ProbeSpec { trigger: Trigger::MemAccess { span, access: AccessKind::Write }, projections: vec![Projection::WriteDelta], mode: ProbeMode::Stream }));
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_index::{DispatchSlot, FunctionSummary, Header, ImagePlacement, IndirectEvidence, IndirectRecord, Pc, SemanticContract, SiteOrigin};

    #[test]
    fn planning_selects_sites_and_keeps_sparse_global_writes_disjoint() {
        let site = |n, completeness| IndirectRecord { block: None, source: Some(Pc(0, n)), kind: SiteKind::ComputedCall, origin: SiteOrigin::Field, completeness, location: None, reason: None, targets: vec![], evidence: IndirectEvidence { slot: Some(DispatchSlot { offset: 4, vptr: Some(-8) }), ..Default::default() } };
        let field = ir_index::Access { base: 380, offset: 2, width: 32, address_bits: 64, arithmetic: "native".into(), write: true, ..Default::default() };
        let function = FunctionSummary { entry: Pc(0, 100), indirect_sites: Some(vec![site(104, Completeness::Corroborated), site(102, Completeness::Open)]), direct_globals: ir_index::GlobalFootprint { reads: vec![], writes: vec![GlobalSpan::StridedRange { base: 400, stride: 8, count_bound: 3, width: 2 }] }, accesses: vec![field], ..Default::default() };
        let index = Index { header: Header { semantic_contract: SemanticContract::new(&"00".repeat(20), "x86", "sysv", ImagePlacement::Unmapped), ..Default::default() }, functions: vec![function], ..Default::default() };
        let options = ProbePlanOptions { max_probes: 4, include_global_writes: true, include_corroborated_sites: false, ..Default::default() };
        let probes = plan_probes(&index, &options);
        assert_eq!(probes[0], ProbeSpec { trigger: Trigger::Transfer { at: Pc(0, 102).into(), kind: TransferKind::IndirectCall }, projections: vec![Projection::TransferTarget, Projection::ReceiverVptr { reg: RegId(7), offset: 0, vptr_offset: Some(-8) }], mode: ProbeMode::Stream });
        assert_eq!(probes[1].trigger, Trigger::MemAccess { span: AddrSpan { start: 382, len: 4 }, access: AccessKind::Write });
        assert_eq!(probes[2].trigger, Trigger::MemAccess { span: AddrSpan { start: 400, len: 2 }, access: AccessKind::Write });
        assert_eq!(probes[3].trigger, Trigger::MemAccess { span: AddrSpan { start: 408, len: 2 }, access: AccessKind::Write });
    }
}
