use std::collections::BTreeSet;

use ir_index::{Completeness, PublishedSummary, GlobalSpan, Index, SiteKind};

use crate::coord_from_pc;
use ir_protocol::{AccessKind, AddrSpan, Coord, Placement, ProbeMode, ProbeSpec, Projection, TransferKind, Trigger};

#[derive(Clone, Debug)]
pub struct ProbePlanOptions {
    pub function_entry: Option<Coord>,
    pub include_open_sites: bool,
    pub include_corroborated_sites: bool,
    pub include_global_writes: bool,
    pub max_probes: usize,
    /// A runtime mapping of the index's static image. Without one, all spans
    /// keep their indexed coordinates. Absolute data on other buses is not slid.
    pub placement: Option<Placement>,
}

impl Default for ProbePlanOptions {
    fn default() -> Self {
        Self { function_entry: None, include_open_sites: true, include_corroborated_sites: true, include_global_writes: false, max_probes: 256, placement: None }
    }
}

impl ProbePlanOptions {
    fn rows<'a>(&'a self, index: &'a Index) -> impl Iterator<Item = &'a PublishedSummary> {
        index.functions.iter().filter(|row| self.function_entry.is_none_or(|entry| entry == coord_from_pc(row.entry)))
    }

    /// Eligible semantic sites before deduplication and budgeting. A live
    /// backend must bind these coordinates to instructions before counting them.
    pub fn transfer_sites<'a>(&'a self, index: &'a Index)
        -> impl Iterator<Item = (&'a PublishedSummary, Coord, TransferKind)>
    {
        self.rows(index).filter(|row| !row.machine().linkage_stub).flat_map(move |row| {
            row.joined().indirect_sites.iter().flatten().filter_map(move |site| {
                let included = match site.completeness {
                    Completeness::Open => self.include_open_sites,
                    Completeness::Corroborated => self.include_corroborated_sites,
                    Completeness::Exhaustive => false,
                };
                if !included {
                    return None;
                }
                let kind = match site.kind {
                    SiteKind::ComputedCall => TransferKind::IndirectCall,
                    // The row identifies the caller, not the veneer's computed jump.
                    SiteKind::TrampolineCall => return None,
                    SiteKind::IndirectJump => TransferKind::IndirectJump,
                };
                Some((row, coord_from_pc(site.source?), kind))
            })
        })
    }
}

fn retain_first<T: Ord>(set: &mut BTreeSet<T>, value: T, cap: usize) {
    set.insert(value);
    if set.len() > cap { set.pop_last(); }
}

/// Prefer control observations before data watches. The index's receiver
/// evidence describes types, parameters or table offsets, not a proven live
/// physical receiver register at the transfer. Never extrapolate one from the ABI.
pub fn plan_probes(index: &Index, options: &ProbePlanOptions) -> Vec<ProbeSpec> {
    if options.max_probes == 0 { return vec![]; }
    let mut transfers = BTreeSet::new();
    for (_, at, kind) in options.transfer_sites(index) {
        retain_first(&mut transfers, (at, kind), options.max_probes);
    }
    let mut result: Vec<_> = transfers.into_iter().map(|(at, kind)| ProbeSpec::transfer(at, kind)).collect();
    let remaining = options.max_probes - result.len();
    if !options.include_global_writes || remaining == 0 { return result; }
    let placement = options.placement.as_ref().filter(|p| {
        p.static_base == index.header.semantic_contract.placement.load_base() && p.validate().is_ok()
    });
    let mut writes = BTreeSet::new();
    let mut add_span = |span| {
        let mut admit = |start, len| {
            let Ok(span) = AddrSpan::new(start, len) else { return; };
            if let Some(p) = placement {
                for (mut span, module) in p.fragments(span, true) {
                    if module {
                        let Some(runtime) = p.static_to_runtime(span.start) else { continue; };
                        span.start = runtime;
                    }
                    if span.end().is_some() { retain_first(&mut writes, span, remaining); }
                }
            } else { retain_first(&mut writes, span, remaining); }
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
    for row in options.rows(index) {
        for &span in &row.joined().direct_globals.writes { add_span(span); }
        for field in row.local().accesses.iter().filter(|access| access.write) { field.visit_absolute_spans(&mut add_span); }
    }
    result.extend(writes.into_iter().map(|span| ProbeSpec { trigger: Trigger::MemAccess { span, access: AccessKind::Write }, projections: vec![Projection::WriteDelta], mode: ProbeMode::Stream }));
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_index::{DispatchSlot, Header, ImagePlacement, IndirectEvidence, IndirectRecord, Pc, SemanticContract, SiteOrigin};

    #[test]
    fn trampoline_caller_is_skipped_and_computed_site_does_not_invent_a_receiver() {
        let site = |n, kind, completeness| IndirectRecord { block: None, source: Some(Pc(0, n)), kind, origin: SiteOrigin::Field, completeness, location: None, reason: None, targets: vec![], evidence: IndirectEvidence { slot: Some(DispatchSlot { offset: 4, vptr: Some(-8) }), ..Default::default() } };
        let field = ir_index::Access { base: 380, offset: 2, width: 32, address_bits: 64, write: true, ..Default::default() };
        let function = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 100);
            fixture.edit_joined().indirect_sites = Some(vec![site(104, SiteKind::TrampolineCall, Completeness::Corroborated), site(102, SiteKind::ComputedCall, Completeness::Open)]);
            fixture.edit_joined().direct_globals = ir_index::GlobalFootprint { reads: vec![], writes: vec![GlobalSpan::StridedRange { base: 400, stride: 8, count_bound: 3, width: 2 }] };
            fixture.edit_local().accesses = vec![field];
            fixture
        };
        let index = Index { header: Header { semantic_contract: SemanticContract::new(&"00".repeat(20), "x86", "sysv", ImagePlacement::Unmapped), ..Default::default() }, functions: vec![function], ..Default::default() };
        let placement = Placement { static_base: 0, runtime_base: 1000, mapping_spans: vec![AddrSpan { start: 1400, len: 20 }] };
        let options = ProbePlanOptions { max_probes: 5, include_global_writes: true, placement: Some(placement), ..Default::default() };
        let probes = plan_probes(&index, &options);
        assert_eq!(probes[0], ProbeSpec { trigger: Trigger::Transfer { at: coord_from_pc(Pc(0, 102)), kind: TransferKind::IndirectCall }, projections: vec![Projection::TransferTarget], mode: ProbeMode::Stream });
        assert_eq!(probes[1].trigger, Trigger::MemAccess { span: AddrSpan { start: 382, len: 4 }, access: AccessKind::Write });
        assert_eq!(probes[2].trigger, Trigger::MemAccess { span: AddrSpan { start: 1400, len: 2 }, access: AccessKind::Write });
        assert_eq!(probes[3].trigger, Trigger::MemAccess { span: AddrSpan { start: 1408, len: 2 }, access: AccessKind::Write });
        assert_eq!(probes[4].trigger, Trigger::MemAccess { span: AddrSpan { start: 1416, len: 2 }, access: AccessKind::Write });
    }
}
