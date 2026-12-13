//! Descriptive statistics over known direct calls, never callee preconditions.
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use ir_analysis::Pc;
use serde::Serialize;

use crate::{Access, CallArgValue, CallEdge, FunctionSummary, Index, globals};

const MAX_EDGES: usize = 1_000_000;

#[derive(Serialize)]
pub struct CallerReport {
    pub min_callers: usize,
    pub min_majority: f64,
    pub direct_sites: usize,
    pub truncated_callers: usize,
    pub groups_with_majority: usize,
    pub outlier_count: usize,
    pub outliers: Vec<Outlier>,
}

#[derive(Serialize)]
pub struct Outlier {
    pub callee: Pc,
    pub register: u16,
    pub callers: usize,
    pub supporting_callers: usize,
    pub majority_interval: (u64, u64),
    pub caller: Pc,
    pub call_pc: Pc,
    pub site_interval: (u64, u64),
}

// Sweep possible lower bounds from high to low. The kth smallest upper bound
// completes the narrowest interval covering k whole caller hulls at this low.
// Include all tied winners so a symmetric distribution doesn't pick a side.
fn majority(hulls: &mut [(u64, u64)], k: usize) -> Option<(u64, u64)> {
    if hulls.len() < k { return None; }
    hulls.sort_unstable();
    let mut highs = BinaryHeap::with_capacity(k);
    let mut best = None;
    for &(lo, hi) in hulls.iter().rev() {
        if highs.len() < k { highs.push(hi); }
        else if hi < highs.peek().copied()? { *highs.peek_mut()? = hi; }
        if highs.len() < k { continue; }
        let end = *highs.peek()?;
        let width = end - lo;
        best = Some(match best {
            Some((w, _, b)) if w == width => (w, lo, b),
            Some(old) if old.0 < width => old,
            _ => (width, lo, end),
        });
    }
    best.map(|(_, lo, hi)| (lo, hi))
}

// V21 stores an absolute interval only for exact constants. Frame addresses,
// forwarded parameters and loaded words are not the numeric offsets they carry.
fn constant(edge: &CallEdge, reg: u16) -> Option<u64> {
    let arg = edge.args.iter().find(|arg| arg.register == reg)?;
    let CallArgValue::Const { v } = arg.value else { return None; };
    Some(v)
}

/// One vote per distinct caller. Unknown sites prevent a vote but never reduce
/// the denominator. Cap examples only after computing the complete population.
pub fn outlier_callers(functions: &[FunctionSummary], min_callers: usize, min_majority: f64, limit: usize)
    -> Result<CallerReport, String> {
    if min_callers < 2 || !(min_majority > 0.5 && min_majority <= 1.0) {
        return Err("min_callers must be at least 2 and min_majority in (0.5, 1]".into());
    }
    let mut report = CallerReport { min_callers, min_majority, direct_sites: 0, truncated_callers: 0,
        groups_with_majority: 0, outlier_count: 0, outliers: Vec::new() };
    let mut incoming = BTreeMap::<Pc, Vec<(Pc, &CallEdge)>>::new();
    for f in functions {
        report.truncated_callers += usize::from(f.call_args_truncated);
        for edge in &f.calls {
            if !edge.kind.is_direct() { continue; }
            report.direct_sites += 1;
            if report.direct_sites > MAX_EDGES { return Err(format!("audit exceeds {MAX_EDGES} direct sites")); }
            incoming.entry(edge.target).or_default().push((f.entry, edge));
        }
    }
    let callees: BTreeMap<_, _> = functions.iter().filter(|f| f.failure.is_none() && incoming.contains_key(&f.entry))
        .map(|f| (f.entry, f)).collect();
    let mut hulls = Vec::new();
    for (callee, mut sites) in incoming {
        let Some(f) = callees.get(&callee) else { continue; };
        if sites.len() < min_callers { continue; }
        sites.sort_unstable_by_key(|&(caller, edge)| (caller, edge.source, edge.kind));
        let by_caller = || sites.chunk_by(|a, b| a.0 == b.0);
        let callers = by_caller().count();
        if callers < min_callers { continue; }
        // Compare ratios, not ceil(n*p): e.g. 0.55 * 100 rounds above 55.
        let floor = (callers as f64 * min_majority) as usize;
        let k = floor + usize::from(floor as f64 / (callers as f64) < min_majority);
        let registers: BTreeSet<_> = sites.iter().flat_map(|(_, edge)| &edge.args)
            .filter(|arg| matches!(arg.value, CallArgValue::Const { .. }))
            .map(|arg| arg.register).collect();
        for register in registers {
            if !f.inputs.contains(&register) { continue; }
            hulls.clear();
            hulls.extend(by_caller().filter_map(|group| group.iter().try_fold((u64::MAX, 0), |(lo, hi), (_, edge)| {
                let v = constant(edge, register)?;
                Some((lo.min(v), hi.max(v)))
            })));
            let Some((lo, hi)) = majority(&mut hulls, k) else { continue; };
            report.groups_with_majority += 1;
            let supporting_callers = hulls.iter().filter(|&&(a, b)| lo <= a && b <= hi).count();
            for &(caller, edge) in &sites {
                let Some(v) = constant(edge, register) else { continue; };
                if (lo..=hi).contains(&v) { continue; }
                report.outlier_count += 1;
                if report.outliers.len() < limit {
                    report.outliers.push(Outlier { callee, register, callers, supporting_callers,
                        majority_interval: (lo, hi), caller, call_pc: edge.source, site_interval: (v, v) });
                }
            }
        }
    }
    Ok(report)
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct RomTableCandidate {
    pub table_base: u64,
    pub function: Pc,
    pub site_pc: Option<Pc>,
    pub stride: u64,
    pub ptr_bits: u16,
    pub big_endian: bool,
    pub in_bounds_count: u64,
}

/// Collect indexed dispatch-table candidates (`ROM[base + idx * stride]`) from
/// indirect sites (excluding vtable slot loads) and linked dispatch tables.
pub fn rom_table_candidates(index: &Index, selected: &BTreeSet<Pc>) -> Vec<RomTableCandidate> {
    let isa = index.header.semantic_contract.isa.as_str();
    let (default_bits, default_be) = match isa {
        "mips" => (32u16, true),
        "gba" | "arm" => (32u16, false),
        _ => (64u16, false),
    };
    let default_stride = u64::from(default_bits / 8);
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for f in &index.functions {
        if !selected.is_empty() && !selected.contains(&f.entry) { continue; }
        let mut has_non_slot_indirect = false;
        let mut fallback_site_pc = None;
        let mut fallback_targets = 0u64;
        for site in f.indirect_sites.iter().flatten() {
            if site.evidence.slot.is_some() { continue; }
            has_non_slot_indirect = true;
            if fallback_site_pc.is_none() { fallback_site_pc = site.source; }
            fallback_targets = fallback_targets.max(site.targets.len() as u64);
            let Some(table_base) = site.location else { continue; };
            let matched = f.accesses.iter().find(|a| {
                !a.write && !a.cell && a.stride != 0 && (a.width == 32 || a.width == 64)
                    && globals::Form::validate(a).ok().is_some_and(|form| {
                        a.base == table_base || form.coordinate(a, a.offset) == table_base
                            || a.field_offset.is_some_and(|o| form.coordinate(a, o) == table_base)
                    })
            });
            let (stride, ptr_bits, in_bounds_count) = if let Some(a) = matched {
                let count = a.bounds.map_or(site.targets.len() as u64, |(_, hi)| hi.saturating_add(1));
                (a.stride.unsigned_abs().max(u64::from(a.width / 8)), a.width, count)
            } else {
                (default_stride, default_bits, site.targets.len() as u64)
            };
            let cand = RomTableCandidate {
                table_base, function: f.entry, site_pc: site.source, stride, ptr_bits,
                big_endian: default_be, in_bounds_count,
            };
            if seen.insert((cand.table_base, cand.function, cand.site_pc, cand.stride)) {
                out.push(cand);
            }
        }
        // Closed ROM jump/callback tables may clear `site.location` while keeping the strided read in `f.accesses`.
        let has_indirect = has_non_slot_indirect
            || f.calls.iter().any(|c| !c.kind.is_direct());
        if has_indirect {
            for a in &f.accesses {
                if a.write || a.cell || a.stride == 0 || a.width != default_bits { continue; }
                let Ok(form) = globals::Form::validate(a) else { continue; };
                let table_base = form.coordinate(a, a.field_offset.unwrap_or(a.offset));
                let stride = a.stride.unsigned_abs().max(u64::from(a.width / 8));
                let in_bounds_count = a.bounds.map_or(fallback_targets, |(_, hi)| hi.saturating_add(1));
                let cand = RomTableCandidate {
                    table_base, function: f.entry, site_pc: a.source.or(fallback_site_pc),
                    stride, ptr_bits: a.width, big_endian: default_be, in_bounds_count,
                };
                if !out.iter().any(|c| c.function == cand.function && c.table_base == cand.table_base && c.stride == cand.stride)
                    && seen.insert((cand.table_base, cand.function, cand.site_pc, cand.stride))
                {
                    out.push(cand);
                }
            }
        }
    }
    if selected.is_empty() {
        for table in &index.linked_dispatch {
            let stride = u64::from(table.bits / 8);
            if stride == 0 { continue; }
            let cand = RomTableCandidate {
                table_base: table.base, function: Pc(0, 0), site_pc: None, stride,
                ptr_bits: table.bits, big_endian: table.big_endian, in_bounds_count: table.targets.len() as u64,
            };
            if seen.insert((cand.table_base, cand.function, cand.site_pc, cand.stride)) {
                out.push(cand);
            }
        }
    }
    out.sort();
    out
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct DownstreamReader {
    pub function: Pc,
    pub name: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct BlastOverlap {
    pub global_base: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub global_name: Option<String>,
    pub global_span: (u64, u64),
    pub overlap_span: (u64, u64),
    pub write_sites: Vec<Option<Pc>>,
    pub downstream_readers: Vec<DownstreamReader>,
}

#[derive(Clone, Debug, Serialize)]
pub struct BlastRadiusReport {
    pub function: Pc,
    pub function_name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub site: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub index_range: Option<(u64, u64)>,
    pub writes_considered: usize,
    pub bounded_writes: usize,
    pub unbounded_writes: usize,
    pub overlap_count: usize,
    pub overlaps: Vec<BlastOverlap>,
}

fn layout_span(layout: &globals::Layout<'_>) -> Option<std::ops::Range<u128>> {
    if let Some(extent) = layout.extent {
        return Some(extent.bytes());
    }
    if !layout.direct_bytes.is_empty() {
        let start = layout.direct_bytes.first()?.start;
        let end = layout.direct_bytes.last()?.end;
        return (start < end).then_some(start..end);
    }
    if let Some(cell) = layout.cell {
        return Some(cell.storage());
    }
    let mut lo = u128::MAX;
    let mut hi = 0u128;
    for obs in layout.observations() {
        if let Some(prog) = obs.progression() {
            let env = prog.envelope();
            lo = lo.min(env.start);
            hi = hi.max(env.end);
        }
    }
    if lo < hi { Some(lo..hi) } else { Some(u128::from(layout.base)..u128::from(layout.base).saturating_add(1)) }
}

fn write_overlap(
    access: &Access, index_range: Option<(u64, u64)>, target: &std::ops::Range<u128>,
) -> Result<Option<(u64, u64)>, ()> {
    if access.cell { return Err(()); }
    let form = globals::Form::validate(access).map_err(|_| ())?;
    if access.stride == 0 {
        let start = u128::from(form.coordinate(access, access.offset));
        let width = u128::from(access.width.div_ceil(8));
        let end = (start + width).min(1u128 << 64);
        let ov_lo = start.max(target.start);
        let ov_hi = end.min(target.end);
        return Ok((ov_lo < ov_hi).then_some((ov_lo as u64, ov_hi.min(u128::from(u64::MAX)) as u64)));
    }
    let Some(bounds) = index_range.or(access.bounds) else { return Err(()); };
    let mut bounded = access.clone();
    bounded.bounds = Some(bounds);
    if let Some(prog) = form.progression(&bounded) {
        return Ok(prog.overlap_span(target));
    }
    // Modular-wrapping strided write: check small spans pointwise, else fail closed.
    let len = target.end.saturating_sub(target.start);
    if len > 4096 { return Err(()); }
    let mut first = None;
    let mut last = 0u64;
    for addr in target.start..target.end {
        let a = addr as u64;
        if form.strided_hits(&bounded, a) {
            first.get_or_insert(a);
            last = a;
        }
    }
    Ok(first.map(|lo| (lo, last.saturating_add(1))))
}

/// Intersect bounded write accesses of `function` (optionally filtered to `site`
/// and/or swept over `index_range`) against the whole-image global map, preserving
/// stride gaps and listing downstream readers of each overlapped global.
pub fn blast_radius(
    index: &Index, function: Pc, site: Option<Pc>, index_range: Option<(u64, u64)>, limit: usize,
) -> Result<BlastRadiusReport, String> {
    if index_range.is_some_and(|(lo, hi)| lo > hi) {
        return Err("index_range requires lo <= hi".into());
    }
    let Some(f) = index.functions.iter().find(|f| f.entry == function) else {
        return Err(format!("function {function} not found in index"));
    };
    let layouts = globals::synthesize(index)?;
    let object_names: BTreeMap<u64, &str> = index.objects.iter()
        .map(|obj| (obj.base, obj.name.as_str())).collect();
    let writes: Vec<&Access> = f.accesses.iter()
        .chain(f.delegated_accesses.iter().map(|d| &d.access))
        .filter(|a| a.write && site.is_none_or(|s| a.source == Some(s)))
        .collect();
    let mut report = BlastRadiusReport {
        function: f.entry, function_name: f.name.clone(), site, index_range,
        writes_considered: writes.len(), bounded_writes: 0, unbounded_writes: 0,
        overlap_count: 0, overlaps: Vec::new(),
    };
    struct HitAccum {
        name: Option<String>,
        ov_lo: u64,
        ov_hi: u64,
        write_sites: BTreeSet<Option<Pc>>,
        readers: BTreeSet<DownstreamReader>,
    }
    let mut hits: BTreeMap<(u64, u64, u64), HitAccum> = BTreeMap::new();
    for write in writes {
        let mut bounded = false;
        let mut unbounded = false;
        for layout in &layouts {
            let Some(span) = layout_span(layout) else { continue; };
            match write_overlap(write, index_range, &span) {
                Ok(Some((ov_lo, ov_hi))) => {
                    bounded = true;
                    let g_lo = span.start as u64;
                    let g_hi = span.end.min(u128::from(u64::MAX)) as u64;
                    let entry = hits.entry((layout.base, g_lo, g_hi)).or_insert_with(|| {
                        let name = object_names.get(&layout.base).map(|s| (*s).to_owned());
                        let readers = layout.observations().filter(|obs| !obs.access.write)
                            .map(|obs| DownstreamReader {
                                function: obs.function.entry, name: obs.function.name.clone(),
                            }).collect();
                        HitAccum { name, ov_lo, ov_hi, write_sites: BTreeSet::new(), readers }
                    });
                    entry.ov_lo = entry.ov_lo.min(ov_lo);
                    entry.ov_hi = entry.ov_hi.max(ov_hi);
                    entry.write_sites.insert(write.source);
                }
                Ok(None) => bounded = true,
                Err(()) => { unbounded = true; break; }
            }
        }
        if unbounded { report.unbounded_writes += 1; }
        else if bounded || layouts.is_empty() {
            if write.cell || (write.stride != 0 && index_range.or(write.bounds).is_none()) {
                report.unbounded_writes += 1;
            } else {
                report.bounded_writes += 1;
            }
        }
    }
    report.overlap_count = hits.len();
    for ((global_base, g_lo, g_hi), hit) in hits.into_iter().take(limit) {
        report.overlaps.push(BlastOverlap {
            global_base, global_name: hit.name, global_span: (g_lo, g_hi),
            overlap_span: (hit.ov_lo, hit.ov_hi),
            write_sites: hit.write_sites.into_iter().collect(),
            downstream_readers: hit.readers.into_iter().collect(),
        });
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CallSiteArg, EdgeKind};

    #[test]
    fn audit_majority_includes_whole_hulls_and_ties() {
        assert_eq!(majority(&mut [(4, 6), (5, 9), (0, 100), (7, 8)], 3), Some((4, 9)));
        assert_eq!(majority(&mut [(0, 0), (1, 1), (2, 2), (3, 3)], 3), Some((0, 3)));
        assert_eq!(majority(&mut [(0, u64::MAX), (0, 0)], 2), Some((0, u64::MAX)));
    }

    #[test]
    fn audit_counts_callers_not_sites_or_symbolic_offsets() -> Result<(), String> {
        let callee = Pc(1, 10);
        let mut rows = vec![FunctionSummary { entry: callee, inputs: vec![1], ..Default::default() }];
        for pc in 1..=4 {
            let v = if pc == 4 { 99 } else { pc };
            let calls = (0..if pc == 4 { 10 } else { 1 }).map(|i| CallEdge {
                target: callee, kind: EdgeKind::Direct, source: Pc(1, pc * 100 + i), reads: None, location: None,
                args: vec![CallSiteArg { register: 1, value: CallArgValue::Const { v } }],
            }).collect();
            rows.push(FunctionSummary { entry: Pc(1, pc), calls, ..Default::default() });
        }
        let report = outlier_callers(&rows, 4, 0.75, 1)?;
        assert_eq!((report.outlier_count, report.outliers.len()), (10, 1));
        assert_eq!(report.outliers[0].majority_interval, (1, 3));
        assert_eq!(report.outliers[0].call_pc, Pc(1, 400));
        assert_eq!(outlier_callers(&rows, 5, 0.75, 1)?.outlier_count, 0);
        rows[1].calls[0].args[0].value = CallArgValue::Frame { off: 1 };
        assert_eq!(outlier_callers(&rows, 4, 0.85, 1)?.groups_with_majority, 0);
        Ok(())
    }

    #[test]
    fn blast_radius_preserves_stride_gaps_and_attributes_readers() -> Result<(), String> {
        use crate::{IndirectRecord, ObjectName, SiteKind, SiteOrigin, Completeness};
        let writer_fn = Pc(1, 0x1000);
        let reader_fn = Pc(1, 0x2000);
        let make_access = |base, offset, stride, width, bounds, write, source| Access {
            base, offset, stride, width, address_bits: 32, arithmetic: "native".into(),
            bounds, write, cell: false, source: Some(source), field_offset: None, cell_width: None,
            guarded: false, index_kind: None, places: 0, type_hint: None,
        };
        let index = Index {
            objects: vec![
                ObjectName { base: 0x0200_0000, size: 16, name: "gTable".into(), ..Default::default() },
                ObjectName { base: 0x0200_0004, size: 4, name: "gGapUntouched".into(), ..Default::default() },
                ObjectName { base: 0x0200_0010, size: 8, name: "gAdjacent".into(), ..Default::default() },
            ],
            functions: vec![
                FunctionSummary {
                    entry: writer_fn,
                    name: "writer".into(),
                    accesses: vec![
                        // Stride 16, width 32 bits (4 bytes) -> touches 0x0200_0000..0x0200_0004,
                        // 0x0200_0010..0x0200_0014, 0x0200_0020..0x0200_0024 (NEVER touches gap at +4!).
                        make_access(0x0200_0000, 0, 16, 32, Some((0, 0)), true, Pc(1, 0x1010)),
                        // Unbounded strided write: must fail closed when no --index-range is supplied.
                        make_access(0x0200_0100, 0, 4, 32, None, true, Pc(1, 0x1020)),
                    ],
                    indirect_sites: Some(vec![IndirectRecord {
                        block: Some(0), source: Some(Pc(1, 0x1030)), kind: SiteKind::IndirectJump,
                        origin: SiteOrigin::Table, completeness: Completeness::Exhaustive,
                        location: Some(0x0800_1000), reason: None, targets: vec![Pc(1, 0x0800_0100)],
                        evidence: Default::default(),
                    }]),
                    ..Default::default()
                },
                FunctionSummary {
                    entry: reader_fn,
                    name: "reader".into(),
                    accesses: vec![
                        make_access(0x0200_0010, 0, 0, 32, None, false, Pc(1, 0x2010)),
                    ],
                    ..Default::default()
                },
            ],
            ..Default::default()
        };
        // Sweep site 0x1010 with OOB index range 0..=2 -> hits gTable & gAdjacent, NOT gGapUntouched!
        let report = blast_radius(&index, writer_fn, Some(Pc(1, 0x1010)), Some((0, 2)), 16)?;
        assert_eq!((report.writes_considered, report.bounded_writes, report.unbounded_writes), (1, 1, 0));
        assert_eq!(report.overlap_count, 2);
        assert_eq!(report.overlaps[0].global_name.as_deref(), Some("gTable"));
        assert_eq!(report.overlaps[0].overlap_span, (0x0200_0000, 0x0200_0004));
        assert_eq!(report.overlaps[1].global_name.as_deref(), Some("gAdjacent"));
        assert_eq!(report.overlaps[1].overlap_span, (0x0200_0010, 0x0200_0014));
        assert_eq!(report.overlaps[1].downstream_readers.len(), 1);
        assert_eq!(report.overlaps[1].downstream_readers[0].name, "reader");
        // Without --index-range, the unbounded write at 0x1020 must fail closed.
        let unbounded = blast_radius(&index, writer_fn, Some(Pc(1, 0x1020)), None, 16)?;
        assert_eq!((unbounded.bounded_writes, unbounded.unbounded_writes, unbounded.overlap_count), (0, 1, 0));
        // ROM table candidate collection picks up 0x0800_1000.
        let tables = rom_table_candidates(&index, &BTreeSet::new());
        assert_eq!(tables.len(), 1);
        assert_eq!((tables[0].table_base, tables[0].in_bounds_count), (0x0800_1000, 1));
        Ok(())
    }
}
