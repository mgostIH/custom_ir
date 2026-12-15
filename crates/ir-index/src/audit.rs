//! Descriptive statistics over known direct calls, never callee preconditions.
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use ir_analysis::Pc;
use serde::Serialize;

use crate::{Access, CallArgValue, CallEdge, Index, globals};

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
    pub register_name: String,
    pub argument_group: &'static str,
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
pub fn outlier_callers(index: &Index, min_callers: usize, min_majority: f64, limit: usize, exclude_pointers: bool)
    -> Result<CallerReport, String> {
    if min_callers < 2 || !(min_majority > 0.5 && min_majority <= 1.0) {
        return Err("min_callers must be at least 2 and min_majority in (0.5, 1]".into());
    }
    let mut report = CallerReport { min_callers, min_majority, direct_sites: 0, truncated_callers: 0,
        groups_with_majority: 0, outlier_count: 0, outliers: Vec::new() };
    let functions = &index.functions;
    let model = crate::query::register_model(&index.header);
    let semantic = &index.header.semantic_contract;
    let entries: BTreeSet<_> = functions.iter().filter(|f| f.failure.is_none() && f.blocks != 0 && !f.declared_here)
        .map(|f| f.entry.1).collect();
    let pointer = |v: u64| {
        let pc = match semantic.isa.as_str() {
            "gba" => v & !1,
            "mips" if v <= u64::from(u32::MAX) => v as i32 as i64 as u64,
            _ => v,
        };
        let i = semantic.code_ranges.partition_point(|&(start, _)| start <= pc);
        if entries.contains(&pc) || i > 0 && pc < semantic.code_ranges[i - 1].1 { 1 }
        else if pc != 0 && crate::GlobalRegion::containing(&semantic.memory_regions, pc).is_some() { 2 }
        else { 0 }
    };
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
            let kinds = sites.iter().filter_map(|(_, edge)| constant(edge, register)).fold(0, |mask, v| mask | pointer(v));
            let argument_group = match kinds {
                1 => "code_pointer", 2 => "data_pointer", 3 => "mixed_pointer", _ => "scalar",
            };
            if exclude_pointers && kinds != 0 { continue; }
            report.groups_with_majority += 1;
            let supporting_callers = hulls.iter().filter(|&&(a, b)| lo <= a && b <= hi).count();
            for &(caller, edge) in &sites {
                let Some(v) = constant(edge, register) else { continue; };
                if (lo..=hi).contains(&v) { continue; }
                report.outlier_count += 1;
                if report.outliers.len() < limit {
                    let register_name = model.and_then(|(lifter, _)| lifter.register(ir_core::ast::RegId(register)))
                        .map_or_else(|| format!("r{register}"), |desc| desc.name.to_owned());
                    report.outliers.push(Outlier { callee, register, register_name, argument_group, callers, supporting_callers,
                        majority_interval: (lo, hi), caller, call_pc: edge.source, site_interval: (v, v) });
                }
            }
        }
    }
    Ok(report)
}

const MAX_BLAST_WORK: usize = 1_000_000;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct RomTableCandidate {
    pub table_base: u64,
    pub function: Pc,
    pub site_pc: Option<Pc>,
    pub stride: u64,
    pub ptr_bits: u16,
    pub big_endian: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub in_bounds_range: Option<(u64, u64)>,
    pub local_guard_upper: Option<u64>,
    pub caller_bound: Option<CallerBound>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct CallerBound {
    pub register: u16,
    pub upper: u64,
    pub callers_closed: bool,
    /// Without a producer PC the association is a unique table geometry
    /// hypothesis only, never a proof that a transfer is guarded.
    pub exact_producer: bool,
}

fn caller_bound(row: &crate::FunctionSummary, reads: &[(&Access,u64)], site: &crate::IndirectRecord,
    word: u16, native: u16) -> Option<CallerBound> {
    let c = row.caller_ranges.as_ref()?;
    let (read, exact_producer) = if let Some((a,_)) = load_witness(row,site,word,native) {
        (a,true)
    } else {
        if site.evidence.load_source.is_some() || site.evidence.slot.is_some()
            || !matches!(site.origin,crate::SiteOrigin::Table | crate::SiteOrigin::TableRun) { return None; }
        let (a,_,_) = find_matching_table_read(reads,site.location?,None)?;
        (a,false)
    };
    let register = read.index_register?;
    let fact = c.registers.iter().find(|f| f.register == register)?;
    Some(CallerBound { register, upper: fact.unsigned.1, callers_closed: c.callers_closed, exact_producer })
}

fn matches_table_location(a: &Access, coord: u64, table_base: u64) -> Option<u64> {
    if coord == table_base {
        return Some(coord);
    }
    if let Some((lo, _)) = a.bounds
        && lo > 0
        && a.stride > 0
        && lo.checked_mul(a.stride as u64).and_then(|off| coord.checked_add(off)) == Some(table_base)
    {
        return Some(coord);
    }
    None
}

pub(crate) fn pointer_widths(isa: &str) -> (u16, u16) {
    match isa { "mips" => (32, 64), "gba" | "arm" => (32, 32), _ => (64, 64) }
}

/// The transfer PC is not a producer witness. A bundled instruction may
/// produce multiple reads; a PC alone cannot select one of them.
pub(crate) fn load_witness<'a>(row: &'a crate::FunctionSummary, site: &crate::IndirectRecord, word: u16, native: u16)
    -> Option<(&'a Access, u64)> {
    let source = site.evidence.load_source?;
    if source.0 != row.entry.0 || site.evidence.slot.is_some() { return None; }
    let mut reads = row.accesses.iter().filter(|a| !a.write && a.source == Some(source));
    let a = reads.next()?;
    if reads.next().is_some() || a.cell || a.stride <= 0 || a.width != word && a.width != native { return None; }
    let coord = globals::Form::validate(a).ok()?.coordinate(a, a.offset);
    if let Some(base) = site.location { matches_table_location(a, coord, base)?; }
    Some((a, coord))
}

fn find_matching_table_read<'a>(
    reads: &'a [(&'a Access, u64)], table_base: u64, load: Option<Pc>,
) -> Option<(&'a Access, u64, Option<u64>)> {
    let mut matches = reads.iter().filter_map(|&(a, coord)| {
        matches_table_location(a, coord, table_base).map(|base| (a, base))
    });
    let mut exact = matches.clone().filter(|(a, _)| load.is_some() && a.source == load);
    if let Some((a, base)) = exact.next() {
        return exact.next().is_none().then_some((a, base, a.local_guard_upper));
    }
    // A unique base can nominate geometry, never a branch certificate.
    let (a, base) = matches.next()?;
    matches.next().is_none().then_some((a, base, None))
}

/// Collect indexed dispatch-table candidates (`ROM[base + idx * stride]`) that carry
/// an explicit non-slot indirect-site witness and positive stride geometry.
/// Missing index bounds are preserved as `None` (never synthesized from target counts).
/// Caller bounds require matching numeric assumptions and image admission;
/// the table geometry and raw probes remain available without them.
pub fn rom_table_candidates(index: &Index, selected: &BTreeSet<Pc>, numeric_admitted: bool) -> Vec<RomTableCandidate> {
    let isa = index.header.semantic_contract.isa.as_str();
    let (default_bits, native_bits) = pointer_widths(isa);
    let default_be = isa == "mips";
    let default_stride = u64::from(default_bits / 8);
    // Every producer must exclude an index before we call it locally
    // guarded. Missing evidence dominates, otherwise the weakest bound wins.
    let mut candidates = BTreeMap::new();
    let mut record = |key, guard: Option<u64>, caller: Option<CallerBound>| {
        candidates.entry(key).and_modify(|(prior, bound): &mut (Option<u64>,Option<CallerBound>)| {
            *prior = prior.zip(guard).map(|(a, b)| a.max(b));
            if *bound != caller { *bound = None; }
        }).or_insert((guard,caller));
    };
    for f in &index.functions {
        if !selected.is_empty() && !selected.contains(&f.entry) { continue; }
        let bounded_ptr_reads: Vec<(&Access, u64)> = f.accesses.iter().filter_map(|a| {
            if a.write || a.cell || a.stride <= 0 || a.width != default_bits && a.width != native_bits { return None; }
            let form = globals::Form::validate(a).ok()?;
            Some((a, form.coordinate(a, a.offset)))
        }).collect();
        for edge in &f.calls {
            if edge.kind != crate::EdgeKind::IndirectTable { continue; }
            let Some(table_base) = edge.location else { continue; };
            let mut transfers = f.indirect_sites.iter().flatten().filter(|site| site.source == Some(edge.source) && site.location == Some(table_base));
            let transfer = transfers.next().filter(|_| transfers.next().is_none());
            let load = transfer.and_then(|site| load_witness(f, site, default_bits, native_bits)).and_then(|(a, _)| a.source);
            let (base, stride, ptr_bits, in_bounds_range, local_guard_upper) = match find_matching_table_read(&bounded_ptr_reads, table_base, load) {
                Some((a, coord, guard)) => (coord, a.stride as u64, a.width, a.bounds, guard),
                None => (table_base, default_stride, default_bits, None, None),
            };
            if stride == 0 { continue; }
            let caller = transfer.filter(|_| numeric_admitted).and_then(|s| caller_bound(f,&bounded_ptr_reads,s,default_bits,native_bits));
            record((base, f.entry, Some(edge.source), stride, ptr_bits, in_bounds_range), local_guard_upper,caller);
        }
        for site in f.indirect_sites.iter().flatten() {
            if site.evidence.slot.is_some() { continue; }
            let load = load_witness(f, site, default_bits, native_bits);
            let (table_base, stride, ptr_bits, in_bounds_range, local_guard_upper) = if let Some((a, coord)) = load {
                (coord, a.stride as u64, a.width, a.bounds, a.local_guard_upper)
            } else if let Some(base) = site.location {
                match find_matching_table_read(&bounded_ptr_reads, base, None) {
                    Some((a, coord, _)) => (coord, a.stride as u64, a.width, a.bounds, None),
                    None => (base, default_stride, default_bits, None, None),
                }
            } else { continue };
            if stride == 0 { continue; }
            record((table_base, f.entry, site.source, stride, ptr_bits, in_bounds_range), local_guard_upper,
                if numeric_admitted { caller_bound(f,&bounded_ptr_reads,site,default_bits,native_bits) } else { None });
        }
    }
    candidates.into_iter().map(|((table_base, function, site_pc, stride, ptr_bits, in_bounds_range), (local_guard_upper,caller_bound))| {
        RomTableCandidate { table_base, function, site_pc, stride, ptr_bits, big_endian: default_be, in_bounds_range, local_guard_upper, caller_bound }
    }).collect()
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
    /// Inclusive `[first_byte, last_byte]` display envelope of the global layout.
    pub global_envelope_inclusive: (u64, u64),
    /// Exact inclusive `[first_byte, last_byte]` overlap of intersecting written bytes.
    pub overlap_inclusive: (u64, u64),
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
    /// Layout evidence omitted bytes, e.g. a wrapping or cross-bank reader.
    /// A negative result is not a disjointness proof when this is nonzero.
    pub incomplete_observations: usize,
    pub unlisted_writes: usize,
    pub delegation_truncated: bool,
    pub work_truncated: bool,
    pub overlap_count: usize,
    pub overlaps: Vec<BlastOverlap>,
}

enum WriteFootprint {
    Direct(std::ops::Range<u128>),
    Strided(globals::Progression),
    Wrapped(Vec<globals::Progression>),
}

fn classify_write(access: &Access, index_range: Option<(u64, u64)>, regions: &[crate::GlobalRegion]) -> Option<WriteFootprint> {
    let mut bounded;
    let access = if access.stride != 0 && index_range.is_some() {
        bounded = access.clone();
        bounded.bounds = index_range;
        bounded.local_guard_upper = None;
        &bounded
    } else { access };
    let form = globals::Form::validate(access).ok()?;
    if access.cell { return None; }
    if access.stride == 0 {
        let start = form.coordinate(access, access.offset);
        if !globals::split_bytes(start, access.width, regions, |_, _| {}) { return None; }
        // Each layout is intersected independently; keep the entire write,
        // not just the portion attributed to its first byte's region.
        return Some(WriteFootprint::Direct(u128::from(start)..u128::from(start) + u128::from(access.width.div_ceil(8))));
    }
    if let Some(full) = form.progression(access) {
        return full.split(form.coordinate(access, access.offset), regions, |_, _| {}).then_some(WriteFootprint::Strided(full));
    }
    let mut runs = Vec::new();
    let mut covered = true;
    let complete = form.runs(access, |run| {
        covered &= run.split(run.envelope().start as u64, regions, |_, _| {});
        runs.push(run);
    });
    (complete && covered).then_some(WriteFootprint::Wrapped(runs))
}

enum OverlapErr {
    Unsupported,
    BudgetExceeded,
}

fn charge_work(work: &mut usize, amount: usize) -> Result<(), OverlapErr> {
    *work = work.saturating_add(amount);
    if *work > MAX_BLAST_WORK { Err(OverlapErr::BudgetExceeded) } else { Ok(()) }
}

/// Join only actual intersections, not the envelope between the high and
/// low runs. An incomplete pair still invalidates this write atomically.
fn intersect_runs(
    runs: &[globals::Progression], work: &mut usize,
    mut intersection: impl FnMut(globals::Progression, &mut usize) -> Result<Option<(u64, u64)>, OverlapErr>,
) -> Result<Option<(u64, u64)>, OverlapErr> {
    charge_work(work, runs.len())?;
    let mut hits = None;
    for &run in runs {
        if let Some((lo, hi)) = intersection(run, work)? {
            hits = Some(hits.map_or((lo, hi), |(a, b): (u64, u64)| (a.min(lo), b.max(hi))));
        }
    }
    Ok(hits)
}

fn footprint_range_overlap(
    fp: &WriteFootprint, target: &std::ops::Range<u128>, work: &mut usize,
) -> Result<Option<(u64, u64)>, OverlapErr> {
    if target.start >= target.end { return Ok(None); }
    charge_work(work, 1)?;
    match fp {
        WriteFootprint::Direct(r) => {
            let lo = r.start.max(target.start);
            let hi = r.end.min(target.end);
            Ok((lo < hi).then_some((lo as u64, (hi - 1) as u64)))
        }
        WriteFootprint::Strided(prog) => Ok(prog.overlap_inclusive(target)),
        WriteFootprint::Wrapped(runs) => intersect_runs(runs, work, |run, _| Ok(run.overlap_inclusive(target))),
    }
}

fn footprint_obs_overlap(
    fp: &WriteFootprint, obs: &globals::Observation<'_>, work: &mut usize,
) -> Result<Option<(u64, u64)>, OverlapErr> {
    charge_work(work, 1)?;
    if let Some(bytes) = obs.bytes() {
        return footprint_range_overlap(fp, &bytes, work);
    }
    let intersect_progression = |other_prog: globals::Progression, work: &mut usize| {
        let intersect = |prog: globals::Progression, work: &mut usize| {
            prog.overlap_progression(other_prog, work, MAX_BLAST_WORK).map_err(|exhausted| {
                if exhausted { OverlapErr::BudgetExceeded } else { OverlapErr::Unsupported }
            })
        };
        match fp {
            WriteFootprint::Direct(r) => Ok(other_prog.overlap_inclusive(r)),
            WriteFootprint::Strided(prog) => intersect(*prog, work),
            WriteFootprint::Wrapped(runs) => intersect_runs(runs, work, intersect),
        }
    };
    if let Some(other_prog) = obs.progression() { return intersect_progression(other_prog, work); }
    if let globals::Coordinate::Cell(cell) = obs.coordinate {
        return footprint_range_overlap(fp, &cell.storage(), work);
    }
    // Bounded modular/wrapping strided observation: test exact hit per written byte for direct writes;
    // fail closed (Unsupported) for bounded geometries we cannot intersect exactly.
    if obs.access.stride != 0 {
        if obs.access.bounds.is_none() {
            return Ok(None);
        }
        let Ok(form) = globals::Form::validate(obs.access) else { return Err(OverlapErr::Unsupported); };
        if let WriteFootprint::Direct(r) = fp {
            let span = r.end.saturating_sub(r.start);
            let inner = span.saturating_mul(u128::from(obs.access.width.div_ceil(8)).max(1));
            if inner > 4096 { return Err(OverlapErr::Unsupported); }
            charge_work(work, inner as usize)?;
            let mut first = None;
            let mut last = 0u64;
            for addr in r.start..r.end {
                let a = addr as u64;
                if form.strided_hits(obs.access, a) {
                    first.get_or_insert(a);
                    last = a;
                }
            }
            return Ok(first.map(|lo| (lo, last)));
        }
        // Without a region map the layout keeps one source witness even
        // across wrap. Split only for intersection, not for witness counts.
        let mut runs = Vec::new();
        if !form.runs(obs.access, |run| runs.push(run)) { return Err(OverlapErr::Unsupported); }
        return intersect_runs(&runs, work, intersect_progression);
    }
    Err(OverlapErr::Unsupported)
}

fn layout_envelope(layout: &globals::Layout<'_>) -> Option<(u64, u64)> {
    let mut lo = u128::MAX;
    let mut hi = 0u128;
    let mut include = |r: std::ops::Range<u128>| {
        if r.start < r.end {
            lo = lo.min(r.start);
            hi = hi.max(r.end);
        }
    };
    if let Some(extent) = layout.extent {
        include(extent.bytes());
    }
    if let (Some(first), Some(last)) = (layout.direct_bytes.first(), layout.direct_bytes.last()) {
        include(first.start..last.end);
    }
    if let Some(cell) = layout.cell {
        include(cell.storage());
    }
    for obs in layout.observations() {
        if let Some(prog) = obs.progression() {
            include(prog.envelope());
        }
    }
    if lo < hi { Some((lo as u64, (hi - 1) as u64)) } else { Some((layout.base, layout.base)) }
}

/// Intersect bounded write accesses of `function` (optionally filtered to `site`
/// and/or swept over `index_range`) against the whole-image global map, preserving
/// sparse strided gaps on both writers and readers, staging per-write hits atomically
/// (fail-closed), and disclosing unlisted writes and delegation truncation.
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
    let unlisted_writes = f.unlisted.entry[1] as usize
        + f.unlisted.frame[1] as usize
        + f.unlisted.other[1] as usize;
    let regions = &index.header.semantic_contract.memory_regions;
    let incomplete_observations = index.functions.iter().flat_map(|row| row.accesses.iter()
        .chain(row.delegated_accesses.iter().map(|d| &d.access))).filter(|a| {
            !a.cell && !globals::clipped(a, regions, |_| {})
        }).count();
    let mut report = BlastRadiusReport {
        function: f.entry, function_name: f.name.clone(), site, index_range,
        writes_considered: writes.len(), bounded_writes: 0, unbounded_writes: 0, incomplete_observations,
        unlisted_writes, delegation_truncated: f.delegation_truncated,
        work_truncated: false, overlap_count: 0, overlaps: Vec::new(),
    };
    struct HitAccum {
        global_base: u64,
        name: Option<String>,
        env_lo: u64,
        env_hi: u64,
        ov_lo: u64,
        ov_hi: u64,
        write_sites: BTreeSet<Option<Pc>>,
        readers: BTreeSet<DownstreamReader>,
    }
    struct StagedHit {
        layout_idx: usize,
        global_base: u64,
        env_lo: u64,
        env_hi: u64,
        ov_lo: u64,
        ov_hi: u64,
        readers: BTreeSet<DownstreamReader>,
    }
    let envelopes: Vec<_> = layouts.iter().map(|layout| {
        let (lo, hi) = layout_envelope(layout)?;
        if regions.is_empty() { return Some((lo, hi)); }
        let region = crate::GlobalRegion::containing(regions, layout.base)?;
        Some((lo.max(region.start), hi.min(region.end - 1)))
    }).collect();
    let mut hits: BTreeMap<usize, HitAccum> = BTreeMap::new();
    let mut work = 0usize;
    'writes: for write in writes {
        let Some(fp) = classify_write(write, index_range, regions) else {
            report.unbounded_writes += 1;
            continue;
        };
        // Only a mapped, clipped footprint admits envelope rejection. The
        // no-map path still has to test modular observations across wrap.
        let write_bytes = match &fp {
            WriteFootprint::Direct(range) => Some(range.clone()),
            WriteFootprint::Strided(prog) => Some(prog.envelope()),
            WriteFootprint::Wrapped(..) => None,
        };
        let mut staged: Vec<StagedHit> = Vec::new();
        let mut failed = false;
        for (layout_idx, layout) in layouts.iter().enumerate() {
            if charge_work(&mut work, 1).is_err() {
                report.work_truncated = true;
                break 'writes;
            }
            let Some((env_lo, env_hi)) = envelopes[layout_idx] else { continue; };
            if !regions.is_empty() && write_bytes.as_ref().is_some_and(|r|
                r.end <= u128::from(env_lo) || r.start > u128::from(env_hi)) { continue; }
            let mut hit_lo = u64::MAX;
            let mut hit_hi = 0u64;
            let mut touched = false;
            // Intersect the union of ALL footprints belonging to this layout (extent, direct spans,
            // pointer cell, AND strided/modular observations).
            if let Some(extent) = layout.extent {
                match footprint_range_overlap(&fp, &extent.bytes(), &mut work) {
                    Ok(Some((lo, hi))) => { touched = true; hit_lo = hit_lo.min(lo); hit_hi = hit_hi.max(hi); }
                    Ok(None) => {}
                    Err(OverlapErr::BudgetExceeded) => { report.work_truncated = true; break 'writes; }
                    Err(OverlapErr::Unsupported) => { failed = true; break; }
                }
            }
            for span in &layout.direct_bytes {
                match footprint_range_overlap(&fp, span, &mut work) {
                    Ok(Some((lo, hi))) => { touched = true; hit_lo = hit_lo.min(lo); hit_hi = hit_hi.max(hi); }
                    Ok(None) => {}
                    Err(OverlapErr::BudgetExceeded) => { report.work_truncated = true; break 'writes; }
                    Err(OverlapErr::Unsupported) => { failed = true; break; }
                }
            }
            if failed { break; }
            if let Some(cell) = layout.cell {
                match footprint_range_overlap(&fp, &cell.storage(), &mut work) {
                    Ok(Some((lo, hi))) => { touched = true; hit_lo = hit_lo.min(lo); hit_hi = hit_hi.max(hi); }
                    Ok(None) => {}
                    Err(OverlapErr::BudgetExceeded) => { report.work_truncated = true; break 'writes; }
                    Err(OverlapErr::Unsupported) => { failed = true; break; }
                }
            }
            for obs in layout.observations() {
                if charge_work(&mut work, 1).is_err() {
                    report.work_truncated = true;
                    break 'writes;
                }
                // Direct observations are already represented in `layout.direct_bytes`.
                if obs.bytes().is_some() && !layout.direct_bytes.is_empty() { continue; }
                if layout.cell.is_some() && matches!(obs.coordinate, globals::Coordinate::Cell(_)) { continue; }
                match footprint_obs_overlap(&fp, obs, &mut work) {
                    Ok(Some((lo, hi))) => { touched = true; hit_lo = hit_lo.min(lo); hit_hi = hit_hi.max(hi); }
                    Ok(None) => {}
                    Err(OverlapErr::BudgetExceeded) => { report.work_truncated = true; break 'writes; }
                    Err(OverlapErr::Unsupported) => { failed = true; break; }
                }
            }
            if failed { break; }
            if !touched { continue; }
            // Attribute ONLY readers whose actual read observation intersects this write.
            let mut readers = BTreeSet::new();
            for obs in layout.observations() {
                if charge_work(&mut work, 1).is_err() {
                    report.work_truncated = true;
                    break 'writes;
                }
                if obs.access.write { continue; }
                match footprint_obs_overlap(&fp, obs, &mut work) {
                    Ok(Some(_)) => {
                        readers.insert(DownstreamReader {
                            function: obs.function.entry, name: obs.function.name.clone(),
                        });
                    }
                    Ok(None) => {}
                    Err(OverlapErr::BudgetExceeded) => { report.work_truncated = true; break 'writes; }
                    Err(OverlapErr::Unsupported) => { failed = true; break; }
                }
            }
            if failed { break; }
            staged.push(StagedHit {
                layout_idx, global_base: layout.base,
                env_lo: env_lo.min(hit_lo), env_hi: env_hi.max(hit_hi),
                ov_lo: hit_lo, ov_hi: hit_hi, readers,
            });
        }
        if failed {
            // Atomic fail-closed: discard ALL staged hits for this write.
            report.unbounded_writes += 1;
            continue;
        }
        report.bounded_writes += 1;
        for StagedHit { layout_idx, global_base, env_lo, env_hi, ov_lo, ov_hi, readers } in staged {
            let entry = hits.entry(layout_idx).or_insert_with(|| HitAccum {
                global_base,
                name: object_names.get(&global_base).map(|s| (*s).to_owned()),
                env_lo, env_hi, ov_lo, ov_hi, write_sites: BTreeSet::new(), readers: BTreeSet::new(),
            });
            entry.env_lo = entry.env_lo.min(env_lo);
            entry.env_hi = entry.env_hi.max(env_hi);
            entry.ov_lo = entry.ov_lo.min(ov_lo);
            entry.ov_hi = entry.ov_hi.max(ov_hi);
            entry.write_sites.insert(write.source);
            entry.readers.extend(readers);
        }
    }
    report.overlap_count = hits.len();
    let mut rows: Vec<HitAccum> = hits.into_values().collect();
    rows.sort_by_key(|h| (h.global_base, h.env_lo, h.env_hi));
    for hit in rows.into_iter().take(limit) {
        report.overlaps.push(BlastOverlap {
            global_base: hit.global_base, global_name: hit.name,
            global_envelope_inclusive: (hit.env_lo, hit.env_hi),
            overlap_inclusive: (hit.ov_lo, hit.ov_hi),
            write_sites: hit.write_sites.into_iter().collect(),
            downstream_readers: hit.readers.into_iter().collect(),
        });
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CallSiteArg, EdgeKind, FunctionSummary};

    mod concrete_oracle;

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
        let mut index = Index { functions: rows, ..Default::default() };
        let report = outlier_callers(&index, 4, 0.75, 1, false)?;
        assert_eq!((report.outlier_count, report.outliers.len()), (10, 1));
        assert_eq!(report.outliers[0].majority_interval, (1, 3));
        assert_eq!(report.outliers[0].call_pc, Pc(1, 400));
        assert_eq!(outlier_callers(&index, 5, 0.75, 1, false)?.outlier_count, 0);
        index.header.semantic_contract.code_ranges.push((90, 100));
        assert_eq!(outlier_callers(&index, 4, 0.75, 1, false)?.outliers[0].argument_group, "code_pointer");
        assert_eq!(outlier_callers(&index, 4, 0.75, 1, true)?.outlier_count, 0);
        index.header.semantic_contract.code_ranges.clear();
        index.header.semantic_contract.memory_regions.push(crate::GlobalRegion { start: 90, end: 100 });
        assert_eq!(outlier_callers(&index, 4, 0.75, 1, false)?.outliers[0].argument_group, "data_pointer");
        index.header.semantic_contract.isa = "mips".into();
        let pc = 0xffff_ffff_8000_4200;
        index.header.semantic_contract.memory_regions = vec![crate::GlobalRegion { start: pc, end: pc + 0x100 }];
        index.functions.push(FunctionSummary { entry: Pc(0, pc), blocks: 1, ..Default::default() });
        for e in &mut index.functions[4].calls { e.args[0].value = CallArgValue::Const { v: 0x8000_4200 }; }
        assert_eq!(outlier_callers(&index, 4, 0.75, 1, false)?.outliers[0].argument_group, "code_pointer");
        index.functions[1].calls[0].args[0].value = CallArgValue::Frame { off: 1 };
        assert_eq!(outlier_callers(&index, 4, 0.85, 1, false)?.groups_with_majority, 0);
        Ok(())
    }

    #[test]
    fn guards_require_the_pointer_producing_instruction_and_valid_wire_geometry() {
        let read = Access { base: 0x2000, width: 64, address_bits: 64, arithmetic: "native".into(),
            stride: 8, index_kind: Some("value".into()), bounds: Some((0, 3)), source: Some(Pc(0, 12)),
            local_guard_upper: Some(3), ..Default::default() };
        let mut idx = Index::default();
        idx.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), "x86", arch_x86::SYSV.name, Default::default());
        let site = crate::IndirectRecord { source: read.source, block: Some(0), kind: crate::SiteKind::IndirectJump,
            origin: crate::SiteOrigin::Table, completeness: crate::Completeness::Open, location: Some(read.base),
            reason: None, targets: vec![], evidence: Default::default() };
        idx.functions.push(FunctionSummary { blocks: 1, accesses: vec![read.clone()], indirect_sites: Some(vec![site]),
            direct_globals: crate::GlobalFootprint::unknown(), transitive_globals: crate::GlobalFootprint::unknown(), ..Default::default() });
        let guard = |idx: &Index| rom_table_candidates(idx, &BTreeSet::new(), true)[0].local_guard_upper;
        assert_eq!(guard(&idx), None, "no fallback to a coincident transfer PC");
        idx.functions[0].indirect_sites.as_mut().expect("site")[0].evidence.load_source = read.source;
        assert_eq!(guard(&idx), Some(3));
        idx.validate(1).expect("unique load");
        for other in [None, Some(7)] {
            let mut pair = idx.clone();
            let row = &mut pair.functions[0];
            let source = Some(Pc(0, 8));
            row.accesses.push(Access { source, local_guard_upper: other, ..read.clone() });
            let sites = row.indirect_sites.as_mut().expect("sites");
            let mut second = sites[0].clone();
            second.evidence.load_source = source;
            sites.push(second);
            for _ in 0..2 {
                let result = rom_table_candidates(&pair, &BTreeSet::new(), true);
                assert_eq!(result.len(), 1);
                assert_eq!(result[0].local_guard_upper, other);
                pair.functions[0].indirect_sites.as_mut().expect("sites").reverse();
            }
        }
        for extra in [Access { base: 0x3000, ..read.clone() }, Access { width: 8, local_guard_upper: None, ..read.clone() }] {
            idx.functions[0].accesses.push(extra);
            assert_eq!(guard(&idx), None);
            assert!(idx.validate(1).is_err());
            idx.functions[0].accesses.pop();
        }
        idx.functions[0].indirect_sites.as_mut().expect("site")[0].evidence.load_source = Some(Pc(0, 16));
        assert!(idx.validate(1).is_err());
        let reads = [(&read, read.base)];
        assert_eq!(find_matching_table_read(&reads, read.base, Some(Pc(0, 16))).expect("geometry").2, None);
        assert_eq!(find_matching_table_read(&reads, read.base, read.source).expect("load").2, Some(3));
        for invalid in [Access { write: true, ..read.clone() }, Access { stride: 0, ..read.clone() },
            Access { bounds: None, ..read.clone() }, Access { local_guard_upper: Some(2), ..read.clone() },
            Access { source: None, ..read.clone() }] {
            let mut idx = Index { header: crate::Header { semantic_contract: crate::SemanticContract::new(
                &"a".repeat(40), "x86", arch_x86::SYSV.name, Default::default()), ..Default::default() }, ..Default::default() };
            idx.functions.push(FunctionSummary { accesses: vec![read.clone()], direct_globals: crate::GlobalFootprint::unknown(),
                transitive_globals: crate::GlobalFootprint::unknown(), ..Default::default() });
            let mut bytes = vec![];
            idx.write(&mut bytes).expect("write");
            Index::read(bytes.as_slice()).expect("valid guard");
            let text = String::from_utf8(bytes).expect("archive").replace(&serde_json::to_string(&read).expect("read"),
                &serde_json::to_string(&invalid).expect("malformed read"));
            assert!(Index::read(text.as_bytes()).is_err(), "{invalid:?}");
        }
    }

    #[test]
    fn blast_does_not_attribute_a_distant_bank_to_a_strided_base() -> Result<(), String> {
        let mut index = Index::default();
        index.header.semantic_contract.memory_regions = crate::GlobalRegion::gba().to_vec();
        let access = |base, stride, bounds, write| Access { base, stride, bounds, write, width: 32,
            address_bits: 32, arithmetic: "native".into(), ..Default::default() };
        index.functions = vec![
            FunctionSummary { entry: Pc(0, 1), accesses: vec![access(0x0300_0010, 0, None, true)], ..Default::default() },
            FunctionSummary { entry: Pc(0, 2), accesses: vec![
                access(0x0200_0010, 4, Some((0, 0x0040_0004)), false),
                access(0x02ff_0010, 4, Some((0, 0x0001_0000)), false),
                access(0xffff_fff0, 4, Some((0, 0x0100_0000)), false),
            ], ..Default::default() },
        ];
        let report = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!(report.overlap_count, 1);
        assert_eq!(report.overlaps[0].global_envelope_inclusive, (0x0300_0010, 0x0300_0013));
        assert!(report.overlaps[0].downstream_readers.is_empty());
        assert_eq!(report.incomplete_observations, 3);
        index.header.semantic_contract.memory_regions = vec![crate::GlobalRegion { start: 0, end: 16 },
            crate::GlobalRegion { start: 16, end: 32 }, crate::GlobalRegion { start: 0xffff_ff00, end: 0x1_0000_0000 }];
        index.functions[0].accesses = vec![access(14, 0, None, true)];
        index.functions[1].accesses = vec![access(16, 0, None, false)];
        let split = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!((split.bounded_writes, split.incomplete_observations), (1, 0));
        assert!(split.overlaps.iter().any(|o| o.overlap_inclusive == (16, 17) && o.downstream_readers.len() == 1));
        index.functions[0].accesses = vec![access(6, 8, Some((0, 1)), true)];
        let parts = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!((parts.bounded_writes, parts.incomplete_observations), (1, 0));
        assert!(parts.overlaps.iter().any(|o| o.overlap_inclusive == (16, 17) && o.downstream_readers.len() == 1));
        index.functions[0].accesses = vec![access(16, 0, None, true)];
        index.functions[1].accesses = vec![access(6, 8, Some((0, 2)), false)];
        let readers = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert!(readers.overlaps.iter().any(|o| o.overlap_inclusive.0 == 16 && o.downstream_readers.len() == 1));
        index.functions[0].accesses = vec![access(18, 0, None, true)];
        let gap = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert!(gap.overlaps.iter().all(|o| o.downstream_readers.is_empty()));
        index.functions[0].accesses = vec![access(14, 0, None, true)];
        index.header.semantic_contract.memory_regions[1].start = 17;
        assert_eq!(blast_radius(&index, Pc(0, 1), None, None, 10)?.unbounded_writes, 1);
        index.functions[0].accesses = vec![access(0, 0, None, true)];
        index.functions[1].accesses = vec![access(0xffff_fffc, 4, Some((0, 1)), false)];
        let wrap = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!(wrap.incomplete_observations, 0);
        assert!(wrap.overlaps.iter().any(|o| o.overlap_inclusive == (0, 3) && o.downstream_readers.iter().any(|r| r.function == Pc(0, 2))));
        for (start, stride) in [(0xffff_fffc, 4), (0, -4)] {
            index.functions[0].accesses = vec![access(start, stride, Some((0, 1)), true)];
            index.functions[1].accesses = vec![access(0, 0, None, false), access(0xffff_fff4, 8, Some((0, 1)), false)];
            let report = blast_radius(&index, Pc(0, 1), None, None, 10)?;
            assert_eq!((report.bounded_writes, report.unbounded_writes, report.incomplete_observations), (1, 0, 0));
            for span in [(0, 3), (0xffff_fffc, 0xffff_ffff)] {
                assert!(report.overlaps.iter().any(|o| o.overlap_inclusive == span && o.downstream_readers.iter().any(|r| r.function == Pc(0, 2))), "{report:?}");
            }
        }
        index.header.semantic_contract.memory_regions = vec![crate::GlobalRegion { start: 100, end: 120 }];
        index.objects.push(crate::ObjectName { base: 90, size: 20, name: "Hole".into(), ..Default::default() });
        index.functions[0].accesses = vec![access(100, 0, None, true)];
        index.functions[1].accesses = vec![access(100, 0, None, false)];
        let report = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!((report.overlap_count, report.overlaps[0].global_base, report.overlaps[0].downstream_readers.len()), (1, 100, 1));
        Ok(())
    }

    #[test]
    fn blast_radius_preserves_stride_gaps_and_attributes_readers() -> Result<(), String> {
        use crate::{IndirectRecord, ObjectName, SiteKind, SiteOrigin, Completeness};
        let writer_fn = Pc(1, 0x1000);
        let reader_fn = Pc(1, 0x2000);
        let make_access = |base, offset, stride, width, bounds, write, source| Access {
            base, offset, stride, width, address_bits: 32, arithmetic: "native".into(),
            bounds, write, cell: false, source: Some(source), ..Default::default()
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
        assert_eq!(report.overlaps[0].overlap_inclusive, (0x0200_0000, 0x0200_0003));
        assert_eq!(report.overlaps[1].global_name.as_deref(), Some("gAdjacent"));
        assert_eq!(report.overlaps[1].overlap_inclusive, (0x0200_0010, 0x0200_0013));
        assert_eq!(report.overlaps[1].downstream_readers.len(), 1);
        assert_eq!(report.overlaps[1].downstream_readers[0].name, "reader");
        // Without --index-range, the unbounded write at 0x1020 must fail closed.
        let unbounded = blast_radius(&index, writer_fn, Some(Pc(1, 0x1020)), None, 16)?;
        assert_eq!((unbounded.bounded_writes, unbounded.unbounded_writes, unbounded.overlap_count), (0, 1, 0));
        // Sparse unnamed table at 0x0200_0200 + 16*k (width 4): a 1-byte write at +4 MUST NOT hit the strided reader!
        let gap_writer = Pc(1, 0x3000);
        let strided_reader = Pc(1, 0x4000);
        let sparse_index = Index {
            functions: vec![
                FunctionSummary {
                    entry: gap_writer, name: "gap_writer".into(),
                    accesses: vec![make_access(0x0200_0204, 0, 0, 8, None, true, Pc(1, 0x3010))],
                    ..Default::default()
                },
                FunctionSummary {
                    entry: strided_reader, name: "strided_reader".into(),
                    accesses: vec![make_access(0x0200_0200, 0, 16, 32, Some((0, 3)), false, Pc(1, 0x4010))],
                    ..Default::default()
                },
            ],
            ..Default::default()
        };
        let sparse_report = blast_radius(&sparse_index, gap_writer, None, None, 16)?;
        assert!(sparse_report.overlaps.iter().all(|o| o.downstream_readers.is_empty()), "{sparse_report:?}");
        // ROM table candidate collection picks up 0x0800_1000 with honest None bounds (no fabricated count).
        let tables = rom_table_candidates(&index, &BTreeSet::new(), true);
        assert_eq!(tables.len(), 1);
        assert_eq!((tables[0].table_base, tables[0].in_bounds_range), (0x0800_1000, None));

        // Mixed direct + strided layout: direct read at B and strided read at B+16*i; write at B+32 must hit!
        let mixed_idx = Index {
            functions: vec![
                FunctionSummary {
                    entry: Pc(1, 0x5000), name: "mixed_writer".into(),
                    accesses: vec![make_access(0x0200_0420, 0, 0, 32, None, true, Pc(1, 0x5010))],
                    ..Default::default()
                },
                FunctionSummary {
                    entry: Pc(1, 0x6000), name: "mixed_reader".into(),
                    accesses: vec![
                        make_access(0x0200_0400, 0, 0, 32, None, false, Pc(1, 0x6010)),
                        make_access(0x0200_0400, 0, 16, 32, Some((0, 3)), false, Pc(1, 0x6020)),
                    ],
                    ..Default::default()
                },
            ],
            ..Default::default()
        };
        let mixed_rep = blast_radius(&mixed_idx, Pc(1, 0x5000), None, None, 16)?;
        let mixed_hit = mixed_rep.overlaps.iter().find(|o| o.global_base == 0x0200_0400).expect("mixed layout hit");
        assert_eq!(mixed_hit.overlap_inclusive, (0x0200_0420, 0x0200_0423));
        assert_eq!(mixed_hit.downstream_readers.len(), 1);
        assert_eq!(mixed_hit.downstream_readers[0].name, "mixed_reader");

        // Modular/wrapping 32-bit read (0xffff_fffc + 4*i, i=0..=1) must overlap direct write at 0!
        let wrap_idx = Index {
            functions: vec![
                FunctionSummary {
                    entry: Pc(1, 0x7000), name: "zero_writer".into(),
                    accesses: vec![make_access(0, 0, 0, 32, None, true, Pc(1, 0x7010))],
                    ..Default::default()
                },
                FunctionSummary {
                    entry: Pc(1, 0x8000), name: "wrap_reader".into(),
                    accesses: vec![make_access(0xffff_fffc, 0, 4, 32, Some((0, 1)), false, Pc(1, 0x8010))],
                    ..Default::default()
                },
            ],
            ..Default::default()
        };
        let wrap_rep = blast_radius(&wrap_idx, Pc(1, 0x7000), None, None, 16)?;
        let wrap_hit = wrap_rep.overlaps.iter().find(|o| o.global_base == 0xffff_fffc).expect("wrapping layout hit");
        assert_eq!(wrap_hit.overlap_inclusive, (0, 3));
        assert_eq!(wrap_hit.downstream_readers[0].name, "wrap_reader");
        let mut reverse = wrap_idx;
        reverse.functions[0].accesses[0].write = false;
        reverse.functions[1].accesses[0].write = true;
        let reversed = blast_radius(&reverse, Pc(1, 0x8000), None, None, 16)?;
        assert_eq!(reversed.bounded_writes, 1);
        assert!(reversed.overlaps.iter().any(|o| o.overlap_inclusive == (0, 3) && o.downstream_readers.iter().any(|r| r.function == Pc(1, 0x7000))));

        // Single-element 8-byte write at 0x100 stride 4 vs 1-byte strided reads at 0x104..=0x10b must clamp at 0x107!
        let clamp_idx = Index {
            functions: vec![
                FunctionSummary {
                    entry: Pc(1, 0x9000), name: "one_elem_writer".into(),
                    accesses: vec![make_access(0x100, 0, 4, 64, Some((0, 0)), true, Pc(1, 0x9010))],
                    ..Default::default()
                },
                FunctionSummary {
                    entry: Pc(1, 0xa000), name: "byte_reader".into(),
                    accesses: vec![make_access(0x104, 0, 1, 8, Some((0, 7)), false, Pc(1, 0xa010))],
                    ..Default::default()
                },
            ],
            ..Default::default()
        };
        let clamp_rep = blast_radius(&clamp_idx, Pc(1, 0x9000), None, None, 16)?;
        let clamp_hit = clamp_rep.overlaps.iter().find(|o| o.global_base == 0x104).expect("clamped reader hit");
        assert_eq!(clamp_hit.overlap_inclusive, (0x104, 0x107));

        // Nonzero lower bound (B+8*i, i=1..=2 recorded at location B+8) recovers base B and bounds (1, 2);
        // location-less closed jump with an unrelated untyped array read MUST NOT emit a ROM table candidate.
        let rom_idx = Index {
            functions: vec![
                FunctionSummary {
                    entry: Pc(0, 0x1000), name: "nonzero_lo".into(),
                    accesses: vec![Access {
                        base: 0x402000, offset: 0, stride: 8, width: 64, address_bits: 64,
                        arithmetic: "native".into(), bounds: Some((1, 2)), write: false, cell: false,
                        source: Some(Pc(0, 0x1010)), field_offset: None, cell_width: None,
                        ..Default::default()
                    }],
                    indirect_sites: Some(vec![IndirectRecord {
                        block: Some(0), source: Some(Pc(0, 0x1020)), kind: SiteKind::ComputedCall,
                        origin: SiteOrigin::Table, completeness: Completeness::Exhaustive,
                        location: Some(0x402008), reason: None, targets: vec![Pc(0, 0x1100)],
                        evidence: Default::default(),
                    }]),
                    ..Default::default()
                },
                FunctionSummary {
                    entry: Pc(0, 0x2000), name: "unrelated_array".into(),
                    accesses: vec![Access {
                        base: 0x403000, offset: 0, stride: 8, width: 64, address_bits: 64,
                        arithmetic: "native".into(), bounds: Some((0, 3)), write: false, cell: false,
                        source: Some(Pc(0, 0x2010)), field_offset: None, cell_width: None,
                        ..Default::default()
                    }],
                    indirect_sites: Some(vec![IndirectRecord {
                        block: Some(0), source: Some(Pc(0, 0x2020)), kind: SiteKind::IndirectJump,
                        origin: SiteOrigin::Unclassified, completeness: Completeness::Exhaustive,
                        location: None, reason: None, targets: vec![Pc(0, 0x2030)],
                        evidence: Default::default(),
                    }]),
                    ..Default::default()
                },
            ],
            ..Default::default()
        };
        let rom_cands = rom_table_candidates(&rom_idx, &BTreeSet::new(), true);
        assert_eq!(rom_cands.len(), 1, "{rom_cands:?}");
        assert_eq!((rom_cands[0].table_base, rom_cands[0].in_bounds_range), (0x402000, Some((1, 2))));
        Ok(())
    }
}
