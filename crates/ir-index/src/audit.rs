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
    let profile = index.header.target().map(|t| t.profile());
    let entries: BTreeSet<_> = functions.iter().filter(|f| f.failure().is_none() && f.blocks != 0 && !f.joined().declared_here)
        .map(|f| f.entry.1).collect();
    let pointer = |v: u64| {
        let code_pc = match profile {
            Some(p) => p.decode_code_pointer(v).ok().map(|(_, pc)| pc),
            None => Some(v),
        };
        let data_addr = match profile {
            Some(p) => p.pointer_layout().normalize_data(v),
            None => Some(v),
        };
        if let Some(pc) = code_pc {
            let i = semantic.code_ranges.partition_point(|&(start, _)| start <= pc);
            if entries.contains(&pc) || i > 0 && pc < semantic.code_ranges[i - 1].1 {
                return 1;
            }
        }
        if let Some(addr) = data_addr
            && addr != 0
            && crate::GlobalRegion::containing(&semantic.memory_regions, addr).is_some()
        {
            2
        } else {
            0
        }
    };
    let mut incoming = BTreeMap::<Pc, Vec<(Pc, &CallEdge)>>::new();
    for f in functions {
        report.truncated_callers += usize::from(f.local().call_args_truncated);
        for edge in &f.joined().calls {
            if !edge.kind.is_direct() { continue; }
            report.direct_sites += 1;
            if report.direct_sites > MAX_EDGES { return Err(format!("audit exceeds {MAX_EDGES} direct sites")); }
            incoming.entry(edge.target).or_default().push((f.entry, edge));
        }
    }
    let callees: BTreeMap<_, _> = functions.iter().filter(|f| f.failure().is_none() && incoming.contains_key(&f.entry))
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
            if !f.local().inputs.contains(&register) { continue; }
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

fn caller_bound(token: crate::AdmittedNumeric<'_>, row: &crate::PublishedSummary, reads: &[(&Access,u64)], site: &crate::IndirectRecord,
    word: u16, native: u16) -> Option<CallerBound> {
    let c = token.callers(row)?;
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

/// The transfer PC is not a producer witness. A bundled instruction may
/// produce multiple reads; a PC alone cannot select one of them.
pub(crate) fn load_witness<'a>(row: &'a crate::PublishedSummary, site: &crate::IndirectRecord, word: u16, native: u16)
    -> Option<(&'a Access, u64)> {
    let source = site.evidence.load_source?;
    if source.0 != row.entry.0 || site.evidence.slot.is_some() { return None; }
    let mut reads = row.local().accesses.iter().filter(|a| !a.write && a.source == Some(source));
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
pub fn rom_table_candidates(index: &Index, selected: &BTreeSet<Pc>, numeric: Option<crate::AdmittedNumeric<'_>>) -> Vec<RomTableCandidate> {
    let Some(layout) = index.header.target().map(|t| t.profile().pointer_layout()) else {
        return Vec::new();
    };
    let (default_bits, native_bits) = layout.widths();
    let default_be = layout.is_big_endian();
    let default_stride = u64::from(layout.storage_bytes);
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
        // Neither the location nor the local guard is a concrete witness
        // if discovery could have pruned the CFG using static bindings.
        if f.authority().is_restricted() { continue; }
        let bounded_ptr_reads: Vec<(&Access, u64)> = f.local().accesses.iter().filter_map(|a| {
            if a.write || a.cell || a.stride <= 0 || a.width != default_bits && a.width != native_bits { return None; }
            let form = globals::Form::validate(a).ok()?;
            Some((a, form.coordinate(a, a.offset)))
        }).collect();
        for edge in &f.joined().calls {
            if edge.kind != crate::EdgeKind::IndirectTable { continue; }
            let Some(table_base) = edge.location else { continue; };
            let mut transfers = f.joined().indirect_sites.iter().flatten().filter(|site| site.source == Some(edge.source) && site.location == Some(table_base));
            let transfer = transfers.next().filter(|_| transfers.next().is_none());
            let load = transfer.and_then(|site| load_witness(f, site, default_bits, native_bits)).and_then(|(a, _)| a.source);
            let (base, stride, ptr_bits, in_bounds_range, local_guard_upper) = match find_matching_table_read(&bounded_ptr_reads, table_base, load) {
                Some((a, coord, guard)) => (coord, a.stride as u64, a.width, a.bounds, guard),
                None => (table_base, default_stride, default_bits, None, None),
            };
            if stride == 0 { continue; }
            let caller = numeric.zip(transfer).and_then(|(token,s)| caller_bound(token,f,&bounded_ptr_reads,s,default_bits,native_bits));
            record((base, f.entry, Some(edge.source), stride, ptr_bits, in_bounds_range), local_guard_upper,caller);
        }
        for site in f.joined().indirect_sites.iter().flatten() {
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
                numeric.and_then(|token| caller_bound(token,f,&bounded_ptr_reads,site,default_bits,native_bits)));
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

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum LayoutKind { Global, PointerCell }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OverlapProvenance { WithinDeclaredExtent, ObservedOutsideExtent }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WriteOutcome { Complete, Unbounded, Unsupported, Unmapped, BudgetInterrupted, NotAttempted }

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct BlastOverlap {
    pub global_base: u64,
    pub layout_kind: LayoutKind,
    /// Ordinal in the deterministic whole-image layout inventory. Distinguishes
    /// aliases with different declared sizes, even after region clipping.
    pub layout_id: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cell_width: Option<u16>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cell_address_bits: Option<u16>,
    /// All applicable facts, in declared-then-observed order.
    pub provenance: &'static [OverlapProvenance],
    #[serde(skip_serializing_if = "Option::is_none")]
    pub global_name: Option<String>,
    /// Inclusive `[first_byte, last_byte]` display envelope of the global layout.
    pub global_envelope_inclusive: (u64, u64),
    /// False when only the witnessed part of a modular layout can be shown.
    pub global_envelope_complete: bool,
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
    pub complete: usize,
    pub unbounded: usize,
    pub unsupported: usize,
    pub unmapped: usize,
    pub budget_interrupted: usize,
    pub not_attempted: usize,
    pub coverage_complete: bool,
    pub writer_effects_complete: bool,
    /// Layout evidence omitted bytes, e.g. a wrapping or cross-bank reader.
    /// A negative result is not a disjointness proof when this is nonzero.
    pub incomplete_observations: usize,
    pub unlisted_writes: usize,
    /// Listed writes excluded from a site query because their PC is unknown.
    pub unattributed_writes: usize,
    pub delegation_truncated: bool,
    pub work_truncated: bool,
    pub overlap_count: usize,
    pub overlaps: Vec<BlastOverlap>,
}

impl BlastRadiusReport {
    fn record(&mut self, outcome: WriteOutcome) {
        self.writes_considered += 1;
        match outcome {
            WriteOutcome::Complete => self.complete += 1,
            WriteOutcome::Unbounded => self.unbounded += 1,
            WriteOutcome::Unsupported => self.unsupported += 1,
            WriteOutcome::Unmapped => self.unmapped += 1,
            WriteOutcome::BudgetInterrupted => {
                self.budget_interrupted += 1;
                self.work_truncated = true;
            }
            WriteOutcome::NotAttempted => self.not_attempted += 1,
        }
        self.coverage_complete &= outcome == WriteOutcome::Complete;
    }
}

enum WriteFootprint {
    Direct(std::ops::Range<u128>),
    Strided(globals::Progression),
    Wrapped(Vec<globals::Progression>),
}

fn classify_write(access: &Access, index_range: Option<(u64, u64)>, regions: &[crate::GlobalRegion]) -> Result<WriteFootprint, WriteOutcome> {
    let mut bounded;
    let access = if access.stride != 0 && index_range.is_some() {
        bounded = access.clone();
        bounded.bounds = index_range;
        bounded.local_guard_upper = None;
        &bounded
    } else { access };
    let form = globals::Form::validate(access).map_err(|_| WriteOutcome::Unsupported)?;
    if access.cell {
        if globals::Cell::of(access).coverage(regions) != globals::Coverage::Mapped {
            return Err(WriteOutcome::Unmapped);
        }
        return Err(WriteOutcome::Unbounded);
    }
    if access.stride == 0 {
        let start = form.coordinate(access, access.offset);
        if !regions.is_empty() && !globals::split_bytes(start, access.width, regions, |_, _| {}) {
            return Err(WriteOutcome::Unmapped);
        }
        // Each layout is intersected independently; keep the entire write,
        // not just the portion attributed to its first byte's region.
        return Ok(WriteFootprint::Direct(globals::byte_range(start, access.width)));
    }
    if access.bounds.is_none() { return Err(WriteOutcome::Unbounded); }
    if let Some(full) = form.progression(access) {
        return full.covered(regions)
            .then_some(WriteFootprint::Strided(full)).ok_or(WriteOutcome::Unmapped);
    }
    let mut runs = Vec::new();
    let mut covered = true;
    let complete = form.runs(access, |run| {
        covered &= run.covered(regions);
        runs.push(run);
    });
    if !complete { return Err(WriteOutcome::Unsupported); }
    covered.then_some(WriteFootprint::Wrapped(runs)).ok_or(WriteOutcome::Unmapped)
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

// Only the start wraps at the address width. Trailing bytes can extend
// beyond the last representable start, up to the end of the u64 space.
fn modular_byte_span(access: &Access) -> std::ops::Range<u128> {
    let last = ((1u128 << access.address_bits) - 1) as u64;
    0..globals::byte_range(last, access.width).end
}

fn footprint_obs_overlap(
    fp: &WriteFootprint, group: &Group<'_>, work: &mut usize,
) -> Result<Option<(u64, u64)>, OverlapErr> {
    let obs = group.witness;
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
    // No-map modular observation. A mixed layout may also contain wide
    // addresses; reject per geometry before any fallible intersection.
    let space = modular_byte_span(obs.access);
    if footprint_range_overlap(fp, &space, work)?.is_none() { return Ok(None); }
    if !group.runs.is_empty() {
        return intersect_runs(&group.runs, work, intersect_progression);
    }
    // Run cap exceeded. Direct writes can still use the modular point solver.
    let WriteFootprint::Direct(r) = fp else { return Err(OverlapErr::Unsupported) };
    let end = r.end.min(space.end);
    let inner = (end - r.start) * u128::from(obs.access.width.div_ceil(8));
    if inner > 4096 { return Err(OverlapErr::Unsupported); }
    charge_work(work, inner as usize)?;
    let form = globals::Form::validate(obs.access).map_err(|_| OverlapErr::Unsupported)?;
    let mut hits = (r.start..end).map(|p| p as u64).filter(|&p| form.strided_hits(obs.access, p));
    Ok(hits.next().map(|lo| (lo, hits.next_back().unwrap_or(lo))))
}

// Equal clipped bytes/runs have the same intersection even if their source
// formulas differ. Unprojected modular forms retain the entire physical key.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Geometry {
    Bytes(u128, u128),
    Run(globals::Progression),
    Modular(globals::Form, u64, i64, i64, u16, u16, (u64, u64)),
}

struct Group<'a> {
    witness: &'a globals::Observation<'a>,
    readers: Vec<Pc>,
    runs: Vec<globals::Progression>,
}

struct Inventory<'a> {
    declared: Option<std::ops::Range<u128>>,
    envelope: std::ops::Range<u128>,
    search: std::ops::Range<u128>,
    envelope_complete: bool,
    groups: BTreeMap<Geometry, Group<'a>>,
}

fn include_range(total: &mut std::ops::Range<u128>, part: std::ops::Range<u128>) {
    if total.is_empty() { *total = part; }
    else {
        total.start = total.start.min(part.start);
        total.end = total.end.max(part.end);
    }
}

impl<'a> Inventory<'a> {
    fn new(layout: &'a globals::Layout<'a>) -> Self {
        // A cell's storage footprint and the symbol declaring (part of)
        // that storage are distinct. Never credit the whole symbol as cell.
        let declared = layout.extent.map(|e| {
            let mut r = e.bytes();
            if let Some(cell) = layout.cell {
                let storage = cell.storage();
                r.start = r.start.max(storage.start);
                r.end = r.end.min(storage.end);
            }
            r
        });
        let mut envelope = declared.clone().unwrap_or_default();
        let mut search = envelope.clone();
        let mut envelope_complete = true;
        let mut groups = BTreeMap::new();
        for obs in layout.observations() {
            let a = obs.access;
            let (key, span) = if let Some(r) = obs.bytes().or_else(|| layout.cell.map(|c| c.storage())) {
                (Geometry::Bytes(r.start, r.end), r)
            } else if let Some(p) = obs.progression() {
                (Geometry::Run(p), p.envelope())
            } else if let Some(bounds) = a.bounds {
                // A wrapping observation without a map can straddle address
                // zero. Never prune it using just the zero-index coordinate.
                (Geometry::Modular(globals::Form::validate(a).expect("validated observation"), a.base,
                    a.offset, a.stride, a.width, a.address_bits, bounds), modular_byte_span(a))
            } else {
                continue;
            };
            let group = groups.entry(key).or_insert_with(|| {
                let mut runs = Vec::new();
                if let Geometry::Modular(form, ..) = key {
                    if form.runs(a, |p| runs.push(p)) {
                        for run in &runs {
                            let bytes = run.envelope();
                            include_range(&mut envelope, bytes.clone());
                            include_range(&mut search, bytes);
                        }
                    } else {
                        runs.clear();
                        envelope_complete = false;
                        include_range(&mut search, span);
                    }
                } else {
                    include_range(&mut envelope, span.clone());
                    include_range(&mut search, span);
                }
                Group { witness: obs, readers: Vec::new(), runs }
            });
            if !a.write {
                let reader = obs.via_call.map_or(obs.function.entry, |d| d.leaf);
                if group.readers.last() != Some(&reader) { group.readers.push(reader); }
            }
        }
        Self { declared, envelope, search, envelope_complete, groups }
    }

    fn intersect(&self, fp: &WriteFootprint, work: &mut usize) -> Result<Option<Hit>, OverlapErr> {
        let mut hit = Hit::default();
        if let Some(r) = &self.declared && let Some(bytes) = footprint_range_overlap(fp, r, work)? {
            hit.within = true;
            hit.include(bytes);
        }
        for group in self.groups.values() {
            if let Some(bytes) = footprint_obs_overlap(fp, group, work)? {
                charge_work(work, group.readers.len())?;
                hit.include(bytes);
                hit.readers.extend(&group.readers);
            }
        }
        Ok(hit.bytes.map(|_| hit))
    }
}

#[derive(Default)]
struct Hit {
    bytes: Option<(u64, u64)>,
    within: bool,
    readers: BTreeSet<Pc>,
    sites: BTreeSet<Option<Pc>>,
}

impl Hit {
    fn include(&mut self, (lo, hi): (u64, u64)) {
        self.bytes = Some(self.bytes.map_or((lo, hi), |(a, b)| (a.min(lo), b.max(hi))));
    }
}

struct Interval {
    start: u128,
    end: u128,
    layout: usize,
    max_end: u128,
}

// Balanced interval tree in a sorted slice. The middle item of each subslice
// carries its subtree maximum, so a long outer symbol cannot force a scan.
impl Interval {
    fn build(items: &mut [Self]) -> u128 {
        if items.is_empty() { return 0; }
        let (left, rest) = items.split_at_mut(items.len() / 2);
        let (root, right) = rest.split_first_mut().expect("nonempty interval tree");
        root.max_end = root.end.max(Self::build(left)).max(Self::build(right));
        root.max_end
    }

    fn query(items: &[Self], span: &std::ops::Range<u128>, ids: &mut BTreeSet<usize>, work: &mut usize) -> Result<(), OverlapErr> {
        if items.is_empty() { return Ok(()); }
        let (left, rest) = items.split_at(items.len() / 2);
        let (root, right) = rest.split_first().expect("nonempty interval tree");
        if root.max_end <= span.start || items[0].start >= span.end { return Ok(()); }
        charge_work(work, 1)?;
        Self::query(left, span, ids, work)?;
        if root.start < span.end && root.end > span.start { ids.insert(root.layout); }
        Self::query(right, span, ids, work)
    }
}

struct LayoutIndex<'a> {
    regions: &'a [crate::GlobalRegion],
    trees: BTreeMap<Option<crate::GlobalRegion>, Vec<Interval>>,
    inventory: Vec<Inventory<'a>>,
}

fn partitions(regions: &[crate::GlobalRegion], span: &std::ops::Range<u128>, mut visit: impl FnMut(Option<crate::GlobalRegion>)) {
    if regions.is_empty() { return visit(None); }
    for &region in &regions[regions.partition_point(|r| u128::from(r.end) <= span.start)..] {
        if u128::from(region.start) >= span.end { break; }
        visit(Some(region));
    }
}

impl<'a> LayoutIndex<'a> {
    fn new(layouts: &'a [globals::Layout<'a>], regions: &'a [crate::GlobalRegion]) -> Self {
        let mut trees = BTreeMap::<_, Vec<Interval>>::new();
        let inventory = layouts.iter().enumerate().map(|(layout, source)| {
            let item = Inventory::new(source);
            let r = &item.search;
            if source.cell_coverage == globals::Coverage::Mapped && !r.is_empty() {
                partitions(regions, r, |region| trees.entry(region).or_default().push(Interval {
                    start: r.start, end: r.end, layout, max_end: 0,
                }));
            }
            item
        }).collect();
        for tree in trees.values_mut() {
            tree.sort_unstable_by_key(|i| (i.start, i.end, i.layout));
            Interval::build(tree);
        }
        Self { regions, trees, inventory }
    }

    fn stage(&self, fp: &WriteFootprint, work: &mut usize, staged: &mut Vec<(usize, Hit)>) -> Result<(), OverlapErr> {
        let mut ids = BTreeSet::new();
        let mut query = |span: &std::ops::Range<u128>| {
            let mut result = Ok(());
            partitions(self.regions, span, |region| {
                if result.is_ok() && let Some(tree) = self.trees.get(&region) {
                    result = Interval::query(tree, span, &mut ids, work);
                }
            });
            result
        };
        match fp {
            WriteFootprint::Direct(r) => query(r)?,
            WriteFootprint::Strided(p) => query(&p.envelope())?,
            WriteFootprint::Wrapped(runs) => for p in runs { query(&p.envelope())?; },
        }
        for id in ids {
            if let Some(hit) = self.inventory[id].intersect(fp, work)? { staged.push((id, hit)); }
        }
        Ok(())
    }
}

/// Intersect bounded writes against mapped layouts. A failed or interrupted
/// write never contributes even the hits discovered before the failure.
pub fn blast_radius(
    index: &Index, function: Pc, site: Option<Pc>, index_range: Option<(u64, u64)>, limit: usize,
) -> Result<BlastRadiusReport, String> {
    blast_with_budget(index, function, site, index_range, limit, MAX_BLAST_WORK)
}

fn blast_with_budget(
    index: &Index, function: Pc, site: Option<Pc>, index_range: Option<(u64, u64)>, limit: usize, budget: usize,
) -> Result<BlastRadiusReport, String> {
    if index_range.is_some_and(|(lo, hi)| lo > hi) { return Err("index_range requires lo <= hi".into()); }
    let Some(f) = index.functions.iter().find(|f| f.entry == function) else {
        return Err(format!("function {function} not found in index"));
    };
    let regions = &index.header.semantic_contract.memory_regions;
    let (layouts, incomplete_observations) = globals::audit_layouts(index)?;
    let directory = LayoutIndex::new(&layouts, regions);
    let unlisted_writes = f.local().unlisted.entry[1] as usize + f.local().unlisted.frame[1] as usize + f.local().unlisted.other[1] as usize;
    let writer_effects_complete = f.failure().is_none() && !f.local().unmodeled && !f.local().unmodeled_here
        && !f.machine().effects.unknown_write && !f.machine().effects.unknown_call && !f.machine().effects.unresolved_indirect && !f.machine().local_unresolved;
    let mut report = BlastRadiusReport {
        function, function_name: f.name.clone(), site, index_range,
        writes_considered: 0, complete: 0, unbounded: 0, unsupported: 0, unmapped: 0, budget_interrupted: 0, not_attempted: 0,
        writer_effects_complete,
        coverage_complete: writer_effects_complete && unlisted_writes == 0 && !f.delegation_truncated() && incomplete_observations == 0,
        incomplete_observations, unlisted_writes, unattributed_writes: 0, delegation_truncated: f.delegation_truncated(),
        work_truncated: false, overlap_count: 0, overlaps: Vec::new(),
    };
    let mut work = MAX_BLAST_WORK.saturating_sub(budget);
    let mut hits = BTreeMap::<usize, Hit>::new();
    let mut staged = Vec::new();
    for write in f.local().accesses.iter().chain(f.local().delegated_accesses.iter().map(|d| &d.access)).filter(|a| a.write) {
        if site.is_some() && site != write.source {
            if write.source.is_none() {
                report.unattributed_writes += 1;
                report.coverage_complete = false;
            }
            continue;
        }
        if report.work_truncated { report.record(WriteOutcome::NotAttempted); continue; }
        let fp = match classify_write(write, index_range, regions) {
            Ok(fp) => fp,
            Err(outcome) => { report.record(outcome); continue; }
        };
        staged.clear();
        match directory.stage(&fp, &mut work, &mut staged) {
            Err(OverlapErr::Unsupported) => { report.record(WriteOutcome::Unsupported); continue; }
            Err(OverlapErr::BudgetExceeded) => { report.record(WriteOutcome::BudgetInterrupted); continue; }
            Ok(()) => report.record(WriteOutcome::Complete),
        }
        for (id, mut hit) in staged.drain(..) {
            let total = hits.entry(id).or_default();
            total.include(hit.bytes.expect("staged intersection"));
            total.within |= hit.within;
            total.sites.insert(write.source);
            total.readers.append(&mut hit.readers);
        }
    }
    report.overlap_count = hits.len();
    let names: BTreeMap<_, _> = index.functions.iter().map(|f| (f.entry, &f.name)).collect();
    let objects: BTreeMap<_, _> = index.objects.iter().map(|o| (globals::Extent(o.base, o.size), &o.name)).collect();
    for (layout_id, hit) in hits.into_iter().take(limit) {
        let layout = &layouts[layout_id];
        let item = &directory.inventory[layout_id];
        let (lo, hi) = hit.bytes.expect("completed intersection");
        let inside_only = item.declared.as_ref().is_some_and(|r| r.start <= u128::from(lo) && u128::from(hi) < r.end);
        use OverlapProvenance::{WithinDeclaredExtent, ObservedOutsideExtent};
        let provenance: &[_] = if inside_only { &[WithinDeclaredExtent] }
            else if hit.within { &[WithinDeclaredExtent, ObservedOutsideExtent] }
            else { &[ObservedOutsideExtent] };
        let mut envelope = item.envelope.clone();
        include_range(&mut envelope, u128::from(lo)..u128::from(hi) + 1);
        report.overlaps.push(BlastOverlap {
            global_base: layout.base, global_name: layout.identity.and_then(|id| objects.get(&id).copied()).cloned(),
            layout_kind: if layout.cell.is_some() { LayoutKind::PointerCell } else { LayoutKind::Global },
            layout_id, cell_width: layout.cell.map(|c| c.1), cell_address_bits: layout.cell.map(|c| c.2), provenance,
            global_envelope_inclusive: (envelope.start as u64, (envelope.end - 1) as u64),
            global_envelope_complete: item.envelope_complete,
            overlap_inclusive: (lo, hi), write_sites: hit.sites.into_iter().collect(),
            downstream_readers: hit.readers.into_iter().map(|function| DownstreamReader {
                function, name: names.get(&function).copied().cloned().unwrap_or_default(),
            }).collect(),
        });
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CallSiteArg, EdgeKind, PublishedSummary};

    mod concrete_oracle;

    fn layout_fixture(writes: Vec<Access>, reads: Vec<Access>) -> Index {
        Index { functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 1);
                fixture.edit_local().accesses = writes;
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 2);
                fixture.edit_local().accesses = reads;
                fixture
            },
        ], ..Default::default() }
    }

    fn scalar(base: u64, write: bool) -> Access {
        Access { base, write, width: 8, address_bits: 64, ..Default::default() }
    }

    #[test]
    fn sparse_bank_admission_matches_every_element_byte_not_the_anchor_or_hull() -> Result<(), String> {
        use crate::GlobalRegion;
        for stride in [8, 11, 64] {
            for lo in [0, 1, 3] {
                for width in [1, 2, 4] {
                    let points = [0x100, 0x100 + stride, 0x100 + 2 * stride];
                    let a = Access { stride: stride as i64, bounds: Some((lo, lo + 2)), width: width * 8,
                        ..scalar(points[0] - lo * stride, true) };
                    let mut index = layout_fixture(vec![a.clone()], vec![Access { write: false, ..a }]);
                    let regions = points.map(|start| GlobalRegion { start, end: start + u64::from(width) });
                    index.header.semantic_contract.memory_regions = regions.into();
                    let report = blast_radius(&index, Pc(0, 1), None, None, 10)?;
                    assert_eq!((report.complete, report.overlap_count, report.incomplete_observations), (1, 3, 0));
                    for (o, r) in report.overlaps.iter().zip(regions) {
                        assert_eq!(o.overlap_inclusive, (r.start, r.end - 1));
                        assert_eq!(o.global_envelope_inclusive, o.overlap_inclusive);
                        assert_eq!(o.downstream_readers[0].function, Pc(0, 2));
                    }
                    if width == 1 { index.header.semantic_contract.memory_regions.remove(1); }
                    else { index.header.semantic_contract.memory_regions[1].end -= 1; }
                    let report = blast_radius(&index, Pc(0, 1), None, None, 10)?;
                    assert_eq!((report.unmapped, report.overlap_count, report.incomplete_observations), (1, 0, 2));
                    assert!(!report.coverage_complete);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn last_byte_and_wrapping_layouts_are_bounded_by_their_own_word() -> Result<(), String> {
        for stride in [0, 1, 4] {
            let access = Access { stride, bounds: (stride != 0).then_some((0, 1)), ..scalar(u64::MAX, true) };
            let index = layout_fixture(vec![access.clone()], vec![Access { write: false, ..access }]);
            let report = blast_radius(&index, Pc(0, 1), None, None, 10)?;
            assert_eq!((report.complete, report.incomplete_observations), (1, 0));
            let hit = &report.overlaps[0];
            assert_eq!(hit.overlap_inclusive, (u64::MAX.wrapping_add_signed(stride), u64::MAX));
            assert_eq!(hit.global_envelope_inclusive, hit.overlap_inclusive);
            assert_eq!(hit.downstream_readers[0].function, Pc(0, 2));
        }
        let wide = Access { stride: 8, bounds: Some((0, 4)), ..scalar(0x1_0000_0010, true) };
        let narrow = Access { address_bits: 32, stride: 1 << 31, bounds: Some((0, 65535)), ..scalar(16, false) };
        let mut index = layout_fixture(vec![wide], vec![narrow]);
        // Even a common enclosing symbol cannot turn a disjoint modular
        // reader that exceeds the run cap into a failed write.
        for enclosing in [false, true] {
            if enclosing { index.objects.push(crate::ObjectName { base: 16, size: 1 << 33, ..Default::default() }); }
            let r = blast_radius(&index, Pc(0, 1), None, None, 10)?;
            assert_eq!((r.complete, r.unsupported, r.overlap_count), (1, 0, 1));
            assert!(r.overlaps[0].downstream_readers.is_empty());
            assert_eq!(r.overlaps[0].global_envelope_complete, !enclosing);
        }
        let index = layout_fixture(vec![scalar(3, true)], vec![Access { address_bits: 32, stride: 8,
            bounds: Some((0, 1)), ..scalar(0xffff_fffb, false) }]);
        let r = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        let hit = r.overlaps.iter().find(|o| o.global_base == 0xffff_fffb).expect("wrapped reader");
        assert_eq!(hit.global_envelope_inclusive, (3, 0xffff_fffb));
        Ok(())
    }

    #[test]
    fn cell_storage_and_declared_extent_are_independent() -> Result<(), String> {
        use OverlapProvenance::{ObservedOutsideExtent, WithinDeclaredExtent};
        let cell = Access { cell: true, cell_width: Some(32), ..scalar(0x3ffe, false) };
        let mut index = layout_fixture(vec![scalar(0x4001, true)], vec![cell.clone()]);
        index.objects.push(crate::ObjectName { base: 0x3ffe, size: 1, ..Default::default() });
        let outside = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        let hit = outside.overlaps.iter().find(|o| o.layout_kind == LayoutKind::PointerCell).expect("cell");
        assert_eq!(hit.provenance, &[ObservedOutsideExtent]);
        index.functions[0].edit_local().accesses.push(scalar(0x3ffe, true));
        let mixed = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        let hit = mixed.overlaps.iter().find(|o| o.layout_kind == LayoutKind::PointerCell).expect("mixed cell");
        assert_eq!(hit.provenance, &[WithinDeclaredExtent, ObservedOutsideExtent]);
        assert_eq!(hit.overlap_inclusive, (0x3ffe, 0x4001));
        index.functions[0].edit_local().accesses = vec![scalar(0x3ffe, true), Access { write: true, ..cell }];
        for regions in [crate::GlobalRegion::gba().to_vec(), vec![crate::GlobalRegion { start: 0x4004, end: 0x4010 }]] {
            index.header.semantic_contract.memory_regions = regions;
            let r = blast_radius(&index, Pc(0, 1), None, None, 10)?;
            assert!(!r.coverage_complete && r.unmapped >= 1 && r.incomplete_observations >= 2);
            assert!(r.overlaps.iter().all(|o| o.layout_kind != LayoutKind::PointerCell));
        }
        Ok(())
    }

    #[test]
    fn modular_starts_do_not_clip_trailing_reader_bytes() -> Result<(), String> {
        let trailing = 1u64 << 32;
        // Test a cached pair of wrapping runs and the modular point solver
        // used when the progression would require too many runs.
        for (stride, hi) in [(1, 1), (1 << 31, 65535)] {
            let read = Access { address_bits: 32, stride, bounds: Some((0, hi)), width: 16, ..scalar(trailing - 1, false) };
            let index = layout_fixture(vec![scalar(trailing, true), scalar(trailing + 1, true)], vec![read]);
            let r = blast_radius(&index, Pc(0, 1), None, None, 10)?;
            let hit = r.overlaps.iter().find(|o| o.global_base == trailing - 1).expect("reader spans word boundary");
            assert_eq!(hit.overlap_inclusive, (trailing, trailing));
            assert_eq!(hit.global_envelope_inclusive.1, trailing);
            assert_eq!(hit.downstream_readers[0].function, Pc(0, 2));
        }
        Ok(())
    }

    #[test]
    fn unknown_write_pc_prevents_site_disjointness_only() -> Result<(), String> {
        let mut index = layout_fixture(vec![scalar(16, true)], vec![]);
        let site = Some(Pc(0, 8));
        let filtered = blast_radius(&index, Pc(0, 1), site, None, 10)?;
        assert_eq!((filtered.writes_considered, filtered.unattributed_writes), (0, 1));
        assert!(!filtered.coverage_complete);
        let all = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert!(all.coverage_complete && all.complete == 1 && all.unattributed_writes == 0);
        index.functions[0].edit_local().accesses[0].source = Some(Pc(1, 8));
        let distinct = blast_radius(&index, Pc(0, 1), site, None, 10)?;
        assert!(distinct.coverage_complete && distinct.writes_considered == 0 && distinct.unattributed_writes == 0);
        Ok(())
    }

    #[test]
    fn unavailable_or_unknown_writer_cannot_prove_disjointness() -> Result<(), String> {
        for row in [
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.fixture_failure("unavailable".into());
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_machine().effects = crate::EffectFlags { unknown_write: true, ..Default::default() };
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_local().unmodeled = true;
                fixture
            },
        ] {
            let index = Index { functions: vec![row], ..Default::default() };
            let r = blast_radius(&index, index.functions[0].entry, None, None, 10)?;
            assert!(!r.coverage_complete && !r.writer_effects_complete && r.overlaps.is_empty());
        }
        Ok(())
    }

    #[test]
    fn oversized_bounded_pair_discards_staged_hits_without_claiming_unbounded() -> Result<(), String> {
        let write = Access { base: 100, stride: 8, bounds: Some((0, 4096)), write: true, width: 8,
            address_bits: 32, ..Default::default() };
        let index = Index { objects: vec![crate::ObjectName { base: 99, size: 2, ..Default::default() },
            crate::ObjectName { base: 100, size: 4, ..Default::default() }],
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 1);
                fixture.edit_local().accesses = vec![write];
                fixture
            }], ..Default::default() };
        let r = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!((r.writes_considered, r.unsupported, r.unbounded, r.overlap_count), (1, 1, 0, 0));
        assert!(!r.coverage_complete && !r.work_truncated);
        Ok(())
    }

    #[test]
    fn generated_layouts_match_concrete_bytes_at_every_completed_prefix() -> Result<(), String> {
        let mut seed = 0x8e66_1fc2_28d7_e823u64;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let bytes = |a: &Access| -> BTreeSet<u64> {
            if let Some(bits) = a.cell_width { return (a.base..a.base + u64::from(bits / 8)).collect(); }
            let (lo, hi) = a.bounds.unwrap_or((0,0));
            (lo..=hi).flat_map(|k| {
                let start = a.base.wrapping_add_signed(a.offset + a.stride * k as i64);
                start..start + u64::from(a.width / 8)
            }).collect()
        };
        let delegated = |access, leaf| crate::DelegatedAccess {
            access, leaf, callee: leaf, block: 0, leaf_site: (0,0), leaf_source: Some(leaf), leaf_field: None, tail: Vec::new(),
        };
        let owner = Pc(0, 1);
        for case in 0..32 {
            let mut index = Index::default();
            index.header.semantic_contract.memory_regions = vec![crate::GlobalRegion { start: 0x100, end: 0x180 }];
            // First bytes belong to unique symbols, but some observed elements
            // land inside the overlap, or beyond either declared extent.
            let sizes = [(0x100, 16), (0x10c, 28)];
            index.objects = sizes.map(|(base, size)| crate::ObjectName { base, size, ..Default::default() }).into();
            let make = |base, stride, n, width| Access { base, stride, bounds: (stride != 0).then_some((0,n)), width,
                address_bits: 32, ..Default::default() };
            let mut writer = {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = owner;
                fixture
            };
            let mut writes = Vec::new();
            for i in 0..5 {
                let base = if i == 0 { 0x100 } else { 0x100 + next() % 10 };
                let a = Access { write: true, source: Some(Pc(0, 100+i)),
                    ..make(base, [0, 4, 9][next() as usize % 3], 1+next()%6, 8 << (next()%3)) };
                writes.push(bytes(&a));
                if i < 4 { writer.edit_local().accesses.push(a); } else { writer.edit_local().delegated_accesses.push(delegated(a, Pc(0, 20))); }
            }
            index.functions.push(writer);
            let mut readers = Vec::new();
            for i in 0..10 {
                let leaf = Pc(0, 10+i);
                let mut row = {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = leaf;
                    fixture.edit_identity().name = format!("reader{i}");
                    fixture
                };
                let a = if i < 2 { Access { cell: true, cell_width: Some(if i == 0 { 8 } else { 32 }), ..make(0x100,0,0,32) } }
                    else { make(if i%2 == 0 { 0x100 } else { 0x114 }, [0, 5, 13][next() as usize%3], next()%5, 8 << (next()%3)) };
                let anchor = if a.base == 0x114 { 0x10c } else { 0x100 };
                readers.push((anchor, a.cell_width, leaf, bytes(&a)));
                if i % 3 == 0 {
                    index.functions[0].edit_local().delegated_accesses.push(delegated(a, leaf));
                } else {
                    row.edit_local().accesses = vec![a; 4];
                }
                index.functions.push(row);
            }
            let mut previous = BTreeSet::new();
            let mut completed = 0;
            for budget in [0, 5, 15, 30, 60, 120, 240, 512, MAX_BLAST_WORK] {
                let r = blast_with_budget(&index, owner, None, None, 32, budget)?;
                assert_eq!(r.complete + r.unbounded + r.unsupported + r.unmapped + r.budget_interrupted + r.not_attempted,
                    r.writes_considered);
                assert_eq!(r.writes_considered, writes.len());
                assert!(r.complete >= completed);
                completed = r.complete;
                assert_eq!(r.work_truncated, completed < writes.len());
                assert_eq!(r.coverage_complete, !r.work_truncated);
                assert_eq!(r.budget_interrupted, usize::from(r.work_truncated));
                let mut keys = BTreeSet::new();
                let mut witnesses = BTreeSet::new();
                for hit in &r.overlaps {
                    let key = (hit.global_base, hit.layout_kind, hit.cell_width);
                    assert!(keys.insert(key), "duplicate {key:?}");
                    for &site in &hit.write_sites { witnesses.insert((key, site)); }
                    let actual: BTreeSet<_> = hit.downstream_readers.iter().map(|r| r.function).collect();
                    let expected: BTreeSet<_> = readers.iter().filter(|(base, cell, _, read)|
                        (*base,*cell) == (hit.global_base,hit.cell_width) && writes[..completed].iter().any(|w| !read.is_disjoint(w)))
                        .map(|r| r.2).collect();
                    assert_eq!(actual, expected, "case={case} budget={budget} {key:?}");
                    let (base, size) = sizes.into_iter().find(|p| p.0 == hit.global_base).expect("declared layout");
                    let declared = base..base + size;
                    let mut touched = BTreeSet::new();
                    for &p in writes[..completed].iter().flatten() {
                        let belongs = if let Some(bits) = hit.cell_width { (base..base + u64::from(bits / 8)).contains(&p) }
                            else { base == 0x100 || declared.contains(&p)
                                || readers.iter().any(|(b, cell, _, read)| *b == base && cell.is_none() && read.contains(&p)) };
                        if belongs { touched.insert(p); }
                    }
                    assert_eq!(hit.overlap_inclusive, (*touched.first().expect("lo"), *touched.last().expect("hi")));
                    assert_eq!(hit.provenance.contains(&OverlapProvenance::WithinDeclaredExtent), touched.iter().any(|p| declared.contains(p)));
                    assert_eq!(hit.provenance.contains(&OverlapProvenance::ObservedOutsideExtent), touched.iter().any(|p| !declared.contains(p)));
                }
                let mut expected = BTreeSet::new();
                for (i, w) in writes[..completed].iter().enumerate() {
                    let site = Some(Pc(0, 100+i as u64));
                    for (base, size) in sizes {
                        if base == 0x100 || w.range(base..base+size).next().is_some()
                            || readers.iter().any(|(b,c,_,read)| *b == base && c.is_none() && !read.is_disjoint(w)) {
                            expected.insert(((base, LayoutKind::Global, None), site));
                        }
                    }
                    for width in [8,32] {
                        if w.range(0x100..0x100+u64::from(width / 8)).next().is_some() {
                            expected.insert(((0x100, LayoutKind::PointerCell, Some(width)), site));
                        }
                    }
                }
                assert_eq!(witnesses, expected, "case={case} budget={budget}");
                assert!(previous.is_subset(&witnesses));
                previous = witnesses;
            }
            assert_eq!(completed, writes.len());
        }
        Ok(())
    }

    #[test]
    fn audit_majority_includes_whole_hulls_and_ties() {
        assert_eq!(majority(&mut [(4, 6), (5, 9), (0, 100), (7, 8)], 3), Some((4, 9)));
        assert_eq!(majority(&mut [(0, 0), (1, 1), (2, 2), (3, 3)], 3), Some((0, 3)));
        assert_eq!(majority(&mut [(0, u64::MAX), (0, 0)], 2), Some((0, u64::MAX)));
    }

    #[test]
    fn audit_counts_callers_not_sites_or_symbolic_offsets() -> Result<(), String> {
        let callee = Pc(1, 10);
        let mut rows = vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = callee;
            fixture.edit_local().inputs = vec![1];
            fixture
        }];
        for pc in 1..=4 {
            let v = if pc == 4 { 99 } else { pc };
            let calls = (0..if pc == 4 { 10 } else { 1 }).map(|i| CallEdge {
                target: callee, kind: EdgeKind::Direct, source: Pc(1, pc * 100 + i), reads: None, location: None,
                args: vec![CallSiteArg { register: 1, value: CallArgValue::Const { v } }],
            }).collect();
            rows.push({
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(1, pc);
                fixture.edit_joined().calls = calls;
                fixture
            });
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
        index.header.semantic_contract.abi = "o32".into();
        let pc = 0xffff_ffff_8000_4200;
        index.header.semantic_contract.memory_regions = vec![crate::GlobalRegion { start: pc, end: pc + 0x100 }];
        index.functions.push({
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, pc);
            fixture.edit_identity().blocks = 1;
            fixture
        });
        for e in &mut index.functions[4].edit_joined().calls { e.args[0].value = CallArgValue::Const { v: 0x8000_4200 }; }
        assert_eq!(outlier_callers(&index, 4, 0.75, 1, false)?.outliers[0].argument_group, "code_pointer");
        index.header.semantic_contract.code_ranges = vec![
            (0x1_8000_4200, 0x1_8000_4204),
            (0xffff_ffff_8000_4200, 0xffff_ffff_8000_4210),
        ];
        for (v, expected) in [(0x8000_4202, "data_pointer"), (0x1_8000_4200, "scalar")] {
            for e in &mut index.functions[4].edit_joined().calls { e.args[0].value = CallArgValue::Const { v }; }
            assert_eq!(outlier_callers(&index, 4, 0.75, 1, false)?.outliers[0].argument_group, expected, "{v:#x}");
        }
        index.header.semantic_contract.isa = "gba".into();
        index.header.semantic_contract.abi = arch_common::abi::AAPCS.name.into();
        index.header.semantic_contract.code_ranges = vec![(0x0800_0000, 0x0800_0100)];
        index.header.semantic_contract.memory_regions.clear();
        for (v, expected) in [(0x0800_0003, "code_pointer"), (0x0800_0002, "scalar")] {
            for e in &mut index.functions[4].edit_joined().calls { e.args[0].value = CallArgValue::Const { v }; }
            assert_eq!(outlier_callers(&index, 4, 0.75, 1, false)?.outliers[0].argument_group, expected, "{v:#x}");
        }
        index.header.semantic_contract.isa = "x86".into();
        index.header.semantic_contract.abi = arch_common::abi::SYSV.name.into();
        index.header.semantic_contract.code_ranges = vec![(0x0000_8000_0000_0000, 0x0000_8000_0000_0100)];
        for e in &mut index.functions[4].edit_joined().calls { e.args[0].value = CallArgValue::Const { v: 0x0000_8000_0000_0000 }; }
        assert_eq!(outlier_callers(&index, 4, 0.75, 1, false)?.outliers[0].argument_group, "scalar");
        index.functions[1].edit_joined().calls[0].args[0].value = CallArgValue::Frame { off: 1 };
        assert_eq!(outlier_callers(&index, 4, 0.85, 1, false)?.groups_with_majority, 0);
        Ok(())
    }

    #[test]
    fn guards_require_the_pointer_producing_instruction_and_valid_wire_geometry() {
        let read = Access { base: 0x2000, width: 64, address_bits: 64,
            stride: 8, index_kind: Some(crate::AccessIndexKind::Value), bounds: Some((0, 3)), source: Some(Pc(0, 12)),
            local_guard_upper: Some(3), ..Default::default() };
        let mut idx = Index::default();
        idx.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), "x86", arch_common::abi::SYSV.name, Default::default());
        let site = crate::IndirectRecord { source: read.source, block: Some(0), kind: crate::SiteKind::IndirectJump,
            origin: crate::SiteOrigin::Table, completeness: crate::Completeness::Open, location: Some(read.base),
            reason: None, targets: vec![], evidence: Default::default() };
        idx.functions.push({
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().blocks = 1;
            fixture.edit_local().accesses = vec![read.clone()];
            fixture.edit_joined().indirect_sites = Some(vec![site]);
            fixture.edit_joined().direct_globals = crate::GlobalFootprint::unknown();
            fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
            fixture
        });
        let guard = |idx: &Index| rom_table_candidates(idx, &BTreeSet::new(), None)[0].local_guard_upper;
        assert_eq!(guard(&idx), None, "no fallback to a coincident transfer PC");
        idx.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].evidence.load_source = read.source;
        assert_eq!(guard(&idx), Some(3));
        idx.validate(1).expect("unique load");
        let mut numeric = idx.clone();
        let c = &mut numeric.header.semantic_contract;
        c.admission.code_sha256 = Some([5; 32]);
        c.assumptions.frame = ir_analysis::frame::FrameContract::AbiPrivateLocals;
        let (placement, admission) = (c.placement, c.admission);
        numeric.functions[0].edit_local().accesses[0].index_register = Some(2);
        numeric.functions[0].edit_joined().caller_ranges = Some(crate::CallerRanges {
            sites: 1, callers_closed: true, registers: vec![crate::RegisterFact {
                register: 2, bits: 64, unsigned: (0, 3), signed: (0, 3), known_zero: !3, known_one: 0,
            }],
        });
        let other = numeric.clone();
        let token = crate::AdmissionCapabilities::numeric(&numeric, placement, false,
            crate::MxcsrAssumption::Checked, || Ok(admission)).token().expect("matching code");
        let bound = |idx| rom_table_candidates(idx, &BTreeSet::new(), Some(token))[0].caller_bound.map(|b| b.upper);
        assert_eq!(bound(&numeric), Some(3));
        assert_eq!(bound(&other), None, "identical rows in a different index are not authorized");
        for other in [None, Some(7)] {
            let mut pair = idx.clone();
            let row = &mut pair.functions[0];
            let source = Some(Pc(0, 8));
            row.edit_local().accesses.push(Access { source, local_guard_upper: other, ..read.clone() });
            let sites = row.edit_joined().indirect_sites.as_mut().expect("sites");
            let mut second = sites[0].clone();
            second.evidence.load_source = source;
            sites.push(second);
            for _ in 0..2 {
                let result = rom_table_candidates(&pair, &BTreeSet::new(), None);
                assert_eq!(result.len(), 1);
                assert_eq!(result[0].local_guard_upper, other);
                pair.functions[0].edit_joined().indirect_sites.as_mut().expect("sites").reverse();
            }
        }
        for extra in [Access { base: 0x3000, ..read.clone() }, Access { width: 8, local_guard_upper: None, ..read.clone() }] {
            idx.functions[0].edit_local().accesses.push(extra);
            assert_eq!(guard(&idx), None);
            assert!(idx.validate(1).is_err());
            idx.functions[0].edit_local().accesses.pop();
        }
        idx.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].evidence.load_source = Some(Pc(0, 16));
        assert!(idx.validate(1).is_err());
        let reads = [(&read, read.base)];
        assert_eq!(find_matching_table_read(&reads, read.base, Some(Pc(0, 16))).expect("geometry").2, None);
        assert_eq!(find_matching_table_read(&reads, read.base, read.source).expect("load").2, Some(3));
        for invalid in [Access { write: true, ..read.clone() }, Access { stride: 0, ..read.clone() },
            Access { bounds: None, ..read.clone() }, Access { local_guard_upper: Some(2), ..read.clone() },
            Access { source: None, ..read.clone() }] {
            let mut idx = Index { header: crate::Header { semantic_contract: crate::SemanticContract::new(
                &"a".repeat(40), "x86", arch_common::abi::SYSV.name, Default::default()), ..Default::default() }, ..Default::default() };
            idx.functions.push({
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_local().accesses = vec![read.clone()];
                fixture.edit_joined().direct_globals = crate::GlobalFootprint::unknown();
                fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
                fixture
            });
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
            address_bits: 32, ..Default::default() };
        index.functions = vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 1);
                fixture.edit_local().accesses = vec![access(0x0300_0010, 0, None, true)];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 2);
                fixture.edit_local().accesses = vec![
                access(0x0200_0010, 4, Some((0, 0x0040_0004)), false),
                access(0x02ff_0010, 4, Some((0, 0x0001_0000)), false),
                access(0xffff_fff0, 4, Some((0, 0x0100_0000)), false),
            ];
                fixture
            },
        ];
        let report = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!(report.overlap_count, 1);
        assert_eq!(report.overlaps[0].global_envelope_inclusive, (0x0300_0010, 0x0300_0013));
        assert!(report.overlaps[0].downstream_readers.is_empty());
        assert_eq!(report.incomplete_observations, 3);
        index.header.semantic_contract.memory_regions = vec![crate::GlobalRegion { start: 0, end: 16 },
            crate::GlobalRegion { start: 16, end: 32 }, crate::GlobalRegion { start: 0xffff_ff00, end: 0x1_0000_0000 }];
        index.functions[0].edit_local().accesses = vec![access(14, 0, None, true)];
        index.functions[1].edit_local().accesses = vec![access(16, 0, None, false)];
        let split = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!((split.complete, split.incomplete_observations), (1, 0));
        assert!(split.overlaps.iter().any(|o| o.overlap_inclusive == (16, 17) && o.downstream_readers.len() == 1));
        index.functions[0].edit_local().accesses = vec![access(6, 8, Some((0, 1)), true)];
        let parts = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!((parts.complete, parts.incomplete_observations), (1, 0));
        assert!(parts.overlaps.iter().any(|o| o.overlap_inclusive == (16, 17) && o.downstream_readers.len() == 1));
        index.functions[0].edit_local().accesses = vec![access(16, 0, None, true)];
        index.functions[1].edit_local().accesses = vec![access(6, 8, Some((0, 2)), false)];
        let readers = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert!(readers.overlaps.iter().any(|o| o.overlap_inclusive.0 == 16 && o.downstream_readers.len() == 1));
        index.functions[0].edit_local().accesses = vec![access(18, 0, None, true)];
        let gap = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert!(gap.overlaps.iter().all(|o| o.downstream_readers.is_empty()));
        index.functions[0].edit_local().accesses = vec![access(14, 0, None, true)];
        index.header.semantic_contract.memory_regions[1].start = 17;
        assert_eq!(blast_radius(&index, Pc(0, 1), None, None, 10)?.unmapped, 1);
        index.functions[0].edit_local().accesses = vec![access(0, 0, None, true)];
        index.functions[1].edit_local().accesses = vec![access(0xffff_fffc, 4, Some((0, 1)), false)];
        let wrap = blast_radius(&index, Pc(0, 1), None, None, 10)?;
        assert_eq!(wrap.incomplete_observations, 0);
        assert!(wrap.overlaps.iter().any(|o| o.overlap_inclusive == (0, 3) && o.downstream_readers.iter().any(|r| r.function == Pc(0, 2))));
        for (start, stride) in [(0xffff_fffc, 4), (0, -4)] {
            index.functions[0].edit_local().accesses = vec![access(start, stride, Some((0, 1)), true)];
            index.functions[1].edit_local().accesses = vec![access(0, 0, None, false), access(0xffff_fff4, 8, Some((0, 1)), false)];
            let report = blast_radius(&index, Pc(0, 1), None, None, 10)?;
            assert_eq!((report.complete, report.unbounded, report.incomplete_observations), (1, 0, 0));
            for span in [(0, 3), (0xffff_fffc, 0xffff_ffff)] {
                assert!(report.overlaps.iter().any(|o| o.overlap_inclusive == span && o.downstream_readers.iter().any(|r| r.function == Pc(0, 2))), "{report:?}");
            }
        }
        index.header.semantic_contract.memory_regions = vec![crate::GlobalRegion { start: 100, end: 120 }];
        index.objects.push(crate::ObjectName { base: 90, size: 20, name: "Hole".into(), ..Default::default() });
        index.functions[0].edit_local().accesses = vec![access(100, 0, None, true)];
        index.functions[1].edit_local().accesses = vec![access(100, 0, None, false)];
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
            base, offset, stride, width, address_bits: 32,
            bounds, write, cell: false, source: Some(source), ..Default::default()
        };
        let index = Index {
            header: crate::Header {
                semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "gba", arch_common::abi::AAPCS.name, Default::default()),
                ..Default::default()
            },
            objects: vec![
                ObjectName { base: 0x0200_0000, size: 16, name: "gTable".into(), ..Default::default() },
                ObjectName { base: 0x0200_0004, size: 4, name: "gGapUntouched".into(), ..Default::default() },
                ObjectName { base: 0x0200_0010, size: 8, name: "gAdjacent".into(), ..Default::default() },
            ],
            functions: vec![
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = writer_fn;
                    fixture.edit_identity().name = "writer".into();
                    fixture.edit_local().accesses = vec![
                        // Stride 16, width 32 bits (4 bytes) -> touches 0x0200_0000..0x0200_0004,
                        // 0x0200_0010..0x0200_0014, 0x0200_0020..0x0200_0024 (NEVER touches gap at +4!).
                        make_access(0x0200_0000, 0, 16, 32, Some((0, 0)), true, Pc(1, 0x1010)),
                        // Unbounded strided write: must fail closed when no --index-range is supplied.
                        make_access(0x0200_0100, 0, 4, 32, None, true, Pc(1, 0x1020)),
                    ];
                    fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                        block: Some(0), source: Some(Pc(1, 0x1030)), kind: SiteKind::IndirectJump,
                        origin: SiteOrigin::Table, completeness: Completeness::Exhaustive,
                        location: Some(0x0800_1000), reason: None, targets: vec![Pc(1, 0x0800_0100)],
                        evidence: Default::default(),
                    }]);
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = reader_fn;
                    fixture.edit_identity().name = "reader".into();
                    fixture.edit_local().accesses = vec![
                        make_access(0x0200_0010, 0, 0, 32, None, false, Pc(1, 0x2010)),
                    ];
                    fixture
                },
            ],
            ..Default::default()
        };
        // Sweep site 0x1010 with OOB index range 0..=2 -> hits gTable & gAdjacent, NOT gGapUntouched!
        let report = blast_radius(&index, writer_fn, Some(Pc(1, 0x1010)), Some((0, 2)), 16)?;
        assert_eq!((report.writes_considered, report.complete, report.unbounded), (1, 1, 0));
        assert_eq!(report.overlap_count, 2);
        assert_eq!(report.overlaps[0].global_name.as_deref(), Some("gTable"));
        assert_eq!(report.overlaps[0].overlap_inclusive, (0x0200_0000, 0x0200_0003));
        assert_eq!(report.overlaps[1].global_name.as_deref(), Some("gAdjacent"));
        assert_eq!(report.overlaps[1].overlap_inclusive, (0x0200_0010, 0x0200_0013));
        assert_eq!(report.overlaps[1].downstream_readers.len(), 1);
        assert_eq!(report.overlaps[1].downstream_readers[0].name, "reader");
        // Without --index-range, the unbounded write at 0x1020 must fail closed.
        let unbounded = blast_radius(&index, writer_fn, Some(Pc(1, 0x1020)), None, 16)?;
        assert_eq!((unbounded.complete, unbounded.unbounded, unbounded.overlap_count), (0, 1, 0));
        // Sparse unnamed table at 0x0200_0200 + 16*k (width 4): a 1-byte write at +4 MUST NOT hit the strided reader!
        let gap_writer = Pc(1, 0x3000);
        let strided_reader = Pc(1, 0x4000);
        let sparse_index = Index {
            functions: vec![
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = gap_writer;
                    fixture.edit_identity().name = "gap_writer".into();
                    fixture.edit_local().accesses = vec![make_access(0x0200_0204, 0, 0, 8, None, true, Pc(1, 0x3010))];
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = strided_reader;
                    fixture.edit_identity().name = "strided_reader".into();
                    fixture.edit_local().accesses = vec![make_access(0x0200_0200, 0, 16, 32, Some((0, 3)), false, Pc(1, 0x4010))];
                    fixture
                },
            ],
            ..Default::default()
        };
        let sparse_report = blast_radius(&sparse_index, gap_writer, None, None, 16)?;
        assert!(sparse_report.overlaps.iter().all(|o| o.downstream_readers.is_empty()), "{sparse_report:?}");
        // ROM table candidate collection picks up 0x0800_1000 with honest None bounds (no fabricated count).
        let tables = rom_table_candidates(&index, &BTreeSet::new(), None);
        assert_eq!(tables.len(), 1);
        assert_eq!((tables[0].table_base, tables[0].in_bounds_range), (0x0800_1000, None));

        // Mixed direct + strided layout: direct read at B and strided read at B+16*i; write at B+32 must hit!
        let mixed_idx = Index {
            functions: vec![
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(1, 0x5000);
                    fixture.edit_identity().name = "mixed_writer".into();
                    fixture.edit_local().accesses = vec![make_access(0x0200_0420, 0, 0, 32, None, true, Pc(1, 0x5010))];
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(1, 0x6000);
                    fixture.edit_identity().name = "mixed_reader".into();
                    fixture.edit_local().accesses = vec![
                        make_access(0x0200_0400, 0, 0, 32, None, false, Pc(1, 0x6010)),
                        make_access(0x0200_0400, 0, 16, 32, Some((0, 3)), false, Pc(1, 0x6020)),
                    ];
                    fixture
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
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(1, 0x7000);
                    fixture.edit_identity().name = "zero_writer".into();
                    fixture.edit_local().accesses = vec![make_access(0, 0, 0, 32, None, true, Pc(1, 0x7010))];
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(1, 0x8000);
                    fixture.edit_identity().name = "wrap_reader".into();
                    fixture.edit_local().accesses = vec![make_access(0xffff_fffc, 0, 4, 32, Some((0, 1)), false, Pc(1, 0x8010))];
                    fixture
                },
            ],
            ..Default::default()
        };
        let wrap_rep = blast_radius(&wrap_idx, Pc(1, 0x7000), None, None, 16)?;
        let wrap_hit = wrap_rep.overlaps.iter().find(|o| o.global_base == 0xffff_fffc).expect("wrapping layout hit");
        assert_eq!(wrap_hit.overlap_inclusive, (0, 3));
        assert_eq!(wrap_hit.downstream_readers[0].name, "wrap_reader");
        let mut reverse = wrap_idx;
        reverse.functions[0].edit_local().accesses[0].write = false;
        reverse.functions[1].edit_local().accesses[0].write = true;
        let reversed = blast_radius(&reverse, Pc(1, 0x8000), None, None, 16)?;
        assert_eq!(reversed.complete, 1);
        assert!(reversed.overlaps.iter().any(|o| o.overlap_inclusive == (0, 3) && o.downstream_readers.iter().any(|r| r.function == Pc(1, 0x7000))));

        // Single-element 8-byte write at 0x100 stride 4 vs 1-byte strided reads at 0x104..=0x10b must clamp at 0x107!
        let clamp_idx = Index {
            functions: vec![
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(1, 0x9000);
                    fixture.edit_identity().name = "one_elem_writer".into();
                    fixture.edit_local().accesses = vec![make_access(0x100, 0, 4, 64, Some((0, 0)), true, Pc(1, 0x9010))];
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(1, 0xa000);
                    fixture.edit_identity().name = "byte_reader".into();
                    fixture.edit_local().accesses = vec![make_access(0x104, 0, 1, 8, Some((0, 7)), false, Pc(1, 0xa010))];
                    fixture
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
            header: crate::Header {
                semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "x86", arch_common::abi::SYSV.name, Default::default()),
                ..Default::default()
            },
            functions: vec![
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(0, 0x1000);
                    fixture.edit_identity().name = "nonzero_lo".into();
                    fixture.edit_local().accesses = vec![Access {
                        base: 0x402000, offset: 0, stride: 8, width: 64, address_bits: 64,
                        bounds: Some((1, 2)), write: false, cell: false,
                        source: Some(Pc(0, 0x1010)), field_offset: None, cell_width: None,
                        ..Default::default()
                    }];
                    fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                        block: Some(0), source: Some(Pc(0, 0x1020)), kind: SiteKind::ComputedCall,
                        origin: SiteOrigin::Table, completeness: Completeness::Exhaustive,
                        location: Some(0x402008), reason: None, targets: vec![Pc(0, 0x1100)],
                        evidence: Default::default(),
                    }]);
                    fixture
                },
                {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = Pc(0, 0x2000);
                    fixture.edit_identity().name = "unrelated_array".into();
                    fixture.edit_local().accesses = vec![Access {
                        base: 0x403000, offset: 0, stride: 8, width: 64, address_bits: 64,
                        bounds: Some((0, 3)), write: false, cell: false,
                        source: Some(Pc(0, 0x2010)), field_offset: None, cell_width: None,
                        ..Default::default()
                    }];
                    fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                        block: Some(0), source: Some(Pc(0, 0x2020)), kind: SiteKind::IndirectJump,
                        origin: SiteOrigin::Unclassified, completeness: Completeness::Exhaustive,
                        location: None, reason: None, targets: vec![Pc(0, 0x2030)],
                        evidence: Default::default(),
                    }]);
                    fixture
                },
            ],
            ..Default::default()
        };
        let rom_cands = rom_table_candidates(&rom_idx, &BTreeSet::new(), None);
        assert_eq!(rom_cands.len(), 1, "{rom_cands:?}");
        assert_eq!((rom_cands[0].table_base, rom_cands[0].in_bounds_range), (0x402000, Some((1, 2))));
        let unsupported = Index { header: crate::Header::default(), ..rom_idx };
        assert!(rom_table_candidates(&unsupported, &BTreeSet::new(), None).is_empty());
        Ok(())
    }
}
