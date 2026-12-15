//! A sampled base is a candidate, not an allocation or lifetime certificate.
use super::{BTreeMap, BTreeSet, Field, FieldKey, Lookup, MAX_JOIN, Pc, Serialize, View, io};
use crate::{AddressArithmetic, GlobalRegion, ImagePlacement, SemanticContract, trace::{MemRange, Snapshot, Trace, Vptr}};

const NOTE: &str = "Candidate instances only. Hits count sampled leaf access PCs, not execution through any specific binding. Read/write counts require address intersections. PC-only ranges and unbound receiver probes do not establish field activity. Method bindings assume an unadjusted receiver; installation offsets locate storage only. Snapshots and probes need not be simultaneous.";
const LABEL: &str = "observed-runtime";
const MAX_PER_KIND: u8 = 8;
enum Kind { Vptr, Range, Snapshot }
const MAX_BYTES: usize = 16;
type Input = (Pc, u16);

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub(super) struct Binding {
    pub(super) input: Input,
    pub(super) table: u64,
    pub(super) vptr_offset: i64,
    pub(super) installation: Option<(Pc, Pc)>,
}

#[derive(Serialize)]
pub(super) struct Scope {
    provenance: &'static str,
    pub(super) note: &'static str,
    pub(super) truncated: bool,
    pub(super) unbound_vptr_samples: usize,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Sample {
    Vptr { base: u64, site: u64, value: Vptr, binding: Binding, at_load: bool },
    Snapshot { base: u64, address: u64, id: String, bytes_hex: String, binding: Option<Binding> },
    Range { base: u64, address: u64, site: u64, write: bool, min_addr: u64, max_addr: u64, binding: Option<Binding> },
}

#[derive(Default, Serialize)]
pub(super) struct Activity {
    provenance: &'static str,
    hits: u64,
    read_ranges: usize,
    write_ranges: usize,
    pc_only_ranges: usize,
    vptr_samples: usize,
    instances: usize,
    samples: Vec<Sample>,
    #[serde(skip)]
    retained: [u8; 3],
    samples_truncated: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    projection_withheld: Option<&'static str>,
}

impl Activity {
    fn sample(&mut self, kind: Kind, value: impl FnOnce() -> Sample) {
        let count = &mut self.retained[kind as usize];
        if *count == MAX_PER_KIND { self.samples_truncated = true; return; }
        *count += 1;
        self.samples.push(value());
    }
}

fn overlaps(range: &MemRange, start: u64, end: u64) -> bool {
    if start > range.max_addr || end < range.min_addr { return false; }
    let stride = range.stride.unwrap_or(1).max(1);
    let delta = start.saturating_sub(range.min_addr);
    delta.div_ceil(stride) <= (end.min(range.max_addr) - range.min_addr) / stride
}

/// The cartridge aperture moves with the image, not with the RAM banks.
/// Classify the actual field, which may have a different anchor in a query.
fn runtime(c: &SemanticContract, t: &Trace, addr: u64, span: u64) -> Option<u64> {
    let end = addr.checked_add(span)?;
    if c.library_for(addr).is_some() || c.library_for(end).is_some() { return None; }
    let regions = &c.memory_regions;
    let region = GlobalRegion::containing(regions, addr);
    if region != GlobalRegion::containing(regions, end) { return None; }
    let module = match c.placement {
        ImagePlacement::Cartridge { .. } => {
            let banks = if regions.is_empty() { GlobalRegion::gba() } else { regions };
            GlobalRegion::containing(banks, t.image_base).is_some_and(|r| r.start <= addr && end < r.end)
        }
        ImagePlacement::Unmapped | ImagePlacement::Elf64 { .. } | ImagePlacement::Pe32Plus { .. } | ImagePlacement::MappedBoot { .. } =>
            addr >= t.image_base && (regions.is_empty() || region.is_some()),
    };
    if module { t.module_base.checked_add(addr.checked_sub(t.image_base)?) } else { Some(addr) }
}

/// ParamField offsets already include the outer displacement. Only the
/// architectural low-word operation wraps; never wrap a sampled byte span.
fn project(base: u64, offset: i128, form: AddressArithmetic, span: u64, limit: u64) -> Option<u64> {
    let start = match form {
        AddressArithmetic::Native => i128::from(base) + offset,
        AddressArithmetic::SignExtended { word, outer_offset } => {
            let inner = i64::try_from(offset - i128::from(outer_offset)).ok()?;
            let shift = 64 - word.bits();
            let low = base.wrapping_add_signed(inner);
            let signed = ((low << shift) as i64 >> shift) as u64;
            i128::from(signed.wrapping_add_signed(outer_offset))
        }
    };
    let start = u64::try_from(start).ok()?;
    (start.checked_add(span)? <= limit).then_some(start)
}

fn snapshot_bytes(s: &Snapshot, mut start: u64, mut dst: &mut [u8]) -> Option<()> {
    let first = s.memory.partition_point(|m| m.addr <= start).checked_sub(1)?;
    for m in &s.memory[first..] {
        let at = usize::try_from(start.checked_sub(m.addr)?).ok()?;
        let src = m.bytes.get(at..)?;
        let n = src.len().min(dst.len());
        dst[..n].copy_from_slice(&src[..n]);
        dst = &mut dst[n..];
        if dst.is_empty() { return Some(()); }
        start = start.checked_add(n as u64)?;
    }
    None
}

fn charge(left: &mut usize, n: usize) -> io::Result<()> {
    *left = left.checked_sub(n).ok_or_else(|| io::Error::other("runtime layout join exceeds witness budget; narrow the selector"))?;
    Ok(())
}

#[derive(Default)]
struct Origins { pcs: BTreeSet<Pc>, inputs: BTreeSet<Input>, globals: BTreeSet<u64> }

pub(super) fn annotate(lookup: &Lookup<'_, '_>, view: &View, t: &Trace,
    fields: &mut BTreeMap<FieldKey, Field<'_>>) -> io::Result<Scope> {
    let mut left = MAX_JOIN;
    let mut scope = Scope { provenance: LABEL, note: NOTE, truncated: t.truncated || t.supplement_truncated, unbound_vptr_samples: 0 };
    let mut sources = BTreeMap::<FieldKey, Origins>::new();
    for &hit in &view.fields {
        let origins = sources.entry(hit.key()).or_default();
        origins.inputs.extend(hit.input);
        origins.globals.extend(hit.address);
        // For a delegated placement `source` is the leaf access and
        // `binding` is the call. Only a dispatcher row replaces the PC.
        if hit.dispatcher.is_none() && let Some(pc) = hit.source { origins.pcs.insert(pc); }
    }
    let contract = &lookup.index.header.semantic_contract;
    let abi = lookup.names.abi;
    let limit = abi.map_or(u64::MAX, |a| u64::MAX >> (64 - a.pointer_width.bits()));
    let pointer_width = abi.map(|a| a.pointer_displacement.word_width(a.pointer_width).bits());
    let mut inputs = BTreeMap::<Pc, Vec<(u16, String)>>::new();
    // A register at a shared method does not identify a selected table.
    if view.selected_table.is_none() {
        for &(entry, reg) in &view.inputs {
            inputs.entry(entry).or_default().push((reg, lookup.names.register(reg).to_string()));
        }
    }
    let mut bases = BTreeMap::<Input, BTreeSet<(u64, Option<Binding>)>>::new();
    let mut probes = BTreeMap::<i128, Vec<_>>::new();
    for (&pc, rows) in &t.vptr_samples {
        for v in rows {
            let Some(offset) = v.vptr_offset else { scope.unbound_vptr_samples += 1; continue };
            let bound = match v.vptr {
                Vptr::Module(table) if contract.library_for(table).is_none() => view.probe_bindings.get(&(table, offset)),
                Vptr::Module(_) | Vptr::External(_) => None,
            };
            let Some((bound, width)) = bound.zip(pointer_width) else { scope.unbound_vptr_samples += 1; continue };
            let span = u64::from(width.div_ceil(8)) - 1;
            let Some(address) = project(v.receiver_addr, offset.into(), AddressArithmetic::Native, span, limit) else {
                scope.unbound_vptr_samples += 1;
                continue;
            };
            charge(&mut left, bound.len())?;
            for &binding in bound { bases.entry(binding.input).or_default().insert((v.receiver_addr, Some(binding))); }
            probes.entry(offset.into()).or_default().push((pc, v, address, bound));
        }
    }
    for c in t.call_samples.values().flatten() {
        let Some((entry, regs)) = t.exact(t.code(c.callee, c.callee_context)).and_then(|p| inputs.get_key_value(&p)) else { continue };
        charge(&mut left, regs.len())?;
        for (reg, name) in regs {
            if let Some(&v) = c.regs.get(name) && v != 0 { bases.entry((*entry,*reg)).or_default().insert((v, None)); }
        }
    }
    for (_, s) in t.layout_snapshots() {
        let Some((entry, regs)) = t.exact(t.snapshot_pc(s)).and_then(|p| inputs.get_key_value(&p)) else { continue };
        charge(&mut left, regs.len())?;
        for (reg, name) in regs {
            if let Some(raw) = s.regs.get(name) && let Ok(v) = u64::from_str_radix(&raw[2..], 16) && v != 0 {
                bases.entry((*entry,*reg)).or_default().insert((v, None));
            }
        }
    }
    let ranges: Vec<_> = t.mem_ranges.iter().flat_map(|(&pc, rows)| rows.iter().map(move |r| (pc, r))).collect();
    for (key, field) in fields {
        let mut a = Activity { provenance: LABEL, ..Default::default() };
        let Origins { pcs, inputs, globals } = &sources[key];
        for &pc in pcs {
            a.hits = a.hits.checked_add(t.hits_at(pc).unwrap_or(0)).ok_or_else(|| io::Error::other("layout hit count overflow"))?;
        }
        let len = usize::from(field.width.div_ceil(8));
        let span = (len - 1) as u64;
        let mut observed = BTreeSet::new();
        // Sort by effective address, not by input: a low-word extension can
        // reverse the order or map several distinct bases to the same field.
        let mut candidates = BTreeMap::<u64, BTreeSet<_>>::new();
        if field.stride != 0 {
            a.projection_withheld = Some("strided field requires an element index");
        } else if field.root == "global" {
            let base = view.global_base.and_then(|anchor| runtime(contract, t, anchor, 0));
            for &addr in globals {
                if let Some(start) = runtime(contract, t, addr, span)
                    && start.checked_add(span).is_some_and(|end| end <= limit) {
                    candidates.entry(start).or_default().insert((base.unwrap_or(start), None));
                }
            }
        } else if field.root == "receiver" {
            for set in inputs.iter().filter_map(|input| bases.get(input)) {
                charge(&mut left, set.len())?;
                for &(base, binding) in set {
                    if let Some(start) = project(base, field.offset, field.arithmetic, span, limit) {
                        candidates.entry(start).or_default().insert((base, binding));
                    }
                }
            }
            if Some(field.width) == pointer_width && let Some(rows) = probes.get(&field.offset) {
                for &(site, v, address, bound) in rows {
                    charge(&mut left, bound.len())?;
                    let Some(set) = candidates.get(&address) else { continue };
                    let mut matched = false;
                    for &binding in bound {
                        if !set.contains(&(v.receiver_addr, Some(binding))) { continue; }
                        matched = true;
                        observed.insert(v.receiver_addr);
                        a.sample(Kind::Vptr, || Sample::Vptr { base: v.receiver_addr, site, value: v.vptr, binding, at_load: v.vptr_at_load });
                    }
                    a.vptr_samples += usize::from(matched);
                }
            }
        }
        charge(&mut left, ranges.len())?;
        for &(site, range) in &ranges {
            let mut matched = false;
            for (&start, placements) in candidates.range(range.min_addr.saturating_sub(span)..=range.max_addr) {
                charge(&mut left, placements.len())?;
                if !overlaps(range, start, start + span) { continue; }
                matched = true;
                for &(base, binding) in placements {
                    observed.insert(base);
                    a.sample(Kind::Range, || Sample::Range { base, address: start, site, write: range.write,
                        min_addr: range.min_addr, max_addr: range.max_addr, binding });
                }
            }
            if matched {
                if range.write { a.write_ranges += 1; } else { a.read_ranges += 1; }
            } else if t.exact(t.code(site, range.context)).is_some_and(|p| pcs.contains(&p)) { a.pc_only_ranges += 1; }
        }
        if len <= MAX_BYTES && field.width.is_multiple_of(8) && t.layout_snapshot_count() != 0 {
            let mut bytes = [0; MAX_BYTES];
            for (&start, placements) in &candidates {
                charge(&mut left, placements.len().saturating_mul(t.layout_snapshot_count()))?;
                for (id, s) in t.layout_snapshots() {
                    if snapshot_bytes(s, start, &mut bytes[..len]).is_none() { continue; }
                    for &(base, binding) in placements {
                        observed.insert(base);
                        a.sample(Kind::Snapshot, || {
                            use std::fmt::Write as _;
                            let mut bytes_hex = String::with_capacity(len * 2);
                            for b in &bytes[..len] { write!(bytes_hex, "{b:02x}").expect("string write"); }
                            Sample::Snapshot { base, address: start, id: id.clone(), bytes_hex, binding }
                        });
                    }
                }
            }
        }
        a.instances = observed.len();
        field.runtime = Some(Box::new(a));
    }
    Ok(scope)
}

#[test]
fn hot_ranges_leave_room_for_snapshot_bytes() {
    let mut a = Activity::default();
    let range = || Sample::Range { base: 1, address: 2, site: 3, write: false, min_addr: 1, max_addr: 4, binding: None };
    for _ in 0..8 { a.sample(Kind::Range, range); }
    a.sample(Kind::Snapshot, || Sample::Snapshot { base: 1, address: 2, id: "first".into(), bytes_hex: "12".into(), binding: None });
    assert!(!a.samples_truncated);
    a.sample(Kind::Range, range);
    a.sample(Kind::Snapshot, || Sample::Snapshot { base: 1, address: 2, id: "second".into(), bytes_hex: "ab".into(), binding: None });
    assert!(a.samples_truncated);
    assert_eq!(a.samples.len(), 10);
    assert!(matches!(&a.samples[9], Sample::Snapshot { bytes_hex, .. } if bytes_hex == "ab"));
}
