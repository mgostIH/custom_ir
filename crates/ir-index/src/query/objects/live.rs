//! Presentation only: a sampled base is not an allocation identity or a
//! statement about the lifetime of the bytes at that address.
use super::{BTreeMap, BTreeSet, Field, FieldKey, Lookup, MAX_JOIN, Pc, Serialize, View, io};
use crate::trace::{MemRange, Trace, Vptr};

pub(super) const NOTE: &str = "Candidate instances only. Hits count sampled access PCs; read/write counts are overlapping range records, not instruction counts. Snapshots and probes need not be simultaneous.";
const LABEL: &str = "observed-runtime";
const MAX_VALUES: usize = 8;
const MAX_BYTES: usize = 16;

#[derive(Serialize)]
pub(super) struct Scope {
    provenance: &'static str,
    note: &'static str,
    truncated: bool,
}

impl Scope {
    pub(super) fn new(t: &Trace) -> Self { Self { provenance: LABEL, note: NOTE, truncated: t.truncated } }
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Sample {
    Vptr { base: u64, site: u64, value: Vptr, offset_attested: bool, at_load: bool },
    Snapshot { base: u64, id: String, bytes_hex: String },
    Range { base: u64, site: u64, write: bool, min_addr: u64, max_addr: u64 },
}

#[derive(Default, Serialize)]
pub(super) struct Activity {
    provenance: &'static str,
    hits: u64,
    read_ranges: usize,
    write_ranges: usize,
    vptr_samples: usize,
    instances: usize,
    samples: Vec<Sample>,
    samples_truncated: bool,
}

impl Activity {
    fn sample(&mut self, value: impl FnOnce() -> Sample) {
        if self.samples.len() < MAX_VALUES { self.samples.push(value()); }
        else { self.samples_truncated = true; }
    }
}

fn overlaps(range: &MemRange, start: u64, end: u64) -> bool {
    if start > range.max_addr || end < range.min_addr { return false; }
    let stride = range.stride.unwrap_or(1).max(1);
    let delta = start.saturating_sub(range.min_addr);
    delta.div_ceil(stride) <= (end.min(range.max_addr) - range.min_addr) / stride
}

fn runtime(t: &Trace, addr: u64) -> Option<u64> {
    t.module_base.checked_add(addr.checked_sub(t.image_base)?)
}

fn charge(left: &mut usize, n: usize) -> io::Result<()> {
    *left = left.checked_sub(n).ok_or_else(|| io::Error::other("runtime layout join exceeds witness budget; narrow the selector"))?;
    Ok(())
}

pub(super) fn annotate(lookup: &Lookup<'_, '_>, view: &View, t: &Trace,
    fields: &mut BTreeMap<FieldKey, Field<'_>>) -> io::Result<()> {
    let mut left = MAX_JOIN;
    let mut sources = BTreeMap::<FieldKey, BTreeSet<Pc>>::new();
    for &hit in &view.fields {
        // A routed hit's PC is a call, not the memory instruction.
        if hit.dispatcher.is_none() && hit.binding.is_none() && let Some(pc) = hit.source {
            sources.entry(hit.key()).or_default().insert(pc);
        }
    }
    let mut tables: BTreeSet<_> = view.methods.iter().map(|m| m.0).chain(view.stamps.iter().map(|s| s.stamp.table)).collect();
    let mut sites = BTreeMap::<Pc, BTreeSet<Pc>>::new();
    let mut inputs = BTreeMap::<Pc, Vec<String>>::new();
    for &(entry, reg) in &view.inputs {
        inputs.entry(entry).or_default().push(lookup.names.register(reg).to_string());
        if let Some(f) = lookup.atlas.row(lookup.index, entry) {
            // An explicit :rN selector suppresses expansion into related
            // methods. It does not erase this input's own table evidence.
            if view.methods.is_empty() && view.stamps.is_empty() {
                if lookup.names.abi.and_then(|a| a.args.first()).is_some_and(|r| r.0 == reg) {
                    tables.extend(f.method_slots.iter().map(|s| s.0));
                }
                tables.extend(f.receiver_stamps.iter().filter(|s| !s.returned && s.register == reg).map(|s| s.table));
            }
            for site in f.indirect_sites.iter().flatten() {
                charge(&mut left, 1)?;
                if let Some(pc) = site.source { sites.entry(pc).or_default().insert(entry); }
            }
        }
    }
    let mut bases = BTreeSet::new();
    let mut probes = BTreeMap::<i128, Vec<_>>::new();
    for (&pc, rows) in &t.vptr_samples {
        for v in rows {
            let known_table = matches!(v.vptr, Vptr::Module(table) if tables.contains(&table));
            let known_site = t.exact(t.code(pc, v.site_context)).and_then(|at| sites.get(&at)).is_some_and(|owners| {
                v.owner.map_or(owners.len() == 1, |o| t.exact(t.code(o, v.owner_context)).is_some_and(|p| owners.contains(&p)))
            });
            if !known_table && !(tables.is_empty() && known_site) { continue; }
            bases.insert(v.receiver_addr);
            // Generic probes read the receiver word. Keep the lack of an
            // attested displacement explicit, even at offset zero.
            probes.entry(i128::from(v.vptr_offset.unwrap_or(0))).or_default().push((pc, v));
        }
    }
    for c in t.call_samples.values().flatten() {
        let Some(regs) = t.exact(t.code(c.callee, c.callee_context)).and_then(|p| inputs.get(&p)) else { continue };
        charge(&mut left, regs.len())?;
        bases.extend(regs.iter().filter_map(|reg| c.regs.get(reg).copied()).filter(|&v| v != 0));
    }
    for s in t.snapshots.values() {
        let Some(regs) = t.exact(t.snapshot_pc(s)).and_then(|p| inputs.get(&p)) else { continue };
        charge(&mut left, regs.len())?;
        bases.extend(regs.iter().filter_map(|reg| u64::from_str_radix(&s.regs.get(reg)?[2..], 16).ok()).filter(|&v| v != 0));
    }
    let globals: BTreeSet<_> = view.global_base.and_then(|a| runtime(t, a)).into_iter().collect();
    let empty = BTreeSet::new();
    let pointer_width = lookup.names.abi.map(|abi| abi.pointer_displacement.word_width(abi.pointer_width).bits());
    let ranges: Vec<_> = t.mem_ranges.iter().flat_map(|(&pc, rows)| rows.iter().map(move |r| (pc, r))).collect();
    for (key, field) in fields {
        let mut a = Activity { provenance: LABEL, ..Default::default() };
        let pcs = sources.get(key).unwrap_or(&empty);
        for &pc in pcs {
            a.hits = a.hits.checked_add(t.hits_at(pc).unwrap_or(0)).ok_or_else(|| io::Error::other("layout hit count overflow"))?;
        }
        let mut observed = BTreeSet::new();
        let candidates = match field.root {
            "receiver" => &bases,
            "global" => &globals,
            _ => &BTreeSet::new(), // Never treat a pointer cell as its pointee.
        };
        if field.root == "receiver" && Some(field.width) == pointer_width && let Some(rows) = probes.get(&field.offset) {
            charge(&mut left, rows.len())?;
            for &(site, v) in rows {
                observed.insert(v.receiver_addr);
                a.vptr_samples += 1;
                a.sample(|| Sample::Vptr { base: v.receiver_addr, site, value: v.vptr,
                    offset_attested: v.vptr_offset.is_some(), at_load: v.vptr_at_load });
            }
        }
        let len = usize::from(field.width.div_ceil(8));
        let span = i128::from(field.width.div_ceil(8)) - 1;
        charge(&mut left, ranges.len())?;
        for &(site, range) in &ranges {
            let clamp = |x: i128| x.clamp(0, i128::from(u64::MAX)) as u64;
            let lo = clamp(i128::from(range.min_addr) - field.offset - span);
            let hi = clamp(i128::from(range.max_addr) - field.offset);
            let mut matched = false;
            for &base in candidates.range(lo..=hi) {
                charge(&mut left, 1)?;
                let Ok(start) = u64::try_from(i128::from(base) + field.offset) else { continue };
                let Ok(end) = u64::try_from(i128::from(start) + span) else { continue };
                if !overlaps(range, start, end) { continue; }
                matched = true;
                observed.insert(base);
                a.sample(|| Sample::Range { base, site, write: range.write, min_addr: range.min_addr, max_addr: range.max_addr });
            }
            if matched || candidates.is_empty() && t.exact(t.code(site, range.context)).is_some_and(|p| pcs.contains(&p)) {
                if range.write { a.write_ranges += 1; } else { a.read_ranges += 1; }
            }
        }
        if len <= MAX_BYTES && field.width.is_multiple_of(8) && !t.snapshots.is_empty() {
            charge(&mut left, candidates.len().saturating_mul(t.snapshots.len()))?;
            for &base in candidates {
                let Ok(start) = u64::try_from(i128::from(base) + field.offset) else { continue };
                for (id, s) in &t.snapshots {
                    let Some(i) = s.memory.partition_point(|m| m.addr <= start).checked_sub(1) else { continue };
                    let m = &s.memory[i];
                    let Ok(at) = usize::try_from(start - m.addr) else { continue };
                    let Some(bytes) = m.bytes.get(at..).and_then(|tail| tail.get(..len)) else { continue };
                    observed.insert(base);
                    a.sample(|| {
                        use std::fmt::Write as _;
                        let mut bytes_hex = String::with_capacity(len * 2);
                        for b in bytes { write!(bytes_hex, "{b:02x}").expect("string write"); }
                        Sample::Snapshot { base, id: id.clone(), bytes_hex }
                    });
                }
            }
        }
        a.instances = observed.len();
        field.runtime = Some(Box::new(a));
    }
    Ok(())
}
