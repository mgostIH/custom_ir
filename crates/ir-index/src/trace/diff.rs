//! Bounded include-minus-exclude captures. A missing observation never
//! excludes a static edge. Without an index all keys are module offsets.
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
};

use crate::{
    Index, PublishedSummary,
    trace::{EdgeKind, Trace, Vptr},
};
use ir_analysis::Pc;
use serde::Serialize;
use serde_json::{Value, json};

const MAX_TRACES: usize = 64;
const MAX_INPUT_BYTES: usize = 64 << 20;
const MAX_KEYS: usize = 1 << 18;
const MAX_JOIN: usize = 4_000_000;
const MAX_RESULT: usize = 1 << 16;
const MAX_OUTPUT: usize = 4 << 20;

fn charge(left: &mut usize, work: usize, what: &str) -> Result<(), String> {
    *left = left.checked_sub(work).ok_or_else(|| format!("trace-diff aggregate {what} budget exceeded; use fewer observations or omit the index if static details are not needed"))?;
    Ok(())
}

fn validate(include: usize, exclude: usize, min_hits: u64) -> Result<(), String> {
    if include == 0 {
        return Err("trace-diff requires at least one --include".into());
    }
    if include + exclude > MAX_TRACES {
        return Err(format!(
            "trace-diff accepts at most {MAX_TRACES} traces total; got {include} included and {exclude} excluded"
        ));
    }
    if min_hits == 0 {
        return Err("--min-hits must be positive".into());
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Address {
    pub pc: u64,
    pub context: Option<u32>,
}

impl Address {
    pub fn exact(self) -> Option<Pc> {
        Some(Pc(self.context?, self.pc))
    }
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Edge {
    pub site: Address,
    pub target: Address,
    pub kind: EdgeKind,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Call {
    pub site: Address,
    pub target: Address,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Receiver {
    pub site: Address,
    pub receiver_addr: u64,
    pub vptr: Vptr,
    pub vptr_offset: Option<i64>,
    pub vptr_at_load: bool,
    pub owner: Option<Address>,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Range {
    pub site: Address,
    pub min_addr: u64,
    pub max_addr: u64,
    pub stride: Option<u64>,
    pub write: bool,
}

pub type Counts<K> = BTreeMap<K, u64>;

fn counter<'a, K: Ord>(
    counts: &'a mut Counts<K>,
    key: K,
    keys: &mut usize,
) -> Result<&'a mut u64, String> {
    use std::collections::btree_map::Entry;
    match counts.entry(key) {
        Entry::Occupied(e) => Ok(e.into_mut()),
        Entry::Vacant(e) => {
            charge(keys, 1, "key")?;
            Ok(e.insert(0))
        }
    }
}

fn add(total: &mut u64, n: u64) -> Result<(), String> {
    *total = total.checked_add(n).ok_or("trace-diff count overflow")?;
    Ok(())
}

fn merge<K: Ord>(dst: &mut Counts<K>, src: Counts<K>, exclude: bool) -> Result<(), String> {
    for (key, n) in src {
        if exclude {
            dst.remove(&key);
        } else {
            add(dst.entry(key).or_default(), n)?;
        }
    }
    Ok(())
}

#[derive(Default)]
pub struct Inventory {
    pub functions: Counts<Address>,
    pub blocks: Counts<Address>,
    pub edges: Counts<Edge>,
    pub samples: Counts<Call>,
    pub receivers: Counts<Receiver>,
    pub ranges: Counts<Range>,
}

#[derive(Default)]
struct Catalog<'a> {
    entries: BTreeMap<Pc, &'a PublishedSummary>,
    // Disjoint half-open synthetic windows, in address order rather than link order.
    windows: Vec<(u64, u64)>,
}

impl Catalog<'_> {
    fn main_image(&self, p: Address) -> bool {
        let i = self.windows.partition_point(|&(_, end)| end <= p.pc);
        self.windows.get(i).is_none_or(|&(start, _)| p.pc < start)
    }

    fn indexed(&self, p: Address) -> bool {
        p.exact().is_some_and(|p| self.entries.contains_key(&p))
    }

    fn record_entry(
        &self,
        functions: &mut Counts<Address>,
        p: Address,
        witnessed: bool,
        keys: &mut usize,
    ) -> Result<(), String> {
        if (witnessed && self.main_image(p)) || self.indexed(p) {
            *counter(functions, p, keys)? = 1;
        }
        Ok(())
    }
}

impl Inventory {
    fn observe(t: &Trace, catalog: &Catalog<'_>, keys: &mut usize) -> Result<Self, String> {
        let mut result = Self::default();
        let at = |pc, context| {
            let code = t.code(pc, context);
            let context = if t.architecture().is_some() {
                t.exact(code).map(|p| p.0)
            } else {
                code.1
            };
            Address {
                pc: code.0,
                context,
            }
        };
        for (&pc, &n) in &t.hits {
            add(counter(&mut result.blocks, at(pc, None), keys)?, n)?;
        }
        for (&Pc(c, pc), &n) in &t.contextual_hits {
            add(counter(&mut result.blocks, at(pc, Some(c)), keys)?, n)?;
        }
        // Landing at an indexed entry is observable even on an indirect
        // jump. Do not assign arbitrary interior PCs to nearby functions.
        for observation in t.observations.values() {
            catalog.record_entry(
                &mut result.functions,
                at(observation.site.unwrap_or(observation.entry), None),
                false,
                keys,
            )?;
        }
        for (&pc, edges) in &t.edges {
            for (e, &n) in edges {
                let site = at(pc, e.src_context);
                catalog.record_entry(&mut result.functions, site, false, keys)?;
                let target = at(e.dst, e.dst_context);
                if let Some(owner) = e.owner {
                    catalog.record_entry(
                        &mut result.functions,
                        at(owner, e.owner_context),
                        true,
                        keys,
                    )?;
                }
                add(
                    counter(
                        &mut result.edges,
                        Edge {
                            site,
                            target,
                            kind: e.kind,
                        },
                        keys,
                    )?,
                    n,
                )?;
            }
        }
        for (&pc, calls) in &t.call_samples {
            for c in calls {
                let site = at(pc, c.site_context);
                catalog.record_entry(&mut result.functions, site, false, keys)?;
                let target = at(c.callee, c.callee_context);
                if let Some(owner) = c.owner {
                    catalog.record_entry(
                        &mut result.functions,
                        at(owner, c.owner_context),
                        true,
                        keys,
                    )?;
                }
                add(
                    counter(&mut result.samples, Call { site, target }, keys)?,
                    1,
                )?;
            }
        }
        // Samples do not witness machine kind. Keep their keys independent
        // across captures, and deduplicate only for function hit totals.
        let mut entries = BTreeMap::new();
        for (edge, &n) in &result.edges {
            if (edge.kind != EdgeKind::IndirectJump && catalog.main_image(edge.target))
                || catalog.indexed(edge.target)
            {
                add(counter(&mut entries, edge.target, keys)?, n)?;
            }
        }
        for (&Call { site, target }, &n) in &result.samples {
            if !catalog.main_image(target) {
                continue;
            }
            let mut extra = n;
            for kind in [EdgeKind::DirectCall, EdgeKind::IndirectCall] {
                extra = extra.saturating_sub(
                    result
                        .edges
                        .get(&Edge { site, target, kind })
                        .copied()
                        .unwrap_or(0),
                );
            }
            if extra != 0 {
                add(counter(&mut entries, target, keys)?, extra)?;
            }
        }
        result.edges.retain(|e, _| e.kind != EdgeKind::DirectCall);
        for s in t.snapshots.values() {
            let code = t.snapshot_pc(s);
            catalog.record_entry(&mut result.functions, at(code.0, code.1), true, keys)?;
        }
        for (&pc, samples) in &t.vptr_samples {
            for v in samples {
                let owner = v.owner.map(|o| at(o, v.owner_context));
                if let Some(entry) = owner {
                    catalog.record_entry(&mut result.functions, entry, true, keys)?;
                }
                let site = at(pc, v.site_context);
                catalog.record_entry(&mut result.functions, site, false, keys)?;
                add(
                    counter(
                        &mut result.receivers,
                        Receiver {
                            site,
                            receiver_addr: v.receiver_addr,
                            vptr: v.vptr,
                            vptr_offset: v.vptr_offset,
                            vptr_at_load: v.vptr_at_load,
                            owner,
                        },
                        keys,
                    )?,
                    1,
                )?;
            }
        }
        for (&pc, ranges) in &t.mem_ranges {
            for m in ranges {
                let site = at(pc, m.context);
                catalog.record_entry(&mut result.functions, site, false, keys)?;
                add(
                    counter(
                        &mut result.ranges,
                        Range {
                            site,
                            min_addr: m.min_addr,
                            max_addr: m.max_addr,
                            stride: m.stride,
                            write: m.write,
                        },
                        keys,
                    )?,
                    1,
                )?;
            }
        }
        result.functions.extend(entries);
        for (&entry, &n) in &result.blocks {
            if catalog.indexed(entry) {
                let hits = counter(&mut result.functions, entry, keys)?;
                *hits = (*hits).max(n);
            }
        }
        Ok(result)
    }

    fn size(&self) -> usize {
        self.functions.len()
            + self.blocks.len()
            + self.edges.len()
            + self.samples.len()
            + self.receivers.len()
            + self.ranges.len()
    }

    fn threshold(&mut self, min: u64) {
        if min == 1 {
            return;
        }
        self.functions.retain(|_, n| *n >= min);
        self.blocks.retain(|_, n| *n >= min);
        self.edges.retain(|_, n| *n >= min);
        self.samples.retain(|_, n| *n >= min);
        self.receivers.retain(|_, n| *n >= min);
        self.ranges.retain(|_, n| *n >= min);
    }

    fn combine(&mut self, other: Self, exclude: bool) -> Result<(), String> {
        merge(&mut self.functions, other.functions, exclude)?;
        merge(&mut self.blocks, other.blocks, exclude)?;
        merge(&mut self.edges, other.edges, exclude)?;
        merge(&mut self.samples, other.samples, exclude)?;
        merge(&mut self.receivers, other.receivers, exclude)?;
        merge(&mut self.ranges, other.ranges, exclude)
    }
}

fn direct(kind: crate::EdgeKind) -> bool {
    matches!(
        kind,
        crate::EdgeKind::Direct | crate::EdgeKind::DirectExternal
    )
}

#[derive(Serialize)]
pub struct WriterSite<'a> {
    pub reader: Pc,
    pub site: Option<Pc>,
    pub accounting: crate::WriterAccounting,
    pub store: &'a crate::FieldWriter,
}

fn writer_sites<'a>(
    index: &'a Index,
    functions: &Counts<Address>,
    remaining: &mut usize,
    work: &mut usize,
) -> Result<BTreeMap<Pc, Vec<WriterSite<'a>>>, String> {
    let mut writers = BTreeMap::new();
    let observed = |Pc(context, pc)| {
        functions.contains_key(&Address {
            pc,
            context: Some(context),
        })
    };
    for reader in &index.functions {
        let sites = reader
            .joined()
            .indirect_sites
            .as_deref()
            .unwrap_or_default();
        charge(work, 1 + sites.len(), "join")?;
        let selected = observed(reader.entry);
        if selected {
            charge(
                work,
                reader.joined().calls.len()
                    + reader.call_facts().direct.len()
                    + reader.local().field_deps.len(),
                "join",
            )?;
            let footprint = |g: &crate::GlobalFootprint| g.reads.len() + g.writes.len();
            charge(
                remaining,
                reader.name.len().div_ceil(64)
                    + reader.joined().callback_stores.len()
                    + reader.local().field_deps.len()
                    + footprint(&reader.joined().direct_globals)
                    + footprint(&reader.joined().transitive_globals),
                "result",
            )?;
        }
        for s in sites {
            let Some(accounting) = s.evidence.writer_accounting else {
                continue;
            };
            charge(work, s.evidence.writers.len(), "join")?;
            if selected {
                charge(remaining, 1 + s.evidence.writers.len(), "result")?;
            }
            for store in &s.evidence.writers {
                if observed(store.function) {
                    charge(remaining, 1, "result")?;
                    writers
                        .entry(store.function)
                        .or_insert_with(Vec::new)
                        .push(WriterSite {
                            reader: reader.entry,
                            site: s.source,
                            accounting,
                            store,
                        });
                }
            }
        }
    }
    Ok(writers)
}

// A folded direct terminator and computed transfer name one block. PCs
// supply fallback identities only when a canonical block was not published.
fn call_counts(f: &PublishedSummary) -> (usize, usize) {
    let mut blocks = BTreeMap::<u32, Option<Pc>>::new();
    let mut pcs = BTreeSet::new();
    let mut anonymous = 0;
    for &(block, _, source) in &f.call_facts().direct {
        blocks.insert(block, source);
    }
    for s in f
        .joined()
        .indirect_sites
        .iter()
        .flatten()
        .filter(|s| s.kind != crate::SiteKind::IndirectJump)
    {
        if let Some(b) = s.block {
            blocks
                .entry(b)
                .and_modify(|pc| *pc = pc.or(s.source))
                .or_insert(s.source);
        } else if let Some(pc) = s.source {
            pcs.insert(pc);
        } else {
            anonymous += 1;
        }
    }
    pcs.extend(
        f.joined()
            .calls
            .iter()
            .filter(|e| direct(e.kind))
            .map(|e| e.source),
    );
    for &source in blocks.values().flatten() {
        pcs.remove(&source);
    }
    (
        anonymous + blocks.len() + pcs.len(),
        anonymous + blocks.values().filter(|p| p.is_none()).count(),
    )
}

fn static_facts(header: &crate::Header, f: &PublishedSummary, sites: &[WriterSite<'_>]) -> Value {
    let (calls, unsourced) = call_counts(f);
    let mut accounting = Vec::new();
    for s in f.joined().indirect_sites.iter().flatten() {
        if let Some(a) = s.evidence.writer_accounting {
            accounting.push(json!({"site":s.source,"accounting":a,"writers":s.evidence.writers,
                "installation_witnesses_coalesced":s.evidence.installation_witnesses_coalesced,
                "placement_witnesses_omitted":s.evidence.placement_witnesses_omitted,
                "scan_incomplete":s.evidence.scan_incomplete,"target_set_incomplete":s.evidence.target_set_incomplete}));
        }
    }
    let mut facts = json!({"name":f.name,"callback_stores":f.joined().callback_stores,"field_writers":sites,
        "direct_globals":f.joined().direct_globals,"transitive_globals":f.joined().transitive_globals,
        "field_deps_truncated":f.local().field_deps_truncated,"field_payload_incomplete":f.local().field_payload_incomplete,
        "call_sites":calls,"unsourced_call_sites":unsourced,"indirect_sites":f.joined().indirect_sites.as_ref().map(Vec::len)});
    facts["writer_accounting"] = Value::Array(accounting);
    facts["field_deps"] = Value::Array(f.field_effects(header).map(|d| json!(d)).collect());
    facts
}

/// Include/exclude sets of complete v2 capture documents (JSON or JSONL).
pub struct TraceDiffRequest<'a> {
    pub include: &'a [&'a str],
    pub exclude: &'a [&'a str],
    pub index: Option<&'a Index>,
    pub min_hits: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Coordinates {
    Static,
    Rva,
}

#[derive(Debug, Serialize)]
pub struct DiffHeader {
    pub provenance: &'static str,
    pub image_sha1: String,
    pub architecture: Option<&'static str>,
    pub coordinates: Coordinates,
    pub truncated: bool,
    pub min_hits: u64,
}

pub struct TraceDiff<'a> {
    pub header: DiffHeader,
    pub inventory: Inventory,
    pub writers: BTreeMap<Pc, Vec<WriterSite<'a>>>,
    entries: BTreeMap<Pc, &'a PublishedSummary>,
    index_header: Option<&'a crate::Header>,
}

pub fn diff(request: TraceDiffRequest<'_>) -> Result<TraceDiff<'_>, String> {
    let TraceDiffRequest {
        include,
        exclude,
        index,
        min_hits,
    } = request;
    validate(include.len(), exclude.len(), min_hits)?;
    let mut catalog = Catalog::default();
    let (mut bytes, mut keys, mut work) = (MAX_INPUT_BYTES, MAX_KEYS, MAX_JOIN);
    if let Some(index) = index {
        let libraries = &index.header.semantic_contract.linked_exports;
        charge(&mut work, index.functions.len() + libraries.len(), "join")?;
        // Archive validation excludes function entries in synthetic windows.
        // Only observed coordinates still need an image lookup.
        catalog
            .entries
            .extend(index.functions.iter().map(|f| (f.entry, f)));
        catalog.windows.extend(libraries.iter().map(|lib| {
            let p = lib.placement;
            (p.window, p.window + (p.end - p.start))
        }));
        catalog.windows.sort_unstable();
    }
    let mut identity: Option<(String, Option<&str>)> = None;
    let mut truncated = false;
    let mut result = Inventory::default();
    for (exclude, text) in include
        .iter()
        .map(|&t| (false, t))
        .chain(exclude.iter().map(|&t| (true, t)))
    {
        charge(&mut bytes, text.len(), "input")?;
        let trace = parse(text, index)?;
        if let Some((sha, arch)) = &identity {
            trace.check_image(sha)?;
            if trace.architecture() != *arch {
                return Err("trace architecture mismatch; use captures with the same arch field or supply a matching index to bind missing architecture information".into());
            }
        } else {
            identity = Some((trace.image_sha1.clone(), trace.architecture()));
        }
        truncated |= trace.truncated;
        let observed = Inventory::observe(&trace, &catalog, &mut keys)?;
        result.combine(observed, exclude)?;
    }
    let (sha, arch) = identity.expect("nonempty include");

    result.threshold(min_hits);
    let mut remaining = MAX_RESULT;
    charge(&mut remaining, result.size(), "result")?;
    let writers = index
        .filter(|_| !result.functions.is_empty())
        .map(|idx| writer_sites(idx, &result.functions, &mut remaining, &mut work))
        .transpose()?
        .unwrap_or_default();

    let header = DiffHeader {
        provenance: super::PROVENANCE,
        image_sha1: sha,
        architecture: arch,
        min_hits,
        truncated,
        coordinates: if index.is_some() {
            Coordinates::Static
        } else {
            Coordinates::Rva
        },
    };
    catalog.entries.retain(|pc, _| {
        result.functions.contains_key(&Address {
            pc: pc.1,
            context: Some(pc.0),
        })
    });
    Ok(TraceDiff {
        header,
        inventory: result,
        writers,
        entries: catalog.entries,
        index_header: index.map(|i| &i.header),
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DiffFormat {
    Text,
    Json,
}

impl<'a> TraceDiff<'a> {
    pub fn function(&self, pc: Pc) -> Option<&'a PublishedSummary> {
        self.entries.get(&pc).copied()
    }

    /// Stage the bounded presentation before writing any bytes to a caller.
    pub fn write(&self, format: DiffFormat, out: &mut impl Write) -> Result<(), String> {
        let json = format == DiffFormat::Json;
        let header = serde_json::to_value(&self.header).map_err(|e| e.to_string())?;
        let result = &self.inventory;
        let mut buffer = Output {
            bytes: Vec::new(),
            cap: MAX_OUTPUT,
        };
        let mut render = || -> io::Result<()> {
            let out = &mut buffer;
            if json {
                write!(out, "{{\"trace\":{header}")?;
            } else {
                writeln!(out, "Trace difference: {header}")?;
            }
            section(out, json, "functions", &result.functions, |entry| {
                let pc = entry.exact()?;
                Some(static_facts(
                    self.index_header?,
                    self.function(pc)?,
                    self.writers.get(&pc).map_or(&[], Vec::as_slice),
                ))
            })?;
            section(out, json, "block_pcs", &result.blocks, |_| None)?;
            section(out, json, "indirect_edges", &result.edges, |_| None)?;
            section(out, json, "call_samples", &result.samples, |_| None)?;
            section(out, json, "vptr_samples", &result.receivers, |_| None)?;
            section(out, json, "mem_ranges", &result.ranges, |_| None)?;
            if json {
                writeln!(out, "}}")?;
            }
            Ok(())
        };
        render()
            .and_then(|()| out.write_all(&buffer.bytes))
            .map_err(|e| e.to_string())
    }
}

struct Output {
    bytes: Vec<u8>,
    cap: usize,
}

impl Write for Output {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() > self.cap - self.bytes.len() {
            return Err(io::Error::other(
                "trace-diff aggregate output budget exceeded",
            ));
        }
        self.bytes.extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn parse(text: &str, index: Option<&Index>) -> Result<Trace, String> {
    let trace = if let Some(index) = index {
        let c = &index.header.semantic_contract;
        let base = super::static_base(&c.isa, c.placement).ok_or(
            "index image base unavailable; omit the index to compare image-relative offsets",
        )?;
        Trace::parse(text, &c.sha1, base)?.bind_isa(&c.isa)?
    } else {
        Trace::parse_rvas(text)?
    };
    if trace.trace_version != crate::trace::VERSION {
        return Err("trace-diff requires ir-trace v2".into());
    }
    Ok(trace)
}

fn section<K: Serialize>(
    out: &mut impl Write,
    json: bool,
    name: &str,
    counts: &Counts<K>,
    join: impl Fn(&K) -> Option<Value>,
) -> io::Result<()> {
    if json {
        write!(out, ",\"{name}\":[")?;
    } else {
        writeln!(out, "{name}:")?;
    }
    for (i, (key, hits)) in counts.iter().enumerate() {
        let mut row = serde_json::to_value(key)?;
        row["hits"] = (*hits).into();
        if let Some(facts) = join(key) {
            row["static"] = facts;
        }
        if json {
            if i != 0 {
                write!(out, ",")?;
            }
            crate::display::write_address_json(out, &row)?;
        } else {
            writeln!(out, "  {row}")?;
        }
    }
    if json {
        write!(out, "]")?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn merged_captures_reject_an_oversized_result_before_output() {
        use std::fmt::Write as _;
        let captures = (0..2).map(|n| {
            let mut text = format!(
                "{}\n",
                json!({"trace_version":2,"image_sha1":"1".repeat(40),"arch":"x86","module_base":0})
            );
            for pc in (n..MAX_RESULT + 1).step_by(2) {
                writeln!(text, r#"{{"kind":"hit","rva":{pc},"count":1}}"#).expect("string");
            }
            text
        });
        let docs: Vec<_> = captures.collect();
        let include: Vec<_> = docs.iter().map(String::as_str).collect();
        let error = diff(TraceDiffRequest {
            include: &include,
            exclude: &[],
            index: None,
            min_hits: 1,
        })
        .err()
        .expect("oversize");
        assert!(error.contains("aggregate result budget"), "{error}");
    }
    #[test]
    fn unplaced_mips_module_offsets_are_not_signed_addresses() -> Result<(), String> {
        let high = 0x8000_1000u64;
        let sha = "1".repeat(40);
        let doc = json!({"trace_version":2,"image_sha1":sha,"arch":"mips","module_base":0,"records":[
        {"kind":"hit","rva":high,"count":3},
        {"kind":"vptr_sample","site_rva":high,"receiver_addr":10,"vptr_rva":high,"vptr_offset":0}
    ]}).to_string();
        let mut out = Vec::new();

        diff(TraceDiffRequest {
            include: &[&doc],
            exclude: &[],
            index: None,
            min_hits: 1,
        })?
        .write(DiffFormat::Json, &mut out)?;
        let result: Value = serde_json::from_slice(&out).map_err(|e| e.to_string())?;
        assert_eq!(result["trace"]["coordinates"], "rva");
        assert_eq!(result["block_pcs"][0]["pc"], high);
        assert_eq!(result["vptr_samples"][0]["site"]["pc"], high);
        assert_eq!(
            Trace::parse_rvas(&doc)?.vptr_samples[&high][0].vptr,
            Vptr::Module(high)
        );
        let placed = Trace::parse(&doc, &sha, 0)?.bind_isa("mips")?;
        assert_eq!(placed.code(high, None).0, 0xffff_ffff_8000_1000);
        assert_eq!(
            placed.vptr_samples[&high][0].vptr,
            Vptr::Module(0xffff_ffff_8000_1000)
        );
        let rva = 0xffff_ffff_7fff_f000u64;
        let capture = |base: u64| {
            json!({"trace_version":2,"image_sha1":sha,"arch":"mips","module_base":base,
        "records":[{"kind":"hit","rva":rva,"count":3}]})
            .to_string()
        };
        let trace = Trace::parse_rvas(&capture(0x1000))?;
        assert_eq!(trace.hits[&rva], 3);
        assert_eq!(trace.code(rva, None).0, rva);
        assert!(Trace::parse_rvas(&capture(0xfff)).is_err());
        assert!(Trace::parse_rvas(&capture(0xffff_ffff_8000_0000)).is_err());
        Ok(())
    }

    #[test]
    fn discarded_direct_calls_and_distinct_samples_spend_the_key_budget() {
        let capture = |records: Value| {
            let doc = json!({"trace_version":2,"image_sha1":"1".repeat(40),"arch":"x86","module_base":0,"records":records});
            Trace::parse_rvas(&doc.to_string()).expect("trace")
        };
        let direct = capture(json!([
            {"kind":"edge","src_rva":4,"dst_rva":32,"edge_kind":"direct_call","count":1},
            {"kind":"edge","src_rva":8,"dst_rva":32,"edge_kind":"direct_call","count":1}
        ]));
        let samples = capture(json!([
            {"kind":"call_sample","site_rva":4,"callee_rva":32,"regs":{"rax":1}},
            {"kind":"call_sample","site_rva":8,"callee_rva":32,"regs":{"rax":2}}
        ]));
        let catalog = Catalog::default();
        let mut keys = 4;
        let first =
            Inventory::observe(&direct, &catalog, &mut keys).expect("two distinct direct calls");
        assert!(first.edges.is_empty());
        assert_eq!(first.functions.values().copied().collect::<Vec<_>>(), [2]);
        assert!(
            Inventory::observe(&samples, &catalog, &mut keys)
                .is_err_and(|e| e.contains("aggregate key budget"))
        );
    }

    #[test]
    fn static_fields_keep_pointee_geometry_and_parameter_word_arithmetic() {
        use crate::{Access, FieldDep, FieldRef, Mutation, ParamField};
        use ir_analysis::stride::AddressArithmetic;
        let header = crate::Header {
            semantic_contract: crate::SemanticContract::new(
                &"a".repeat(40),
                "mips",
                arch_common::abi::O32.name,
                Default::default(),
            ),
            ..Default::default()
        };
        let f = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_local().accesses = vec![Access {
                cell: true,
                cell_width: Some(32),
                address_bits: 64,
                width: 32,
                base: 0x2000,
                stride: 8,
                bounds: Some((1, 3)),
                site: Some((0, 0)),
                ..Default::default()
            }];
            fixture.edit_local().param_fields = vec![ParamField {
                site: (0, 1),
                register: 4,
                offset: 0,
                width: 32,
                write: true,
                source: None,
                guarded: false,
                guards: vec![],
                type_hint: None,
                arithmetic: AddressArithmetic::SignExtended {
                    word: ir_core::ast::Width::B32,
                    outer_offset: 0,
                },
            }];
            fixture.edit_local().field_deps = vec![FieldDep {
                read: Some(FieldRef::Global(0)),
                write: FieldRef::Parameter(0),
                effect: Mutation::Computed,
                amount: 0,
            }];
            fixture
        };
        let d = &static_facts(&header, &f, &[])["field_deps"][0];
        assert_eq!(d["read"]["stride"], 8);
        assert_eq!(d["read"]["bounds"], json!([1, 3]));
        assert_eq!(
            d["write"]["arithmetic"],
            json!(f.local().param_fields[0].arithmetic)
        );
        assert_ne!(d["write"]["arithmetic"], d["read"]["arithmetic"]);
    }

    #[test]
    fn writer_fanout_is_charged_before_rendering() {
        let target = Pc(0, 0x100);
        let writer = crate::FieldWriter {
            function: target,
            source: None,
            block: 0,
            instruction: 0,
            target,
            base: 0,
            stride: 0,
            count: Some(1),
            parameter: None,
            conditions: Default::default(),
        };
        let accounting = crate::WriterAccounting {
            field: crate::FieldKey {
                base: crate::FieldBase::GlobalBase(8),
                byte_offset: 0,
            },
            coverage: crate::WriterCoverage::OpaqueOrExternal,
            installation: None,
        };
        let site = crate::IndirectRecord {
            block: Some(0),
            source: None,
            kind: crate::SiteKind::ComputedCall,
            origin: crate::SiteOrigin::Field,
            completeness: crate::Completeness::Corroborated,
            location: None,
            targets: vec![target],
            reason: None,
            evidence: crate::IndirectEvidence {
                writers: vec![writer; 3],
                writer_accounting: Some(accounting),
                ..Default::default()
            },
        };
        let index = Index {
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 1);
                fixture.edit_joined().indirect_sites = Some(vec![site]);
                fixture
            }],
            ..Default::default()
        };
        let functions = BTreeMap::from([(
            Address {
                pc: target.1,
                context: Some(0),
            },
            1,
        )]);
        for (mut result, mut work, cause) in [(2, 5, "result"), (3, 4, "join")] {
            let failure = writer_sites(&index, &functions, &mut result, &mut work)
                .err()
                .expect("budget refusal");
            assert!(failure.contains(cause), "{failure}");
        }
    }
}
