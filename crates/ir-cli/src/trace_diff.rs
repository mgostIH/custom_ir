//! Set algebra on observations. A static join is presentation, never a new edge.
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}, path::Path};

use ir_analysis::Pc;
use ir_index::{PublishedSummary, Index, WorkspaceSession, trace::{EdgeKind, Trace, Vptr}};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::{format::TextFormat, overlay::argument};

pub(super) const USAGE: &str = "\
Find observations present in one set of captures but absent from another.
Usage: custom-ir trace-diff --include TRACE... [--exclude TRACE...] [--index INDEX]
                          [--min-hits N] [--format text|json]
Example: custom-ir trace-diff --include failing.json --exclude passing.json

  --include TRACE...  Sum hits by key across these ir-trace v2 files. Required; repeatable.
  --exclude TRACE...  Drop a key if any of these files contains it, even once. Repeatable.
  --min-hits N        Keep included totals of at least N (positive, default 1).
  --index INDEX       Add static facts for matching functions and use indexed addresses
                      for code and module vptrs. Otherwise use image-relative offsets.
                      Raw memory and receiver addresses never move.
  --format text|json  Print grouped results as text (default) or JSON.

Compares functions, block PCs, indirect edges, call samples, receiver samples and
memory ranges. Calls, owners, snapshots or observed indexed entries identify functions;
a hit alone identifies a block PC. A truncated capture cannot establish absence.
Use one image and architecture. Limits: 64 files, 16 MiB each, 64 MiB total,
65536 result items including static details, and 4 MiB of output.";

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

pub(super) fn schema(format: &Value) -> Value {
    let payload = json!({"oneOf":[{"type":"object","required":["trace_version","image_sha1","module_base","records"]},
        {"type":"string","pattern":r"^\s*\{"}]});
    json!({"include":{"type":"array","minItems":1,"maxItems":MAX_TRACES,"items":payload},
        "exclude":{"type":"array","maxItems":MAX_TRACES,"items":payload},
        "min_hits":{"type":"integer","minimum":1},"format":format})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Inline {
    include: Vec<Value>,
    #[serde(default)] exclude: Vec<Value>,
    #[serde(default = "one")] min_hits: u64,
    #[serde(default)] format: TextFormat,
}

fn one() -> u64 { 1 }

impl Inline {
    pub(super) fn validate(&self) -> Result<(), String> {
        validate(self.include.len(), self.exclude.len(), self.min_hits)?;
        if self.include.iter().chain(&self.exclude).any(|p| {
            !p.as_str().is_some_and(|s| s.trim_start().starts_with('{')) && !p.get("records").is_some_and(Value::is_array)
        }) { return Err("expected inline trace JSON or NDJSON; paths are forbidden".into()); }
        Ok(())
    }

    pub(super) fn write(self, session: Option<&mut WorkspaceSession>, cap: usize, out: &mut impl Write) -> Result<(), String> {
        let payload = |v| Ok(if let Value::String(text) = v { text } else { v.to_string() });
        diff(self.include.into_iter().map(payload), self.exclude.into_iter().map(payload),
            session, self.min_hits, self.format, cap.min(MAX_OUTPUT), out)
    }
}

fn validate(include: usize, exclude: usize, min_hits: u64) -> Result<(), String> {
    if include == 0 { return Err("trace-diff requires at least one --include".into()); }
    if include + exclude > MAX_TRACES { return Err(format!("trace-diff accepts at most {MAX_TRACES} traces total; got {include} included and {exclude} excluded")); }
    if min_hits == 0 { return Err("--min-hits must be positive".into()); }
    Ok(())
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let (mut include, mut exclude) = (Vec::new(), Vec::new());
    let (mut index, mut min, mut format) = (None, None, None);
    let mut args = args.into_iter().peekable();
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--include" | "--exclude" => {
                let paths = if flag == "--include" { &mut include } else { &mut exclude };
                paths.push(argument(&flag, &mut args)?);
                while let Some(path) = args.next_if(|s| !s.starts_with('-')) { paths.push(path); }
            }
            "--index" if index.is_none() => index = Some(argument(&flag, &mut args)?),
            "--min-hits" if min.is_none() => min = Some(argument(&flag, &mut args)?.parse().map_err(|_| "--min-hits expects a positive integer")?),
            "--format" if format.is_none() => format = Some(match argument(&flag, &mut args)?.as_str() {
                "text" => TextFormat::Text, "json" => TextFormat::Json, _ => return Err("--format expects text or json".into()),
            }),
            _ => return Err(format!("unknown or repeated trace-diff option {flag}")),
        }
    }
    let min = min.unwrap_or(1);
    validate(include.len(), exclude.len(), min)?;
    let mut session = index.map(WorkspaceSession::open).transpose()?;
    let load = |path: String| Trace::read_text(Path::new(&path)).map_err(|e| format!("{path}: {e}"));
    diff(include.into_iter().map(load), exclude.into_iter().map(load), session.as_mut(), min, format.unwrap_or_default(), MAX_OUTPUT, out)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Address { pc: u64, context: Option<u32> }

impl Address {
    fn exact(self) -> Option<Pc> { Some(Pc(self.context?, self.pc)) }
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Edge { site: Address, target: Address, kind: EdgeKind }

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Call { site: Address, target: Address }

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Receiver {
    site: Address, receiver_addr: u64, vptr: Vptr, vptr_offset: Option<i64>, vptr_at_load: bool,
    owner: Option<Address>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Range { site: Address, min_addr: u64, max_addr: u64, stride: Option<u64>, write: bool }

type Counts<K> = BTreeMap<K, u64>;

fn counter<'a, K: Ord>(counts: &'a mut Counts<K>, key: K, keys: &mut usize) -> Result<&'a mut u64, String> {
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
        if exclude { dst.remove(&key); } else { add(dst.entry(key).or_default(), n)?; }
    }
    Ok(())
}

#[derive(Default)]
struct Inventory {
    functions: Counts<Address>, blocks: Counts<Address>, edges: Counts<Edge>, samples: Counts<Call>,
    receivers: Counts<Receiver>, ranges: Counts<Range>,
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

    fn record_entry(&self, functions: &mut Counts<Address>, p: Address, witnessed: bool, keys: &mut usize) -> Result<(), String> {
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
            let context = if t.architecture().is_some() { t.exact(code).map(|p| p.0) } else { code.1 };
            Address { pc: code.0, context }
        };
        for (&pc, &n) in &t.hits { add(counter(&mut result.blocks, at(pc, None), keys)?, n)?; }
        for (&Pc(c, pc), &n) in &t.contextual_hits { add(counter(&mut result.blocks, at(pc, Some(c)), keys)?, n)?; }
        // Landing at an indexed entry is observable even on an indirect
        // jump. Do not assign arbitrary interior PCs to nearby functions.
        for observation in t.observations.values() {
            catalog.record_entry(&mut result.functions, at(observation.site.unwrap_or(observation.entry), None), false, keys)?;
        }
        for (&pc, edges) in &t.edges {
            for (e, &n) in edges {
                let site = at(pc, e.src_context);
                catalog.record_entry(&mut result.functions, site, false, keys)?;
                let target = at(e.dst, e.dst_context);
                if let Some(owner) = e.owner { catalog.record_entry(&mut result.functions, at(owner, e.owner_context), true, keys)?; }
                add(counter(&mut result.edges, Edge { site, target, kind: e.kind }, keys)?, n)?;
            }
        }
        for (&pc, calls) in &t.call_samples {
            for c in calls {
                let site = at(pc, c.site_context);
                catalog.record_entry(&mut result.functions, site, false, keys)?;
                let target = at(c.callee, c.callee_context);
                if let Some(owner) = c.owner { catalog.record_entry(&mut result.functions, at(owner, c.owner_context), true, keys)?; }
                add(counter(&mut result.samples, Call { site, target }, keys)?, 1)?;
            }
        }
        // Samples do not witness machine kind. Keep their keys independent
        // across captures, and deduplicate only for function hit totals.
        let mut entries = BTreeMap::new();
        for (edge, &n) in &result.edges {
            if (edge.kind != EdgeKind::IndirectJump && catalog.main_image(edge.target)) || catalog.indexed(edge.target) {
                add(counter(&mut entries, edge.target, keys)?, n)?;
            }
        }
        for (&Call { site, target }, &n) in &result.samples {
            if !catalog.main_image(target) { continue; }
            let mut extra = n;
            for kind in [EdgeKind::DirectCall, EdgeKind::IndirectCall] {
                extra = extra.saturating_sub(result.edges.get(&Edge { site, target, kind }).copied().unwrap_or(0));
            }
            if extra != 0 { add(counter(&mut entries, target, keys)?, extra)?; }
        }
        result.edges.retain(|e, _| e.kind != EdgeKind::DirectCall);
        for s in t.snapshots.values() {
            let code = t.snapshot_pc(s);
            catalog.record_entry(&mut result.functions, at(code.0, code.1), true, keys)?;
        }
        for (&pc, samples) in &t.vptr_samples {
            for v in samples {
                let owner = v.owner.map(|o| at(o, v.owner_context));
                if let Some(entry) = owner { catalog.record_entry(&mut result.functions, entry, true, keys)?; }
                let site = at(pc, v.site_context);
                catalog.record_entry(&mut result.functions, site, false, keys)?;
                add(counter(&mut result.receivers, Receiver { site, receiver_addr: v.receiver_addr,
                    vptr: v.vptr, vptr_offset: v.vptr_offset, vptr_at_load: v.vptr_at_load, owner }, keys)?, 1)?;
            }
        }
        for (&pc, ranges) in &t.mem_ranges {
            for m in ranges {
                let site = at(pc, m.context);
                catalog.record_entry(&mut result.functions, site, false, keys)?;
                add(counter(&mut result.ranges, Range { site, min_addr: m.min_addr, max_addr: m.max_addr,
                    stride: m.stride, write: m.write }, keys)?, 1)?;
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
        self.functions.len() + self.blocks.len() + self.edges.len() + self.samples.len() + self.receivers.len() + self.ranges.len()
    }

    fn threshold(&mut self, min: u64) {
        if min == 1 { return; }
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

fn direct(kind: ir_index::EdgeKind) -> bool {
    matches!(kind, ir_index::EdgeKind::Direct | ir_index::EdgeKind::DirectExternal)
}

#[derive(Serialize)]
struct WriterSite<'a> {
    reader: Pc,
    site: Option<Pc>,
    accounting: ir_index::WriterAccounting,
    store: &'a ir_index::FieldWriter,
}

fn writer_sites<'a>(index: &'a Index, functions: &Counts<Address>, remaining: &mut usize,
    work: &mut usize) -> Result<BTreeMap<Pc, Vec<WriterSite<'a>>>, String> {
    let mut writers = BTreeMap::new();
    let observed = |Pc(context, pc)| functions.contains_key(&Address { pc, context: Some(context) });
    for reader in &index.functions {
        let sites = reader.joined().indirect_sites.as_deref().unwrap_or_default();
        charge(work, 1 + sites.len(), "join")?;
        let selected = observed(reader.entry);
        if selected {
            charge(work, reader.joined().calls.len() + reader.call_facts().direct.len() + reader.local().field_deps.len(), "join")?;
            let footprint = |g: &ir_index::GlobalFootprint| g.reads.len() + g.writes.len();
            charge(remaining, reader.name.len().div_ceil(64) + reader.joined().callback_stores.len() + reader.local().field_deps.len()
                + footprint(&reader.joined().direct_globals) + footprint(&reader.joined().transitive_globals), "result")?;
        }
        for s in sites {
            let Some(accounting) = s.evidence.writer_accounting else { continue };
            charge(work, s.evidence.writers.len(), "join")?;
            if selected { charge(remaining, 1 + s.evidence.writers.len(), "result")?; }
            for store in &s.evidence.writers {
                if observed(store.function) {
                    charge(remaining, 1, "result")?;
                    writers.entry(store.function).or_insert_with(Vec::new).push(WriterSite {
                        reader: reader.entry, site: s.source, accounting, store,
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
    for &(block, _, source) in &f.call_facts().direct { blocks.insert(block, source); }
    for s in f.joined().indirect_sites.iter().flatten().filter(|s| s.kind != ir_index::SiteKind::IndirectJump) {
        if let Some(b) = s.block {
            blocks.entry(b).and_modify(|pc| *pc = pc.or(s.source)).or_insert(s.source);
        } else if let Some(pc) = s.source { pcs.insert(pc); }
        else { anonymous += 1; }
    }
    pcs.extend(f.joined().calls.iter().filter(|e| direct(e.kind)).map(|e| e.source));
    for &source in blocks.values().flatten() { pcs.remove(&source); }
    (anonymous + blocks.len() + pcs.len(), anonymous + blocks.values().filter(|p| p.is_none()).count())
}

fn static_facts(header: &ir_index::Header, f: &PublishedSummary, sites: &[WriterSite<'_>]) -> Value {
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

fn diff(include: impl Iterator<Item=Result<String, String>>, exclude: impl Iterator<Item=Result<String, String>>,
    session: Option<&mut WorkspaceSession>, min_hits: u64, format: TextFormat, cap: usize, out: &mut impl Write) -> Result<(), String> {
    let index = session.map(|s| s.report_snapshot()).transpose()?;
    let mut catalog = Catalog::default();
    let (mut bytes, mut keys, mut work) = (MAX_INPUT_BYTES, MAX_KEYS, MAX_JOIN);
    if let Some(index) = index {
        let libraries = &index.header.semantic_contract.linked_exports;
        charge(&mut work, index.functions.len() + libraries.len(), "join")?;
        // Archive validation excludes function entries in synthetic windows.
        // Only observed coordinates still need an image lookup.
        catalog.entries.extend(index.functions.iter().map(|f| (f.entry, f)));
        catalog.windows.extend(libraries.iter().map(|lib| {
            let p = lib.placement;
            (p.window, p.window + (p.end - p.start))
        }));
        catalog.windows.sort_unstable();
    }
    let mut identity: Option<(String, Option<&str>)> = None;
    let mut truncated = false;
    let mut result = Inventory::default();
    for (exclude, text) in include.map(|t| (false,t)).chain(exclude.map(|t| (true,t))) {
        let text = text?;
        charge(&mut bytes, text.len(), "input")?;
        let trace = parse(&text, index)?;
        if let Some((sha, arch)) = &identity {
            trace.check_image(sha)?;
            if trace.architecture() != *arch { return Err("trace architecture mismatch; use captures with the same arch field or supply a matching index to bind missing architecture information".into()); }
        } else { identity = Some((trace.image_sha1.clone(), trace.architecture())); }
        truncated |= trace.truncated;
        let observed = Inventory::observe(&trace, &catalog, &mut keys)?;
        result.combine(observed, exclude)?;
    }
    let (sha, arch) = identity.expect("nonempty include");
    let header = json!({"provenance":"observed-runtime","image_sha1":sha,"architecture":arch,"min_hits":min_hits,
        "truncated":truncated,"coordinates":if index.is_some() { "static" } else { "rva" }});
    let json = format == TextFormat::Json;
    result.threshold(min_hits);
    let mut remaining = MAX_RESULT;
    charge(&mut remaining, result.size(), "result")?;
    let writers = index.filter(|_| !result.functions.is_empty())
        .map(|idx| writer_sites(idx, &result.functions, &mut remaining, &mut work)).transpose()?.unwrap_or_default();
    // Avoid partial CLI responses and MCP prefix truncation on large joins.
    let mut buffer = Output { bytes: Vec::new(), cap };
    let render = || -> io::Result<()> {
        let out = &mut buffer;
        if json { write!(out, "{{\"trace\":{header}")?; } else { writeln!(out, "Trace difference: {header}")?; }
        section(out, json, "functions", result.functions, |entry| {
            let pc = entry.exact()?;
            Some(static_facts(&index?.header, catalog.entries.get(&pc)?, writers.get(&pc).map_or(&[], Vec::as_slice)))
        })?;
        section(out, json, "block_pcs", result.blocks, |_| None)?;
        section(out, json, "indirect_edges", result.edges, |_| None)?;
        section(out, json, "call_samples", result.samples, |_| None)?;
        section(out, json, "vptr_samples", result.receivers, |_| None)?;
        section(out, json, "mem_ranges", result.ranges, |_| None)?;
        if json { writeln!(out, "}}")?; }
        Ok(())
    };
    render().and_then(|()| out.write_all(&buffer.bytes)).map_err(|e| e.to_string())
}

struct Output { bytes: Vec<u8>, cap: usize }

impl Write for Output {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() > self.cap - self.bytes.len() { return Err(io::Error::other("trace-diff aggregate output budget exceeded")); }
        self.bytes.extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> { Ok(()) }
}

fn parse(text: &str, index: Option<&Index>) -> Result<Trace, String> {
    let trace = if let Some(index) = index {
        let c = &index.header.semantic_contract;
        let base = crate::trace_audit::index_base(&index.header).ok_or("index image base unavailable; omit the index to compare image-relative offsets")?;
        Trace::parse(text, &c.sha1, base)?.bind_isa(&c.isa)?
    } else { Trace::parse_rvas(text)? };
    if trace.trace_version != ir_index::trace::VERSION { return Err("trace-diff requires ir-trace v2".into()); }
    Ok(trace)
}

fn section<K: Serialize>(out: &mut impl Write, json: bool, name: &str, counts: Counts<K>,
    join: impl Fn(&K) -> Option<Value>) -> io::Result<()> {
    if json { write!(out, ",\"{name}\":[")?; } else { writeln!(out, "{name}:")?; }
    for (i, (key, hits)) in counts.into_iter().enumerate() {
        let mut row = serde_json::to_value(&key)?;
        row["hits"] = hits.into();
        if let Some(facts) = join(&key) { row["static"] = facts; }
        if json {
            if i != 0 { write!(out, ",")?; }
            ir_index::display::write_address_json(out, &row)?;
        } else { writeln!(out, "  {row}")?; }
    }
    if json { write!(out, "]")?; }
    Ok(())
}

#[test]
fn merged_captures_reject_an_oversized_result_before_output() {
    use std::fmt::Write as _;
    let captures = (0..2).map(|n| {
        let mut text = format!("{}\n", json!({"trace_version":2,"image_sha1":"1".repeat(40),"arch":"x86","module_base":0}));
        for pc in (n..MAX_RESULT+1).step_by(2) {
            writeln!(text, r#"{{"kind":"hit","rva":{pc},"count":1}}"#).expect("string");
        }
        Ok(text)
    });
    let mut bytes = vec![];
    let error = diff(captures,std::iter::empty(),None,1,TextFormat::Json,MAX_OUTPUT,&mut bytes).expect_err("oversize");
    assert!(error.contains("aggregate result budget") && bytes.is_empty(),"{error}");
}

#[test]
fn unplaced_mips_module_offsets_are_not_signed_addresses() -> Result<(),String> {
    let high = 0x8000_1000u64;
    let sha = "1".repeat(40);
    let doc = json!({"trace_version":2,"image_sha1":sha,"arch":"mips","module_base":0,"records":[
        {"kind":"hit","rva":high,"count":3},
        {"kind":"vptr_sample","site_rva":high,"receiver_addr":10,"vptr_rva":high,"vptr_offset":0}
    ]}).to_string();
    let mut out = Vec::new();
    diff(std::iter::once(Ok(doc.clone())),std::iter::empty(),None,1,TextFormat::Json,MAX_OUTPUT,&mut out)?;
    let result:Value = serde_json::from_slice(&out).map_err(|e| e.to_string())?;
    assert_eq!(result["trace"]["coordinates"],"rva");
    assert_eq!(result["block_pcs"][0]["pc"],high);
    assert_eq!(result["vptr_samples"][0]["site"]["pc"],high);
    assert_eq!(Trace::parse_rvas(&doc)?.vptr_samples[&high][0].vptr,Vptr::Module(high));
    let placed = Trace::parse(&doc,&sha,0)?.bind_isa("mips")?;
    assert_eq!(placed.code(high,None).0,0xffff_ffff_8000_1000);
    assert_eq!(placed.vptr_samples[&high][0].vptr,Vptr::Module(0xffff_ffff_8000_1000));
    let rva = 0xffff_ffff_7fff_f000u64;
    let capture = |base:u64| json!({"trace_version":2,"image_sha1":sha,"arch":"mips","module_base":base,
        "records":[{"kind":"hit","rva":rva,"count":3}]}).to_string();
    let trace = Trace::parse_rvas(&capture(0x1000))?;
    assert_eq!(trace.hits[&rva],3);
    assert_eq!(trace.code(rva,None).0,rva);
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
    let first = Inventory::observe(&direct, &catalog, &mut keys).expect("two distinct direct calls");
    assert!(first.edges.is_empty());
    assert_eq!(first.functions.values().copied().collect::<Vec<_>>(), [2]);
    assert!(Inventory::observe(&samples, &catalog, &mut keys).is_err_and(|e| e.contains("aggregate key budget")));
}

#[test]
fn static_fields_keep_pointee_geometry_and_parameter_word_arithmetic() {
    use ir_analysis::stride::AddressArithmetic;
    use ir_index::{Access, FieldDep, FieldRef, Mutation, ParamField};
    let header = ir_index::Header { semantic_contract:ir_index::SemanticContract::new(&"a".repeat(40),"mips",
        arch_common::abi::O32.name,Default::default()), ..Default::default() };
    let f = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_local().accesses = vec![Access { cell:true,cell_width:Some(32),address_bits:64,width:32,base:0x2000,stride:8,
            bounds:Some((1,3)),site:Some((0,0)),..Default::default() }];
        fixture.edit_local().param_fields = vec![ParamField { site:(0,1),register:4,offset:0,width:32,write:true,source:None,
            guarded:false,guards:vec![],type_hint:None,arithmetic:AddressArithmetic::SignExtended {
                word:ir_core::ast::Width::B32,outer_offset:0 } }];
        fixture.edit_local().field_deps = vec![FieldDep { read:Some(FieldRef::Global(0)),write:FieldRef::Parameter(0),effect:Mutation::Computed,amount:0 }];
        fixture
    };
    let d = &static_facts(&header,&f,&[])["field_deps"][0];
    assert_eq!(d["read"]["stride"],8);
    assert_eq!(d["read"]["bounds"],json!([1,3]));
    assert_eq!(d["write"]["arithmetic"],json!(f.local().param_fields[0].arithmetic));
    assert_ne!(d["write"]["arithmetic"], d["read"]["arithmetic"]);
}

#[test]
fn writer_fanout_is_charged_before_rendering() {
    let target = Pc(0, 0x100);
    let writer = ir_index::FieldWriter { function:target, source:None, block:0, instruction:0, target, base:0,
        stride:0, count:Some(1), parameter:None, conditions:Default::default() };
    let accounting = ir_index::WriterAccounting {
        field:ir_index::FieldKey { base:ir_index::FieldBase::GlobalBase(8),byte_offset:0 },
        coverage:ir_index::WriterCoverage::OpaqueOrExternal, installation:None };
    let site = ir_index::IndirectRecord { block:Some(0),source:None,kind:ir_index::SiteKind::ComputedCall,
        origin:ir_index::SiteOrigin::Field, completeness:ir_index::Completeness::Corroborated, location:None,
        targets:vec![target],reason:None,evidence:ir_index::IndirectEvidence {
            writers:vec![writer;3],writer_accounting:Some(accounting),..Default::default() } };
    let index = Index { functions:vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = Pc(0,1);
        fixture.edit_joined().indirect_sites = Some(vec![site]);
        fixture
    }],
        ..Default::default() };
    let functions = BTreeMap::from([(Address { pc:target.1,context:Some(0) },1)]);
    for (mut result, mut work, cause) in [(2,5,"result"),(3,4,"join")] {
        let failure = writer_sites(&index,&functions,&mut result,&mut work).err().expect("budget refusal");
        assert!(failure.contains(cause), "{failure}");
    }
}
