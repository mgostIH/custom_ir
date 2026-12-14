//! Set algebra on observations. A static join is presentation, never a new edge.
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}, path::Path};

use ir_analysis::Pc;
use ir_index::{FunctionSummary, Index, WorkspaceSession, trace::{EdgeKind, Trace, Vptr}};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::{format::TextFormat, overlay::argument};

pub(super) const USAGE: &str = "Usage: custom-ir trace-diff --include TRACE... [--exclude TRACE...] [--index INDEX] [--min-hits N] [--format text|json]\n\
Sum per-capture hits across includes, then remove any key observed in any exclude. N defaults to 1.\n\
Code and module vptrs use static coordinates with an index, RVAs otherwise. Raw addresses never move.\n\
Only witnessed entries (calls, owners, snapshots or observed indexed entry PCs) count as functions; hit records identify block PCs.";

const MAX_TRACES: usize = 64;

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

    pub(super) fn write(self, session: Option<&mut WorkspaceSession>, out: &mut impl Write) -> Result<(), String> {
        let payload = |v| Ok(if let Value::String(text) = v { text } else { v.to_string() });
        diff(self.include.into_iter().map(payload), self.exclude.into_iter().map(payload),
            session, self.min_hits, self.format, out)
    }
}

fn validate(include: usize, exclude: usize, min_hits: u64) -> Result<(), String> {
    if include == 0 { return Err("trace-diff requires at least one --include".into()); }
    if include + exclude > MAX_TRACES { return Err(format!("expected at most {MAX_TRACES} traces")); }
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
            "--min-hits" if min.is_none() => min = Some(argument(&flag, &mut args)?.parse().map_err(|_| "invalid --min-hits")?),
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
    diff(include.into_iter().map(load), exclude.into_iter().map(load), session.as_mut(), min, format.unwrap_or_default(), out)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Address { pc: u64, context: Option<u32> }

impl Address {
    fn exact(self) -> Option<Pc> { Some(Pc(self.context?, self.pc)) }
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Edge { site: Address, target: Address, kind: EdgeKind }

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Receiver {
    site: Address, receiver_addr: u64, vptr: Vptr, vptr_offset: Option<i64>, vptr_at_load: bool,
    owner: Option<Address>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Range { site: Address, min_addr: u64, max_addr: u64, stride: Option<u64>, write: bool }

type Counts<K> = BTreeMap<K, u64>;

fn add<K: Ord>(counts: &mut Counts<K>, key: K, n: u64) -> Result<(), String> {
    let total = counts.entry(key).or_default();
    *total = total.checked_add(n).ok_or("trace-diff count overflow")?;
    Ok(())
}

fn merge<K: Ord>(dst: &mut Counts<K>, src: Counts<K>, exclude: bool) -> Result<(), String> {
    for (key, n) in src {
        if exclude { dst.remove(&key); } else { add(dst, key, n)?; }
    }
    Ok(())
}

#[derive(Default)]
struct Inventory {
    functions: Counts<Address>, blocks: Counts<Address>, edges: Counts<Edge>,
    receivers: Counts<Receiver>, ranges: Counts<Range>,
}

#[derive(Default)]
struct Catalog<'a> {
    entries: BTreeMap<Pc, &'a FunctionSummary>,
    direct: BTreeSet<Pc>,
}

impl Catalog<'_> {
    fn record_entry(&self, functions: &mut Counts<Address>, p: Address) {
        if p.exact().is_some_and(|p| self.entries.contains_key(&p)) {
            functions.entry(p).or_insert(1);
        }
    }
}

impl Inventory {
    fn observe(t: &Trace, catalog: &Catalog<'_>) -> Result<Self, String> {
        let mut result = Self::default();
        let at = |pc, context| {
            let code = t.code(pc, context);
            let context = if t.architecture().is_some() { t.exact(code).map(|p| p.0) } else { code.1 };
            Address { pc: code.0, context }
        };
        for (&pc, &n) in &t.hits { add(&mut result.blocks, at(pc, None), n)?; }
        for (&Pc(c, pc), &n) in &t.contextual_hits { add(&mut result.blocks, at(pc, Some(c)), n)?; }
        // Landing at an indexed entry is observable even on an indirect
        // jump. Do not assign arbitrary interior PCs to nearby functions.
        for observation in t.observations.values() {
            catalog.record_entry(&mut result.functions, at(observation.site.unwrap_or(observation.entry), None));
        }
        let mut direct = BTreeSet::new();
        for (&pc, edges) in &t.edges {
            for (e, &n) in edges {
                let site = at(pc, e.src_context);
                catalog.record_entry(&mut result.functions, site);
                let target = at(e.dst, e.dst_context);
                if let Some(owner) = e.owner { result.functions.entry(at(owner, e.owner_context)).or_insert(1); }
                if e.kind == EdgeKind::DirectCall { direct.insert(site); }
                add(&mut result.edges, Edge { site, target, kind: e.kind }, n)?;
            }
        }
        let mut samples = BTreeMap::new();
        for (&pc, calls) in &t.call_samples {
            for c in calls {
                let site = at(pc, c.site_context);
                catalog.record_entry(&mut result.functions, site);
                let target = at(c.callee, c.callee_context);
                let kind = if direct.contains(&site) || site.exact().is_some_and(|s| catalog.direct.contains(&s)) {
                    EdgeKind::DirectCall
                } else { EdgeKind::IndirectCall };
                if let Some(owner) = c.owner { result.functions.entry(at(owner, c.owner_context)).or_insert(1); }
                add(&mut samples, Edge { site, target, kind }, 1)?;
            }
        }
        // Adapters may emit both an aggregated edge and individual samples
        // for the same transfers. Never count them twice.
        for (edge, n) in samples {
            let count = result.edges.entry(edge).or_default();
            *count = (*count).max(n);
        }
        let mut entries = BTreeMap::new();
        for (edge, &n) in &result.edges {
            if edge.kind != EdgeKind::IndirectJump || edge.target.exact().is_some_and(|pc| catalog.entries.contains_key(&pc)) {
                add(&mut entries, edge.target, n)?;
            }
        }
        result.edges.retain(|e, _| e.kind != EdgeKind::DirectCall);
        result.functions.extend(entries);
        for (&entry, &n) in &result.blocks {
            if entry.exact().is_some_and(|pc| catalog.entries.contains_key(&pc)) {
                let hits = result.functions.entry(entry).or_default();
                *hits = (*hits).max(n);
            }
        }
        for s in t.snapshots.values() {
            let code = t.snapshot_pc(s);
            result.functions.entry(at(code.0, code.1)).or_insert(1);
        }
        for (&pc, samples) in &t.vptr_samples {
            for v in samples {
                let owner = v.owner.map(|o| at(o, v.owner_context));
                if let Some(entry) = owner { result.functions.entry(entry).or_insert(1); }
                let site = at(pc, v.site_context);
                catalog.record_entry(&mut result.functions, site);
                add(&mut result.receivers, Receiver { site, receiver_addr: v.receiver_addr,
                    vptr: v.vptr, vptr_offset: v.vptr_offset, vptr_at_load: v.vptr_at_load, owner }, 1)?;
            }
        }
        for (&pc, ranges) in &t.mem_ranges {
            for m in ranges {
                let site = at(pc, m.context);
                catalog.record_entry(&mut result.functions, site);
                add(&mut result.ranges, Range { site, min_addr: m.min_addr, max_addr: m.max_addr,
                    stride: m.stride, write: m.write }, 1)?;
            }
        }
        Ok(result)
    }

    fn combine(&mut self, other: Self, exclude: bool) -> Result<(), String> {
        merge(&mut self.functions, other.functions, exclude)?;
        merge(&mut self.blocks, other.blocks, exclude)?;
        merge(&mut self.edges, other.edges, exclude)?;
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

fn writer_sites<'a>(index: &'a Index, functions: &Counts<Address>, min: u64) -> BTreeMap<Pc, Vec<WriterSite<'a>>> {
    let mut writers = BTreeMap::new();
    for reader in &index.functions {
        for s in reader.indirect_sites.iter().flatten() {
            let Some(accounting) = s.evidence.writer_accounting else { continue };
            for store in &s.evidence.writers {
                let key = Address { pc: store.function.1, context: Some(store.function.0) };
                if functions.get(&key).is_some_and(|&n| n >= min) {
                    writers.entry(store.function).or_insert_with(Vec::new).push(WriterSite {
                        reader: reader.entry, site: s.source, accounting, store,
                    });
                }
            }
        }
    }
    writers
}

fn static_facts(f: &FunctionSummary, sites: &[WriterSite<'_>]) -> Value {
    let mut calls: BTreeSet<_> = f.calls.iter().filter(|e| direct(e.kind)).map(|e| e.source).collect();
    let mut accounting = Vec::new();
    for s in f.indirect_sites.iter().flatten() {
        if s.kind != ir_index::SiteKind::IndirectJump { calls.extend(s.source); }
        if let Some(a) = s.evidence.writer_accounting {
            accounting.push(json!({"site":s.source,"accounting":a,"writers":s.evidence.writers,"truncated":s.evidence.writers_truncated}));
        }
    }
    json!({"name":f.name,"writer_accounting":accounting,"callback_stores":f.callback_stores,"field_writers":sites,
        "direct_globals":f.direct_globals,"transitive_globals":f.transitive_globals,
        "call_sites":calls.len(),"indirect_sites":f.indirect_sites.as_ref().map(Vec::len)})
}

fn diff(include: impl Iterator<Item=Result<String, String>>, exclude: impl Iterator<Item=Result<String, String>>,
    session: Option<&mut WorkspaceSession>, min_hits: u64, format: TextFormat, out: &mut impl Write) -> Result<(), String> {
    let index = session.map(|s| s.report_snapshot()).transpose()?;
    let mut catalog = Catalog::default();
    if let Some(index) = index {
        for f in &index.functions {
            catalog.entries.insert(f.entry, f);
            catalog.direct.extend(f.calls.iter().filter(|e| direct(e.kind)).map(|e| e.source));
        }
    }
    let mut identity: Option<(String, Option<&str>)> = None;
    let mut truncated = false;
    let mut result = Inventory::default();
    for (exclude, text) in include.map(|t| (false,t)).chain(exclude.map(|t| (true,t))) {
        let trace = parse(&text?, index)?;
        if let Some((sha, arch)) = &identity {
            trace.check_image(sha)?;
            if trace.architecture() != *arch { return Err("trace architecture mismatch".into()); }
        } else { identity = Some((trace.image_sha1.clone(), trace.architecture())); }
        truncated |= trace.truncated;
        result.combine(Inventory::observe(&trace, &catalog)?, exclude)?;
    }
    let (sha, arch) = identity.expect("nonempty include");
    let header = json!({"provenance":"observed-runtime","image_sha1":sha,"architecture":arch,"min_hits":min_hits,
        "truncated":truncated,"coordinates":if index.is_some() { "static" } else { "rva" }});
    let json = format == TextFormat::Json;
    let writers = index.filter(|_| !result.functions.is_empty())
        .map(|idx| writer_sites(idx, &result.functions, min_hits)).unwrap_or_default();
    let render = || -> io::Result<()> {
        if json { write!(out, "{{\"trace\":{header}")?; } else { writeln!(out, "Trace difference: {header}")?; }
        section(out, json, "functions", result.functions, min_hits, |entry| {
            let pc = entry.exact()?;
            Some(static_facts(catalog.entries.get(&pc)?, writers.get(&pc).map_or(&[], Vec::as_slice)))
        })?;
        section(out, json, "block_pcs", result.blocks, min_hits, |_| None)?;
        section(out, json, "indirect_edges", result.edges, min_hits, |_| None)?;
        section(out, json, "vptr_samples", result.receivers, min_hits, |_| None)?;
        section(out, json, "mem_ranges", result.ranges, min_hits, |_| None)?;
        if json { writeln!(out, "}}")?; }
        Ok(())
    };
    render().map_err(|e| e.to_string())
}

fn parse(text: &str, index: Option<&Index>) -> Result<Trace, String> {
    let trace = if let Some(index) = index {
        let c = &index.header.semantic_contract;
        let base = crate::trace_audit::index_base(&index.header).ok_or("index image base unavailable")?;
        Trace::parse(text, &c.sha1, base)?.bind_isa(&c.isa)?
    } else { Trace::parse_rvas(text)? };
    if trace.trace_version != ir_index::trace::VERSION { return Err("trace-diff requires ir-trace v2".into()); }
    Ok(trace)
}

fn section<K: Serialize>(out: &mut impl Write, json: bool, name: &str, counts: Counts<K>, min: u64,
    join: impl Fn(&K) -> Option<Value>) -> io::Result<()> {
    if json { write!(out, ",\"{name}\":[")?; } else { writeln!(out, "{name}:")?; }
    for (i, (key, hits)) in counts.into_iter().filter(|(_, hits)| *hits >= min).enumerate() {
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
