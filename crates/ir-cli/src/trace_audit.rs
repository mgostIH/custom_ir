//! Runtime intersections with static indirect-site inventories. No index mutation.
use std::{collections::{BTreeMap, BTreeSet}, io::Write, path::Path};

use ir_analysis::Pc;
use ir_index::{Completeness, FlowLoss, FunctionSummary, Header, Index, IndirectRecord, WorkspaceSession,
    trace::{CallSample, EdgeKind, PROVENANCE, Trace, Vptr, VptrSample}};
use serde_json::{Value, json};
use serde::Serialize;

use crate::{image_bytes::Image, overlay::argument};

pub(super) const USAGE: &str = "Usage: custom-ir trace-audit INDEX TRACE [--base HEX] [--format text|json]\n\
Compare runtime edges, calls and receiver samples with the static inventory; discrepancies exit nonzero.";

pub(crate) fn index_base(header: &Header) -> Option<u64> {
    let contract = &header.semantic_contract;
    (contract.placement != ir_index::ImagePlacement::Unmapped || contract.isa != "x86").then(|| contract.placement.load_base())
}

pub(crate) fn load_indexed(path: &str, header: &Header) -> Result<Trace, String> {
    Trace::load(Path::new(path), &header.semantic_contract.sha1, index_base(header).ok_or("cannot determine index image base for --trace")?)
}

pub(crate) fn image_base(image: &Image) -> u64 {
    if matches!(image, Image::Real { .. }) { gba_image::ROM } else { image.load_base() }
}

pub(crate) fn load_bound(path: &str, image: Option<&Image>, header: Option<&Header>) -> Result<Trace, String> {
    let image = image.ok_or("--trace requires a bound guest image")?;
    let trace = Trace::load(Path::new(path), image.digest(), image_base(image))?;
    if let Some(header) = header {
        trace.check_image(&header.semantic_contract.sha1)?;
        image.check_index(header)?;
    }
    Ok(trace)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
enum Status { MatchedClosed, MatchedCorroborated, NewlyWitnessedOpen, Discrepancy, UnmatchedSite }

impl Status {
    fn label(self) -> &'static str {
        match self {
            Self::MatchedClosed => "matched_closed",
            Self::MatchedCorroborated => "matched_corroborated",
            Self::NewlyWitnessedOpen => "newly_witnessed_open",
            Self::UnmatchedSite => "unmatched_site",
            Self::Discrepancy => "DISCREPANCY",
        }
    }
}

#[derive(Clone, Copy, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Witness<'a> {
    Edge { target: u64, edge_kind: EdgeKind, count: u64, vptr: Option<u64> },
    CallSample { sample: &'a CallSample },
    VptrSample { sample: &'a VptrSample },
}

impl Witness<'_> {
    fn target(self) -> Option<u64> {
        match self {
            Self::Edge { target, .. } => Some(target),
            Self::CallSample { sample } => Some(sample.callee),
            Self::VptrSample { .. } => None,
        }
    }

    fn matches(self, site: &IndirectRecord) -> bool {
        match self {
            Self::Edge { edge_kind, .. } => edge_kind.matches(site.kind),
            Self::CallSample { .. } => EdgeKind::IndirectCall.matches(site.kind),
            Self::VptrSample { .. } => true,
        }
    }
}

fn witnesses(trace: &Trace, pc: u64) -> impl Iterator<Item = Witness<'_>> {
    let edges = trace.edges.get(&pc).into_iter().flatten().filter(|(e, _)| e.kind != EdgeKind::DirectCall)
        .map(|(e, &count)| Witness::Edge { target: e.dst, edge_kind: e.kind, count, vptr: e.vptr });
    let calls = trace.call_samples.get(&pc).into_iter().flatten().map(|sample| Witness::CallSample { sample });
    let receivers = trace.vptr_samples.get(&pc).into_iter().flatten().map(|sample| Witness::VptrSample { sample });
    edges.chain(calls).chain(receivers)
}

#[derive(Serialize)]
struct Row<'a> {
    source: u64,
    #[serde(flatten)]
    witness: Witness<'a>,
    status: Status,
    owner: Option<Pc>,
    reasons: Vec<String>,
}

#[derive(Default, Serialize)]
struct Counts {
    matched_closed: usize,
    matched_corroborated: usize,
    newly_witnessed_open: usize,
    unmatched_site: usize,
    discrepancies: usize,
}

impl Counts {
    fn add(&mut self, status: Status) {
        *match status {
            Status::MatchedClosed => &mut self.matched_closed,
            Status::MatchedCorroborated => &mut self.matched_corroborated,
            Status::NewlyWitnessedOpen => &mut self.newly_witnessed_open,
            Status::UnmatchedSite => &mut self.unmatched_site,
            Status::Discrepancy => &mut self.discrepancies,
        } += 1;
    }
}

fn excludes_unlisted(site: &IndirectRecord) -> bool {
    if site.completeness == Completeness::Exhaustive { return true; }
    if site.completeness != Completeness::Corroborated || site.evidence.conditions.open_call_preservation { return false; }
    match site.reason.as_deref() {
        Some("receiver_scoped_readonly_dispatch_slot_complete_scan" | "receiver_corroborated_leaf_vtable") => true,
        // Older indexes did not distinguish writer display caps from scan budgets.
        Some("receiver_scoped_readonly_dispatch_slot") => !site.evidence.writers_truncated,
        _ => false,
    }
}

/// Limit the extra directory to callees with observed normal return values.
struct Premises<'a> {
    index: &'a Index,
    callees: BTreeMap<Pc, &'a FunctionSummary>,
}

impl<'a> Premises<'a> {
    fn new(index: &'a Index, trace: &'a Trace) -> Self {
        let returned: BTreeSet<_> = trace.call_samples.values().flatten().filter(|s| s.return_reg.is_some()).map(|s| s.callee).collect();
        let mut callees = BTreeMap::new();
        if !returned.is_empty() {
            callees.extend(index.functions.iter().filter(|f| returned.contains(&f.entry.1)).map(|f| (f.entry, f)));
        }
        Self { index, callees }
    }

    fn check(&self, owner: &FunctionSummary, site: &IndirectRecord, witness: Witness<'_>) -> (Status, Vec<String>) {
        let mut reasons = Vec::new();
        if site.completeness == Completeness::Open { return (Status::NewlyWitnessedOpen, reasons); }
        let target = witness.target();
        if let Some(dst) = target {
            let mut matching = site.targets.iter().filter(|t| t.1 == dst);
            if let Some(&callee) = matching.next() {
                if let Witness::CallSample { sample } = witness && let Some(pc) = site.source && matching.next().is_none() {
                    sample.check(&self.index.header, owner, pc, callee, self.callees.get(&callee).copied(), &mut reasons);
                }
            } else {
                reasons.push(if site.completeness == Completeness::Exhaustive { "target excluded by Closed (Exhaustive) site" }
                    else if excludes_unlisted(site) { "target excluded by static RTTI/receiver-scoped narrowing" }
                    else { "target absent from corroborated inventory (not an exclusion proof)" }.into());
            }
        }
        let pointer = match witness {
            Witness::Edge { vptr, .. } => vptr.map(Vptr::Module),
            Witness::VptrSample { sample } => Some(sample.vptr),
            Witness::CallSample { .. } => None,
        };
        let evidence = &site.evidence;
        if let (Some(ptr), Some(slot)) = (pointer, evidence.slot) {
            // Writer bases are slot addresses, not table starts. Never join
            // independent sample rows as if they were the same invocation.
            let mut tables = evidence.writers.iter()
                .filter(|w| target.is_none_or(|t| w.target.1 == t))
                .filter_map(|w| w.base.checked_add_signed(slot.offset.checked_neg()?)).peekable();
            if evidence.linked_table.is_none() && tables.peek().is_some() && !tables.any(|t| ptr == Vptr::Module(t)) {
                reasons.push("vptr disagrees with recorded dispatch table installation".into());
            } else if evidence.linked_table.is_some() && matches!(ptr, Vptr::Module(_)) {
                reasons.push("in-module vptr disagrees with linked-image dispatch table".into());
            }
            if let Some(word) = ptr.recorded_target(self.index, slot)
                && (target.is_some_and(|t| word.1 != t) || !site.targets.contains(&word)) {
                reasons.push(format!("vptr dispatch slot selects a different target: {word}"));
            }
        }
        let status = if !reasons.is_empty() { Status::Discrepancy }
            else if site.completeness == Completeness::Exhaustive { Status::MatchedClosed }
            else { Status::MatchedCorroborated };
        (status, reasons)
    }
}

pub(super) fn explain(index: &Index, trace: &Trace, owner: &FunctionSummary, site: &IndirectRecord, row: &mut Value) {
    let premises = Premises::new(index, trace);
    let mut targets = BTreeSet::new();
    let mut calls = Vec::new();
    let mut receivers = Vec::new();
    let mut discrepancies = Vec::new();
    let mut edges = Vec::new();
    if let Some(pc) = site.source {
        for witness in witnesses(trace, pc.1).filter(|w| w.matches(site)) {
            targets.extend(witness.target());
            match witness {
                Witness::CallSample { sample } => calls.push(sample),
                Witness::VptrSample { sample } => receivers.push(sample),
                Witness::Edge { .. } => edges.push(witness),
            }
            let (status, reasons) = premises.check(owner, site, witness);
            if status == Status::Discrepancy { discrepancies.push(json!({"witness":witness,"reasons":reasons})); }
        }
    }
    row["provenance"] = PROVENANCE.into();
    row["trace_truncated"] = trace.truncated.into();
    row["trace_consistency"] = if !discrepancies.is_empty() { "discrepancy" } else if targets.is_empty() && receivers.is_empty() {
        "unobserved"
    } else if site.completeness == Completeness::Open { "open" } else { "consistent" }.into();
    row["observed_targets"] = json!(targets);
    row["observed_edges"] = json!(edges);
    row["call_samples"] = json!(calls);
    row["vptr_samples"] = json!(receivers);
    row["discrepancies"] = Value::Array(discrepancies);
}

fn compare<'a>(index: &Index, trace: &'a Trace) -> (Counts, Vec<Row<'a>>, Vec<Value>) {
    let premises = Premises::new(index, trace);
    let mut sites: BTreeMap<_, Vec<_>> = trace.edges.keys().chain(trace.call_samples.keys()).chain(trace.vptr_samples.keys())
        .map(|&pc| (pc, Vec::new())).collect();
    for f in &index.functions {
        for site in f.indirect_sites.iter().flatten() {
            if let Some(src) = site.source && let Some(rows) = sites.get_mut(&src.1) { rows.push((f, site)); }
        }
    }
    let mut open_sites = Vec::new();
    let mut direct = BTreeMap::<_, Vec<_>>::new();
    if !trace.call_samples.is_empty() {
        for f in &index.functions {
            for edge in &f.calls {
                if matches!(edge.kind, ir_index::EdgeKind::Direct | ir_index::EdgeKind::DirectExternal)
                    && trace.call_samples.contains_key(&edge.source.1) {
                    direct.entry(edge.source.1).or_default().push((f, edge));
                }
            }
        }
    }
    let mut counts = Counts::default();
    let mut rows = Vec::new();
    for (source, candidates) in sites {
        let mut explained = BTreeSet::new();
        for witness in witnesses(trace, source) {
            // A PC can belong to several roots. A witness of one is not a
            // counterexample to every other root's conditional derivation.
            let mut row = Row { source, witness, status: Status::UnmatchedSite, owner: None, reasons: Vec::new() };
            for &(owner, site) in candidates.iter().filter(|(_, s)| witness.matches(s)) {
                let (status, reasons) = premises.check(owner, site, witness);
                if status < row.status { row = Row { source, witness, status, owner: Some(owner.entry), reasons }; }
            }
            if row.status == Status::NewlyWitnessedOpen && let Some(owner) = row.owner
                && let Some(&(f, site)) = candidates.iter().find(|(f, site)| f.entry == owner && witness.matches(site)
                    && site.completeness == Completeness::Open)
                && explained.insert((owner, site.block)) {
                let loss = FlowLoss::for_site(site, &f.diagnostics);
                let missing = loss.as_ref().map(|l| crate::why::indirect::premise(l.blocker))
                    .unwrap_or("Establish a static reaching definition for the observed transfer; no narrower derivation was recorded.");
                open_sites.push(json!({"source":source,"owner":owner,"block":site.block,"frontier":loss,
                    "blocker":loss.as_ref().map(|l| l.blocker),"missing_premise":missing}));
            }
            if row.status == Status::UnmatchedSite && let Witness::CallSample { sample } = witness {
                for &(owner, edge) in direct.get(&source).into_iter().flatten() {
                    let mut reasons = Vec::new();
                    if edge.target.1 == sample.callee {
                        sample.check(&index.header, owner, edge.source, edge.target,
                            premises.callees.get(&edge.target).copied(), &mut reasons);
                    } else { reasons.push("callee disagrees with direct call target".into()); }
                    let status = if reasons.is_empty() { Status::MatchedClosed } else { Status::Discrepancy };
                    if status < row.status { row = Row { source, witness, status, owner: Some(owner.entry), reasons }; }
                }
            }
            counts.add(row.status);
            rows.push(row);
        }
    }
    (counts, rows, open_sites)
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<bool, String> {
    let mut args = args.into_iter();
    let index = argument("INDEX", &mut args)?;
    let path = argument("TRACE", &mut args)?;
    let (mut base, mut json) = (None, None);
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--base" if base.is_none() => base = Some(ir_index::overlay::parse_address(&argument(&flag, &mut args)?).ok_or("--base expects hex")?),
            "--format" if json.is_none() => json = Some(match argument(&flag, &mut args)?.as_str() {
                "text" => false, "json" => true, _ => return Err("--format expects text or json".into()),
            }),
            _ => return Err(format!("unknown or repeated trace-audit option {flag}")),
        }
    }
    let mut session = WorkspaceSession::open(index)?;
    let index = session.report_snapshot()?;
    let base = match (index_base(&index.header), base) {
        (Some(expected), Some(base)) if base != expected => return Err(format!("--base {base:#x} disagrees with index image base {expected:#x}")),
        (inferred, supplied) => supplied.or(inferred).ok_or("index image base unavailable; supply --base")?,
    };
    let trace = Trace::load(Path::new(&path), &index.header.semantic_contract.sha1, base)?;
    write(index, &trace, json == Some(true), out)
}

pub(super) fn write(index: &Index, trace: &Trace, json: bool, out: &mut impl Write) -> Result<bool, String> {
    let (counts, rows, open_sites) = compare(index, trace);
    if json {
        serde_json::to_writer(&mut *out, &json!({"image_sha1":trace.image_sha1, "provenance":PROVENANCE, "truncated":trace.truncated,
            "counts":counts, "edges":rows, "open_sites":open_sites,
            "status":if counts.discrepancies == 0 { "ok" } else { "discrepancy" }})).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())?;
    } else {
        if trace.truncated {
            writeln!(out, "Trace truncated: capture stopped at its stop budget.").map_err(|e| e.to_string())?;
        }
        for row in rows {
            write!(out, "{} ({PROVENANCE}): {:#x} ", row.status.label(), row.source).map_err(|e| e.to_string())?;
            match row.witness {
                Witness::Edge { target, edge_kind, count, vptr } => {
                    write!(out, "-> {target:#x} {edge_kind:?}, hit {count}×").map_err(|e| e.to_string())?;
                    if let Some(vptr) = vptr { write!(out, " vptr={vptr:#x}").map_err(|e| e.to_string())?; }
                }
                Witness::CallSample { .. } | Witness::VptrSample { .. } => serde_json::to_writer(&mut *out, &row.witness).map_err(|e| e.to_string())?,
            }
            if let Some(owner) = row.owner { write!(out, " in {owner}").map_err(|e| e.to_string())?; }
            for reason in row.reasons { write!(out, ": {reason}").map_err(|e| e.to_string())?; }
            writeln!(out).map_err(|e| e.to_string())?;
        }
        for site in open_sites { writeln!(out, "Open frontier: {site}").map_err(|e| e.to_string())?; }
        writeln!(out, "matched_closed={} matched_corroborated={} newly_witnessed_open={} unmatched_site={} discrepancies={}",
            counts.matched_closed, counts.matched_corroborated, counts.newly_witnessed_open, counts.unmatched_site, counts.discrepancies).map_err(|e| e.to_string())?;
    }
    Ok(counts.discrepancies == 0)
}
