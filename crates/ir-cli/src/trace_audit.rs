//! Runtime intersections with static indirect-site inventories. No index mutation.
use std::{collections::BTreeMap, io::Write, path::Path};

use ir_analysis::Pc;
use ir_index::{Completeness, Header, Index, IndirectRecord, WorkspaceSession, trace::{Edge, EdgeKind, PROVENANCE, Trace}};
use serde::Serialize;

use crate::{image_bytes::Image, overlay::argument};

pub(super) const USAGE: &str = "Usage: custom-ir trace-audit INDEX TRACE [--base HEX] [--format text|json]\n\
Compare runtime indirect edges with the static inventory; discrepancies exit nonzero.";

pub(crate) fn report_base(isa: &str, origin: &str) -> Option<u64> {
    match isa {
        "gba" => Some(gba_image::ROM),
        "x86" => crate::overlay::placement(origin),
        _ => Some(0),
    }
}

pub(crate) fn index_base(header: &Header) -> Option<u64> {
    report_base(&header.isa, header.contracts.first().map_or("", String::as_str))
}

pub(crate) fn load_indexed(path: &str, header: &Header) -> Result<Trace, String> {
    Trace::load(Path::new(path), &header.sha1, index_base(header).ok_or("cannot determine index image base for --trace")?)
}

pub(crate) fn image_base(image: &Image) -> u64 {
    if matches!(image, Image::Real { .. }) { gba_image::ROM } else { image.load_base() }
}

pub(crate) fn load_bound(path: &str, image: Option<&Image>, header: Option<&Header>) -> Result<Trace, String> {
    let image = image.ok_or("--trace requires a bound guest image")?;
    let trace = Trace::load(Path::new(path), image.digest(), image_base(image))?;
    if let Some(header) = header {
        trace.check_image(&header.sha1)?;
        image.check_index(header)?;
    }
    Ok(trace)
}

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
enum Status { MatchedClosed, MatchedCorroborated, NewlyWitnessedOpen, UnmatchedSite, Discrepancy }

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

#[derive(Serialize)]
struct Row {
    source: u64,
    target: u64,
    edge_kind: EdgeKind,
    count: u64,
    vptr: Option<u64>,
    status: Status,
    owner: Option<Pc>,
    reason: Option<&'static str>,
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

fn classify<'a>(edge: Edge, sites: impl Iterator<Item = (Pc, &'a IndirectRecord)>)
    -> (Status, Option<Pc>, Option<&'static str>)
{
    let mut matched = None;
    let mut matched_closed = None;
    let mut exclusion = None;
    let mut open = None;
    for (owner, site) in sites.filter(|(_, site)| edge.kind.matches(site.kind)) {
        let closed = site.completeness == Completeness::Exhaustive;
        if site.targets.iter().any(|target| target.1 == edge.dst) {
            if closed { matched_closed.get_or_insert(owner); }
            else { matched.get_or_insert(owner); }
        } else if excludes_unlisted(site) {
            let reason = if closed { "target excluded by Closed (Exhaustive) site" }
                else { "target excluded by static RTTI/receiver-scoped narrowing" };
            exclusion.get_or_insert((owner, reason));
        } else {
            open.get_or_insert(owner);
        }
    }
    if let Some(owner) = matched_closed { (Status::MatchedClosed, Some(owner), None) }
    else if let Some(owner) = matched { (Status::MatchedCorroborated, Some(owner), None) }
    else if let Some(owner) = open { (Status::NewlyWitnessedOpen, Some(owner), None) }
    else if let Some((owner, why)) = exclusion { (Status::Discrepancy, Some(owner), Some(why)) }
    else { (Status::UnmatchedSite, None, None) }
}

fn compare(index: &Index, trace: &Trace) -> (Counts, Vec<Row>) {
    let mut sites = BTreeMap::<_, Vec<_>>::new();
    for f in &index.functions {
        for site in f.indirect_sites.iter().flatten() {
            if let Some(src) = site.source.filter(|src| trace.edges.contains_key(&src.1)) {
                sites.entry(src.1).or_default().push((f.entry, site));
            }
        }
    }
    let mut counts = Counts::default();
    let mut rows = Vec::new();
    for (&source, edges) in &trace.edges {
        for (&edge, &count) in edges.iter().filter(|(edge, _)| edge.kind != EdgeKind::DirectCall) {
            let (status, owner, reason) = classify(edge, sites.get(&source).into_iter().flatten().copied());
            counts.add(status);
            rows.push(Row { source, target: edge.dst, edge_kind: edge.kind, count, vptr: edge.vptr, status, owner, reason });
        }
    }
    (counts, rows)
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
    let trace = Trace::load(Path::new(&path), &index.header.sha1, base)?;
    let (counts, rows) = compare(index, &trace);
    if json == Some(true) {
        serde_json::to_writer(&mut *out, &serde_json::json!({"image_sha1":trace.image_sha1, "provenance":PROVENANCE, "truncated":trace.truncated,
            "counts":counts, "edges":rows, "status":if counts.discrepancies == 0 { "ok" } else { "DISCREPANCY" }})).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())?;
    } else {
        if trace.truncated {
            writeln!(out, "Trace truncated: capture stopped at its stop budget.").map_err(|e| e.to_string())?;
        }
        for row in rows {
            write!(out, "{} ({PROVENANCE}): {:#x} -> {:#x} {:?}, hit {}×", row.status.label(), row.source, row.target, row.edge_kind, row.count).map_err(|e| e.to_string())?;
            if let Some(vptr) = row.vptr { write!(out, " vptr={vptr:#x}").map_err(|e| e.to_string())?; }
            if let Some(owner) = row.owner { write!(out, " in {owner}").map_err(|e| e.to_string())?; }
            if let Some(reason) = row.reason { write!(out, ": {reason}").map_err(|e| e.to_string())?; }
            writeln!(out).map_err(|e| e.to_string())?;
        }
        writeln!(out, "matched_closed={} matched_corroborated={} newly_witnessed_open={} unmatched_site={} discrepancies={}",
            counts.matched_closed, counts.matched_corroborated, counts.newly_witnessed_open, counts.unmatched_site, counts.discrepancies).map_err(|e| e.to_string())?;
    }
    Ok(counts.discrepancies == 0)
}
