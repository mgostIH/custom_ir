//! Compare observed-runtime witnesses against the validated static index.
//! Observations never change static closure, registration or writer authority.
use crate::{
    Completeness, FlowLoss, Index, IndirectRecord, PublishedSummary,
    trace::{CallSample, Code, EdgeKind, PROVENANCE, Trace, Vptr, VptrSample},
};
use ir_analysis::Pc;
use ir_analysis::codeptr::flow::Blocker;
use serde::Serialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
};

mod verify;
pub use verify::{Block, Verdict};

pub fn premise(reason: Blocker) -> &'static str {
    match reason {
        Blocker::StackEscapeVeto => "Prove the stack bytes disjoint from the exposed call area.",
        Blocker::UnknownStackExtent => {
            "Bound the accessible stack interval and prove it private at this point."
        }
        Blocker::UnknownAddressStore => {
            "Establish the store address, width and non-overlap with the demanded bytes."
        }
        Blocker::PartialStackOverwrite => {
            "Establish an intact pointer-width definition after the overlapping stack store."
        }
        Blocker::UnresolvedReceiver => "Establish the receiver or loaded pointer at the transfer.",
        Blocker::MissingCallerBinding => {
            "Bind this entry register to an actual at a compatible call."
        }
        Blocker::IncompatibleBranchAlternatives => {
            "Keep the receiver and its definition on one compatible branch."
        }
        Blocker::LoopCarriedSummary => {
            "Relate the carried value to a witnessed iteration without assuming a unique instance."
        }
        Blocker::InterveningCallClobber => {
            "Establish preservation or one exact replacement across the call."
        }
        Blocker::UnresolvedParentIdentity => {
            "Identify the parent and a publication to this exact field."
        }
        Blocker::UnmatchedContainerPublication => {
            "Match an insertion to this owner, field and element layout."
        }
        Blocker::MutableRegistrationLookup => {
            "Link this lookup to a publication through the same registration cell."
        }
        Blocker::CallbackSlotOverwrite => {
            "Establish the callback word after the overlapping store to the registered descriptor."
        }
        Blocker::UnvalidatedTablePrefix => "Validate every table word through the requested slot.",
        Blocker::ExternalBoundary => {
            "Supply an admitted in-image definition or target at the boundary."
        }
        Blocker::BudgetExhausted => {
            "Complete the bounded derivation without dropping alternatives."
        }
        Blocker::Reentered => {
            "The entry block has incoming control flow; entry values are not single definitions."
        }
        Blocker::UnsupportedWidth => {
            "The value-flow analysis requires a 32-bit or 64-bit pointer width."
        }
        Blocker::NoBody => "No function body was available for value-flow analysis.",
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    MatchedClosed,
    MatchedCorroborated,
    NewlyWitnessedOpen,
    Ambiguous,
    Discrepancy,
    UnmatchedSite,
}

impl Status {
    pub fn label(self) -> &'static str {
        match self {
            Self::MatchedClosed => "matched_closed",
            Self::MatchedCorroborated => "matched_corroborated",
            Self::NewlyWitnessedOpen => "newly_witnessed_open",
            Self::Ambiguous => "ambiguous",
            Self::UnmatchedSite => "unmatched_site",
            Self::Discrepancy => "DISCREPANCY",
        }
    }
}

#[derive(Clone, Copy, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Witness<'a> {
    Edge {
        target: u64,
        edge_kind: EdgeKind,
        count: u64,
        vptr: Option<u64>,
        src_context: Option<u32>,
        dst_context: Option<u32>,
        vptr_offset: Option<i64>,
        vptr_at_load: bool,
        witnessed_owner: Option<u64>,
        owner_context: Option<u32>,
    },
    CallSample {
        sample: &'a CallSample,
    },
    VptrSample {
        sample: &'a VptrSample,
    },
}

impl Witness<'_> {
    pub fn target(self) -> Option<u64> {
        match self {
            Self::Edge { target, .. } => Some(target),
            Self::CallSample { sample } => Some(sample.callee),
            Self::VptrSample { .. } => None,
        }
    }

    fn pointer(self) -> Option<(Vptr, Option<i64>, bool)> {
        match self {
            Self::Edge {
                vptr: Some(p),
                vptr_offset,
                vptr_at_load,
                ..
            } => Some((Vptr::Module(p), vptr_offset, vptr_at_load)),
            Self::VptrSample { sample } => {
                Some((sample.vptr, sample.vptr_offset, sample.vptr_at_load))
            }
            Self::CallSample { .. } | Self::Edge { .. } => None,
        }
    }

    fn contexts(self) -> (Option<u32>, Option<u32>) {
        match self {
            Self::Edge {
                src_context,
                dst_context,
                ..
            } => (src_context, dst_context),
            Self::CallSample { sample } => (sample.site_context, sample.callee_context),
            Self::VptrSample { sample } => (sample.site_context, None),
        }
    }

    fn owner(self, trace: &Trace) -> Option<Code> {
        match self {
            Self::Edge {
                witnessed_owner,
                owner_context,
                ..
            } => Some(trace.code(witnessed_owner?, owner_context)),
            Self::CallSample { sample } => Some(trace.code(sample.owner?, sample.owner_context)),
            Self::VptrSample { sample } => Some(trace.code(sample.owner?, sample.owner_context)),
        }
    }

    fn matches(self, site: &IndirectRecord) -> bool {
        match self {
            Self::Edge { edge_kind, .. } => edge_kind.matches(site.kind),
            // A sample reports the machine destination, not the logical
            // transfer performed later by a register trampoline.
            Self::CallSample { .. } => site.kind == crate::SiteKind::ComputedCall,
            Self::VptrSample { .. } => true,
        }
    }
}

fn witnesses(trace: &Trace, pc: u64) -> impl Iterator<Item = Witness<'_>> {
    let edges = trace
        .edges
        .get(&pc)
        .into_iter()
        .flatten()
        .filter(|(e, _)| e.kind != EdgeKind::DirectCall)
        .map(|(e, &count)| Witness::Edge {
            target: e.dst,
            edge_kind: e.kind,
            count,
            vptr: e.vptr,
            src_context: e.src_context,
            dst_context: e.dst_context,
            vptr_offset: e.vptr_offset,
            vptr_at_load: e.vptr_at_load,
            witnessed_owner: e.owner,
            owner_context: e.owner_context,
        });
    let calls = trace
        .call_samples
        .get(&pc)
        .into_iter()
        .flatten()
        .map(|sample| Witness::CallSample { sample });
    let receivers = trace
        .vptr_samples
        .get(&pc)
        .into_iter()
        .flatten()
        .map(|sample| Witness::VptrSample { sample });
    edges.chain(calls).chain(receivers)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Nomination {
    Unknown,
    LinkedWindow,
    Disjoint,
    Unsupported,
    Supported,
}

#[derive(Serialize)]
pub struct Row<'a> {
    pub source: u64,
    #[serde(flatten)]
    pub witness: Witness<'a>,
    pub status: Status,
    pub owner: Option<Pc>,
    pub root_witnessed: bool,
    #[serde(skip)]
    slot_target: Option<Pc>,
    #[serde(skip)]
    nomination: Nomination,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub assumed_live_vptr: Option<&'static str>,
    pub reasons: Vec<String>,
}

#[derive(Default, Debug, Serialize)]
pub struct Counts {
    pub matched_closed: usize,
    pub matched_corroborated: usize,
    pub newly_witnessed_open: usize,
    pub ambiguous: usize,
    pub unmatched_site: usize,
    pub discrepancies: usize,
}

impl Counts {
    fn add(&mut self, status: Status) {
        *match status {
            Status::MatchedClosed => &mut self.matched_closed,
            Status::MatchedCorroborated => &mut self.matched_corroborated,
            Status::NewlyWitnessedOpen => &mut self.newly_witnessed_open,
            Status::Ambiguous => &mut self.ambiguous,
            Status::UnmatchedSite => &mut self.unmatched_site,
            Status::Discrepancy => &mut self.discrepancies,
        } += 1;
    }
}

fn excludes_unlisted(site: &IndirectRecord) -> bool {
    if site.evidence.boot_memory.is_some() {
        return false;
    }
    if site.completeness == Completeness::Exhaustive {
        return true;
    }
    site.completeness == Completeness::Corroborated
        && site.evidence.receiver_scan.is_some()
        && !site.evidence.conditions.open_call_preservation
}

/// No runtime evidence is attributed by "best match". Only an unambiguous
/// machine instruction and root can contradict a root-specific premise.
#[derive(Default)]
struct Sites<'a> {
    indirect: Vec<(&'a PublishedSummary, &'a IndirectRecord)>,
    direct: Vec<(&'a PublishedSummary, &'a crate::CallEdge)>,
    evidence: Vec<(Pc, &'a crate::CallEdge)>,
}

struct Audit<'a> {
    index: &'a Index,
    trace: &'a Trace,
    callees: BTreeMap<Pc, &'a PublishedSummary>,
    unique: BTreeMap<u64, Option<Pc>>,
    methods: BTreeMap<(u64, i64), Pc>,
    remaining: usize,
}

impl<'index> Audit<'index> {
    fn charge(&mut self, n: usize) -> Result<(), String> {
        self.remaining = self.remaining.checked_sub(n).ok_or("trace audit comparison budget exhausted; use a smaller capture with fewer sites or samples")?;
        Ok(())
    }

    fn observed_callee(&self, dst: Option<Code>) -> Option<&'index PublishedSummary> {
        let dst = dst?;
        let pc = self.trace.exact(dst)?;
        if dst.1.is_none() && self.unique.get(&dst.0) != Some(&Some(pc)) {
            return None;
        }
        self.callees.get(&pc).copied()
    }

    fn classify<'a>(
        &mut self,
        raw: u64,
        witness: Witness<'a>,
        sites: &Sites<'_>,
    ) -> Result<Row<'a>, String> {
        self.charge(1 + sites.indirect.len() + sites.direct.len())?;
        let (src_ctx, dst_ctx) = witness.contexts();
        let at = self.trace.code(raw, src_ctx);
        let source = at.0;
        let dst = witness.target().map(|n| self.trace.code(n, dst_ctx));
        let contract = &self.index.header.semantic_contract;
        let linked = dst.is_some_and(|d| contract.library_for(d.0).is_some());
        let matches = |p: Pc| !linked && dst.is_some_and(|d| d.matches(p));
        let root = witness.owner(self.trace);
        let candidate = |f: &PublishedSummary| root.is_none_or(|r| r.matches(f.entry));
        let mut row = Row {
            source,
            witness,
            status: Status::UnmatchedSite,
            owner: None,
            root_witnessed: false,
            slot_target: None,
            nomination: Nomination::Unknown,
            assumed_live_vptr: None,
            reasons: Vec::new(),
        };
        let mut indirect = sites.indirect.iter().copied().filter(|(f, s)| {
            candidate(f) && witness.matches(s) && s.source.is_some_and(|p| at.matches(p))
        });
        let mut direct = sites.direct.iter().copied().filter(|(f, e)| {
            candidate(f) && matches!(witness, Witness::CallSample { .. }) && at.matches(e.source)
        });
        let site = indirect.next();
        let edge = direct.next();
        if indirect.next().is_some()
            || direct.next().is_some()
            || matches!((site, edge), (Some((a,_)), Some((b,_))) if a.entry != b.entry)
        {
            row.status = Status::Ambiguous;
            row.reasons
                .push("multiple indexed owners or contexts; no root-specific contradiction".into());
            return Ok(row);
        }
        if (site.is_some() || edge.is_some()) && self.trace.exact(at).is_none() {
            row.status = Status::Ambiguous;
            row.reasons
                .push("unwitnessed execution context; observational candidate only".into());
            return Ok(row);
        }
        let root_pc = root.and_then(|r| self.trace.exact(r));
        // A missing destination mode withholds target and return conclusions,
        // not argument facts witnessed independently at the caller.
        let unknown_mode = dst.is_some_and(|d| self.trace.exact(d).is_none());
        let callee = self.observed_callee(dst.filter(|_| !linked));
        if let Some((owner, site)) = site {
            row.owner = Some(owner.entry);
            // A single *indexed* owner does not exclude entering a shared
            // tail via an unindexed root. Never borrow that owner's bounds.
            row.root_witnessed = root_pc == Some(owner.entry) || at.matches(owner.entry);
            let evidence = &site.evidence;
            self.charge(site.targets.len() * 3 + sites.evidence.len() + evidence.writers.len())?;
            row.assumed_live_vptr = evidence
                .conditions
                .observed_vptr_stability
                .then_some(crate::InstalledLoad::PREMISE);
            let target = site.targets.iter().copied().find(|&p| matches(p));
            let mut gap = site.completeness == Completeness::Open;
            let excludes = row.root_witnessed && excludes_unlisted(site);
            if !linked && dst.is_some() && target.is_none() {
                if excludes {
                    row.reasons.push(
                        if site.completeness == Completeness::Exhaustive {
                            "target excluded by Closed (Exhaustive) site"
                        } else {
                            "target excluded by static RTTI/receiver-scoped narrowing"
                        }
                        .into(),
                    );
                } else {
                    gap = true;
                }
            }
            if let Witness::CallSample { sample } = witness {
                let facts = &owner.call_facts().computed;
                let args = site
                    .block
                    .filter(|_| row.root_witnessed)
                    .and_then(|b| facts.binary_search_by_key(&b, |f| f.0).ok())
                    .map_or(&[][..], |i| facts[i].1.as_slice());
                self.charge(args.len() + callee.map_or(0, |f| f.transfers().returns.len()))?;
                sample.check(
                    &self.index.header,
                    self.trace,
                    args.iter().copied(),
                    callee,
                    &mut row.reasons,
                );
            }
            let ptr = witness.pointer();
            // A writer proves an installation, not that the slot remains
            // immutable. Only validated layouts can contradict the transfer.
            if let (Some((ptr, Some(offset), at_load)), Some(slot)) = (ptr, evidence.slot)
                && slot.vptr == Some(offset)
            {
                let word = match ptr {
                    Vptr::Module(base) => self
                        .methods
                        .get(&(base, slot.offset))
                        .copied()
                        .or_else(|| ptr.recorded_target(self.index, slot)),
                    Vptr::External(_) => None,
                };
                // A later probe can observe a replacement table. Only the
                // load actually feeding this transfer is refuting evidence.
                let decisive = at_load && row.root_witnessed;
                if decisive {
                    row.slot_target = word;
                }
                if decisive
                    && matches!(ptr, Vptr::Module(base) if contract.library_for(base).is_none())
                    && evidence.linked_table.is_some()
                {
                    row.reasons
                        .push("in-module vptr disagrees with linked-image dispatch table".into());
                }
                if let Some(word) = word {
                    if !linked && !unknown_mode && dst.is_some() && !matches(word)
                        || excludes && !site.targets.contains(&word)
                    {
                        if decisive {
                            row.reasons.push(format!(
                                "vptr disagrees with recorded dispatch slot target {word}"
                            ));
                        } else {
                            gap = true;
                        }
                    }
                } else if dst.is_none() {
                    // Retain a writer as inventory only. Its displayed target
                    // is not a bound on a possibly writable word.
                    self.charge(evidence.writers.len())?;
                    gap |= !evidence
                        .writers
                        .iter()
                        .any(|w| slot.table(w.base).map(Vptr::Module) == Some(ptr));
                }
            } else if dst.is_none() {
                gap = true;
            }
            // Missing mode is a wildcard for exclusion, never for membership.
            // V2 RVAs attest only to the main image, not a synthetic window.
            let nominated = dst
                .and_then(|d| self.trace.exact(d))
                .or(row.slot_target.filter(|_| dst.is_none()));
            row.nomination =
                if linked || nominated.is_some_and(|p| contract.library_for(p.1).is_some()) {
                    Nomination::LinkedWindow
                } else if dst.is_some() && target.is_none()
                    || dst.is_none() && row.slot_target.is_some_and(|p| !site.targets.contains(&p))
                {
                    Nomination::Disjoint
                } else if let Some(p) = nominated {
                    let edges = sites
                        .evidence
                        .iter()
                        .filter_map(|&(entry, edge)| (entry == owner.entry).then_some(edge));
                    let siblings = sites
                        .indirect
                        .iter()
                        .filter_map(|&(f, s)| (f.entry == owner.entry).then_some(s));
                    if site.statically_supports(p, edges, siblings) {
                        Nomination::Supported
                    } else {
                        Nomination::Unsupported
                    }
                } else {
                    Nomination::Unknown
                };
            gap |= row.nomination != Nomination::Supported;
            row.status = if gap {
                Status::NewlyWitnessedOpen
            } else if site.completeness == Completeness::Exhaustive {
                Status::MatchedClosed
            } else {
                Status::MatchedCorroborated
            };
        } else if let (Some((owner, edge)), Witness::CallSample { sample }) = (edge, witness) {
            // A failed caller may retain a folded computed call only as a
            // static candidate. Its source can coincide with a real direct
            // call; neither the observed target nor the direct edge breaks
            // that tie. A candidate alone is never a machine-call proof.
            self.charge(sites.evidence.len())?;
            if sites.evidence.iter().any(|&(entry, e)| {
                e.kind == crate::EdgeKind::StaticCall
                    && at.matches(e.source)
                    && root.is_none_or(|r| r.matches(entry))
            }) {
                row.status = Status::Ambiguous;
                row.reasons
                    .push("direct and computed calls share the source PC".into());
                return Ok(row);
            }
            row.owner = Some(owner.entry);
            row.root_witnessed = root_pc == Some(owner.entry) || at.matches(owner.entry);
            let redirects = &owner.call_facts().redirects;
            let original = redirects
                .binary_search_by_key(&edge.source, |r| r.0)
                .ok()
                .map(|i| redirects[i].2);
            let machine = original.unwrap_or(edge.target);
            let legacy_external = original.is_none()
                && edge.kind == crate::EdgeKind::DirectExternal
                && matches!(
                    self.index.header.semantic_contract.placement,
                    crate::ImagePlacement::Pe32Plus { .. }
                );
            if !linked && !unknown_mode && !matches(machine) && !legacy_external {
                row.reasons
                    .push("callee disagrees with machine call target".into());
            }
            self.charge(edge.args.len() + callee.map_or(0, |f| f.transfers().returns.len()))?;
            let args = edge
                .args
                .iter()
                .filter(|_| row.root_witnessed)
                .filter_map(|a| {
                    if let crate::CallArgValue::Const { v } = a.value {
                        Some((a.register, v))
                    } else {
                        None
                    }
                });
            sample.check(
                &self.index.header,
                self.trace,
                args,
                callee,
                &mut row.reasons,
            );
            row.status = if matches(machine) {
                Status::MatchedClosed
            } else {
                Status::NewlyWitnessedOpen
            };
        }
        if !row.reasons.is_empty() {
            row.status = Status::Discrepancy;
        } else if unknown_mode && row.owner.is_some() {
            row.status = Status::Ambiguous;
            row.reasons
                .push("unwitnessed destination context; observational target only".into());
        }
        Ok(row)
    }
}

#[derive(Serialize)]
pub struct OpenSite<'a> {
    pub source: u64,
    pub owner: Pc,
    pub block: Option<u32>,
    pub frontier: Option<&'a FlowLoss>,
    pub blocker: Option<Blocker>,
    pub missing_premise: &'static str,
}

#[derive(Default)]
struct Comparison<'a> {
    counts: Counts,
    rows: Vec<Row<'a>>,
    open_sites: Vec<OpenSite<'a>>,
}

fn compare<'a>(
    index: &'a Index,
    trace: &'a Trace,
    selected: Option<(Pc, &IndirectRecord)>,
) -> Result<Comparison<'a>, String> {
    let mut audit = Audit {
        index,
        trace,
        callees: BTreeMap::new(),
        unique: BTreeMap::new(),
        methods: BTreeMap::new(),
        remaining: 4_000_000,
    };
    let mut sites = BTreeMap::new();
    let sources: BTreeSet<_> = trace
        .edges
        .keys()
        .chain(trace.call_samples.keys())
        .chain(trace.vptr_samples.keys())
        .copied()
        .filter(|&pc| {
            selected.is_none_or(|(_, s)| s.source.is_some_and(|p| p.1 == trace.code(pc, None).0))
        })
        .collect();
    for &pc in &sources {
        sites
            .entry(trace.code(pc, None).0)
            .or_insert_with(Sites::default);
    }
    let returns = trace
        .call_samples
        .values()
        .flatten()
        .any(|s| s.return_reg.is_some());
    let word = match index.header.semantic_contract.isa.as_str() {
        "x86" => 8,
        _ => 4,
    };
    for f in &index.functions {
        if returns {
            audit.callees.insert(f.entry, f);
            audit
                .unique
                .entry(f.entry.1)
                .and_modify(|pc| *pc = None)
                .or_insert(Some(f.entry));
        }
        for &(table, slot) in &f.joined().method_slots {
            audit
                .methods
                .insert((table, i64::from(slot) * word), f.entry);
        }
        for table in &f.joined().installed_tables {
            for (slot, &target) in table.targets.iter().enumerate() {
                audit
                    .methods
                    .insert((table.base, slot as i64 * word), target);
            }
        }
        for site in f.joined().indirect_sites.iter().flatten() {
            if let Some(src) = site.source
                && let Some(s) = sites.get_mut(&src.1)
            {
                s.indirect.push((f, site));
            }
        }
        for edge in &f.joined().calls {
            let Some(s) = sites.get_mut(&edge.source.1) else {
                continue;
            };
            if matches!(
                edge.kind,
                crate::EdgeKind::Direct | crate::EdgeKind::DirectExternal
            ) {
                if !trace.call_samples.is_empty() {
                    s.direct.push((f, edge));
                }
            } else {
                s.evidence.push((f.entry, edge));
            }
        }
    }
    let mut result = Comparison::default();
    let mut explained = BTreeSet::new();
    for raw in sources {
        let source = trace.code(raw, None).0;
        let candidates = &sites[&source];
        for witness in witnesses(trace, raw) {
            let context = trace.code(raw, witness.contexts().0).1;
            if let Some((owner, site)) = selected
                && (!witness.matches(site)
                    || context.is_some_and(|c| site.source.is_none_or(|p| p.0 != c))
                    || witness.owner(trace).is_some_and(|r| !r.matches(owner)))
            {
                continue;
            }
            let row = audit.classify(raw, witness, candidates)?;
            if selected.is_none()
                && row.status == Status::NewlyWitnessedOpen
                && let Some(owner) = row.owner
                && let Some(&(f, site)) = candidates.indirect.iter().find(|(f, site)| {
                    f.entry == owner
                        && witness.matches(site)
                        && site.completeness == Completeness::Open
                        && context.is_none_or(|c| site.source.is_some_and(|p| p.0 == c))
                })
                && explained.insert((owner, source, site.block))
            {
                audit.charge(f.joined().flow_losses.len())?;
                let loss = FlowLoss::for_site(site, &f.joined().flow_losses);
                let missing = loss.as_ref().map(|l| premise(l.blocker))
                    .unwrap_or("Establish a static reaching definition for the observed transfer; no narrower derivation was recorded.");

                result.open_sites.push(OpenSite {
                    source,
                    owner,
                    block: site.block,
                    frontier: loss,
                    blocker: loss.map(|l| l.blocker),
                    missing_premise: missing,
                });
            }
            result.counts.add(row.status);
            result.rows.push(row);
        }
    }
    Ok(result)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AuditStatus {
    Ok,
    Discrepancy,
}

#[derive(Serialize)]
pub struct TraceAudit<'a> {
    pub image_sha1: &'a str,
    pub provenance: &'static str,
    pub truncated: bool,
    pub counts: Counts,
    pub edges: Vec<Row<'a>>,
    pub open_sites: Vec<OpenSite<'a>>,
    pub status: AuditStatus,
}

/// The observation-only binding also permits an explicit static base for
/// an unplaced x86 module. It cannot confer any static evidence authority.
pub fn audit<'a>(index: &'a Index, trace: &'a Trace) -> Result<TraceAudit<'a>, String> {
    trace
        .check_query_header(&index.header)
        .map_err(|e| e.to_string())?;
    let Comparison {
        counts,
        rows,
        open_sites,
    } = compare(index, trace, None)?;
    let status = if counts.discrepancies == 0 {
        AuditStatus::Ok
    } else {
        AuditStatus::Discrepancy
    };
    Ok(TraceAudit {
        image_sha1: &trace.image_sha1,
        provenance: PROVENANCE,
        truncated: trace.truncated,
        counts,
        edges: rows,
        open_sites,
        status,
    })
}

impl TraceAudit<'_> {
    pub fn write_text(&self, out: &mut impl Write) -> Result<(), String> {
        let Self {
            counts,
            edges: rows,
            open_sites,
            ..
        } = self;
        if self.truncated {
            writeln!(out, "Trace truncated: capture stopped at its stop budget.")
                .map_err(|e| e.to_string())?;
        }
        for row in rows {
            write!(
                out,
                "{} ({PROVENANCE}): {:#x} ",
                row.status.label(),
                row.source
            )
            .map_err(|e| e.to_string())?;
            match row.witness {
                Witness::Edge {
                    target,
                    edge_kind,
                    count,
                    vptr,
                    ..
                } => {
                    write!(out, "-> {target:#x} {edge_kind:?}, hit {count}×")
                        .map_err(|e| e.to_string())?;
                    if let Some(vptr) = vptr {
                        write!(out, " vptr={vptr:#x}").map_err(|e| e.to_string())?;
                    }
                }
                Witness::CallSample { .. } | Witness::VptrSample { .. } => {
                    serde_json::to_writer(&mut *out, &row.witness).map_err(|e| e.to_string())?
                }
            }
            if let Some(owner) = row.owner {
                write!(out, " in {owner}").map_err(|e| e.to_string())?;
            }
            if let Some(premise) = row.assumed_live_vptr {
                write!(out, " [{premise}]").map_err(|e| e.to_string())?;
            }
            for reason in &row.reasons {
                write!(out, ": {reason}").map_err(|e| e.to_string())?;
            }
            writeln!(out).map_err(|e| e.to_string())?;
        }
        for site in open_sites {
            let site = serde_json::to_value(site).map_err(|e| e.to_string())?;
            write!(out, "Open frontier:").map_err(|e| e.to_string())?;
            if let Some(source) = site.get("source").and_then(Value::as_u64) {
                write!(out, " {source:#x}").map_err(|e| e.to_string())?;
            }
            if let Some(owner) = site.get("owner").and_then(Value::as_array)
                && let (Some(ctx), Some(pc)) = (
                    owner.first().and_then(Value::as_u64),
                    owner.get(1).and_then(Value::as_u64),
                )
            {
                write!(out, " in ctx{ctx}:{pc:#x}").map_err(|e| e.to_string())?;
            }
            if let Some(block) = site.get("block").and_then(Value::as_u64) {
                write!(out, " bb{block}").map_err(|e| e.to_string())?;
            }
            if let Some(blocker) = site.get("blocker").and_then(Value::as_str) {
                write!(out, " [{blocker}]").map_err(|e| e.to_string())?;
            }
            if let Some(frontier) = site.get("frontier").and_then(Value::as_object) {
                if let Some(at_block) = frontier.get("at_block").and_then(Value::as_u64) {
                    write!(out, " at bb{at_block}").map_err(|e| e.to_string())?;
                    if let Some(inst) = frontier.get("instruction").and_then(Value::as_u64) {
                        write!(out, ".i{inst}").map_err(|e| e.to_string())?;
                    }
                }
                if let Some(receiver) = frontier.get("receiver").and_then(Value::as_str) {
                    write!(out, " recv={receiver}").map_err(|e| e.to_string())?;
                }
                if let Some(field) = frontier.get("field").and_then(Value::as_i64) {
                    write!(out, " field={field:+}").map_err(|e| e.to_string())?;
                }
                if let Some(callee) = frontier.get("callee").and_then(Value::as_array)
                    && let (Some(ctx), Some(pc)) = (
                        callee.first().and_then(Value::as_u64),
                        callee.get(1).and_then(Value::as_u64),
                    )
                {
                    write!(out, " callee=ctx{ctx}:{pc:#x}").map_err(|e| e.to_string())?;
                }
                if let Some(store) = frontier.get("store").and_then(Value::as_array)
                    && let (Some(ctx), Some(pc)) = (
                        store.first().and_then(Value::as_u64),
                        store.get(1).and_then(Value::as_u64),
                    )
                {
                    write!(out, " store=ctx{ctx}:{pc:#x}").map_err(|e| e.to_string())?;
                }
                if let Some(budget) = frontier.get("budget").and_then(Value::as_str) {
                    write!(out, " budget={budget}").map_err(|e| e.to_string())?;
                }
            }
            if let Some(premise) = site.get("missing_premise").and_then(Value::as_str) {
                write!(out, ": {premise}").map_err(|e| e.to_string())?;
            }
            writeln!(out).map_err(|e| e.to_string())?;
        }
        writeln!(out, "matched_closed={} matched_corroborated={} newly_witnessed_open={} ambiguous={} unmatched_site={} discrepancies={}",
            counts.matched_closed, counts.matched_corroborated, counts.newly_witnessed_open, counts.ambiguous, counts.unmatched_site, counts.discrepancies).map_err(|e| e.to_string())?;

        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Consistency {
    Discrepancy,
    Ambiguous,
    Unobserved,
    Open,
    NewlyWitnessed,
    Consistent,
}

/// Static chain and independent per-observation diagnoses at one indexed site.
pub struct SiteAudit<'a> {
    pub owner: Pc,
    pub site: &'a IndirectRecord,
    pub loss: Option<&'a FlowLoss>,
    pub witnesses: Vec<Row<'a>>,
    pub verdicts: Vec<Verdict<'a>>,
    pub consistency: Consistency,
    pub truncated: bool,
    index: &'a Index,
}

pub fn explain<'a>(
    index: &'a Index,
    trace: &'a Trace,
    owner: Pc,
    site: &'a IndirectRecord,
) -> Result<SiteAudit<'a>, String> {
    trace
        .check_query_header(&index.header)
        .map_err(|e| e.to_string())?;
    let f = index
        .functions
        .iter()
        .find(|f| f.entry == owner)
        .ok_or("unknown indirect-site owner")?;
    let site = f
        .joined()
        .indirect_sites
        .iter()
        .flatten()
        .find(|&s| s == site)
        .ok_or("indirect site does not belong to owner")?;
    let loss = FlowLoss::for_site(site, &f.joined().flow_losses);
    let Comparison { counts, rows, .. } = compare(index, trace, Some((owner, site)))?;
    let verdicts = verify::diagnose(index, trace, owner, site, loss, &rows);
    let consistency = if counts.discrepancies != 0 {
        Consistency::Discrepancy
    } else if counts.ambiguous != 0 {
        Consistency::Ambiguous
    } else if rows.is_empty() {
        Consistency::Unobserved
    } else if site.completeness == Completeness::Open {
        Consistency::Open
    } else if counts.newly_witnessed_open != 0 {
        Consistency::NewlyWitnessed
    } else {
        Consistency::Consistent
    };
    Ok(SiteAudit {
        owner,
        site,
        loss,
        witnesses: rows,
        verdicts,
        consistency,
        truncated: trace.truncated,
        index,
    })
}

impl SiteAudit<'_> {
    /// Legacy why-indirect projection. Diagnostic facts are computed above,
    /// not reconstructed from this presentation value.
    pub fn projection(&self) -> Value {
        let mut targets = BTreeSet::new();
        let (mut calls, mut receivers, mut discrepancies, mut edges) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());

        for r in &self.witnesses {
            targets.extend(r.witness.target());
            match r.witness {
                Witness::CallSample { sample } => calls.push(sample),
                Witness::VptrSample { sample } => receivers.push(sample),
                Witness::Edge { .. } => edges.push(r.witness),
            }

            if r.status == Status::Discrepancy {
                discrepancies.push(json!({"witness":r.witness,"reasons":r.reasons}));
            }
        }
        json!({"provenance":PROVENANCE,"trace_truncated":self.truncated,"trace_consistency":self.consistency,
            "observed_targets":targets,"observed_edges":edges,"call_samples":calls,"vptr_samples":receivers,
            "discrepancies":discrepancies,"verification":verify::projection(self)})
    }
}
