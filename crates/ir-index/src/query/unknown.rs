use super::{FnName, Names};
use crate::{CallEdge, CauseSite, Completeness, EdgeKind, FunctionSummary, Index, MAX_CAUSE_SITES, UnknownCause};
use ir_analysis::effects::CauseSet;
use ir_analysis::Pc;
use serde::Serialize;
use std::{cmp::Reverse, collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque, btree_map::Entry}, fmt, io::{self, Write}};

const TOP: usize = 8;
const CALLEES: usize = 12;
const ROOTS: usize = 12;
const CALL_SITES: usize = 4;
const PATH_HOPS: usize = 16;
const REACH_SCOPE: &str = "Memory cause reachability follows recorded direct calls through unknown rows (not a per-call proof).";

fn direct_edges(row: &FunctionSummary) -> impl Iterator<Item = &CallEdge> {
    // Candidate targets and local transfers do not import effects.
    row.calls.iter().filter(|call| matches!(call.kind, EdgeKind::Direct | EdgeKind::DirectExternal))
}

#[derive(Clone, Copy)]
enum Memory {
    Read,
    Write,
}

impl Memory {
    fn flag(self, row: &FunctionSummary) -> bool {
        match self { Self::Read => row.effects.unknown_read, Self::Write => row.effects.unknown_write }
    }

    fn at_mode(self, row: &FunctionSummary) -> Option<bool> {
        row.effects_mode.map(|mode| match self { Self::Read => mode.unknown_read, Self::Write => mode.unknown_write })
    }

    fn imported(self, row: &FunctionSummary) -> bool {
        // A call that establishes a row's fixed mode imports that mode's coverage.
        // A call that does not establish it records `link_mode` itself.
        self.at_mode(row).unwrap_or_else(|| self.flag(row))
    }

    fn causes(self, row: &FunctionSummary) -> CauseSet {
        match self { Self::Read => row.unknown_causes.read, Self::Write => row.unknown_causes.write }
    }

    fn inherited(self, row: &FunctionSummary) -> CauseSet {
        let mut causes = self.causes(row);
        causes.remove(UnknownCause::ModeFixedReturn);
        causes
    }

    /// Where the row's own causes arose, and whether more did than it keeps.
    fn sites(self, row: &FunctionSummary) -> (&[CauseSite], bool) {
        match self {
            Self::Read => (&row.unknown_sites.read, row.unknown_sites.read_truncated),
            Self::Write => (&row.unknown_sites.write, row.unknown_sites.write_truncated),
        }
    }
}

pub(super) fn render(index: &Index, names: &Names<'_>, out: &mut impl Write) -> io::Result<()> {
    if index.carries_unknown_causes() {
        let entries: BTreeMap<_, _> = index.functions.iter().enumerate().map(|(i, f)| (f.entry, i)).collect();
        let mut callers = vec![Vec::new(); entries.len()];
        for (i, row) in index.functions.iter().enumerate() {
            for call in direct_edges(row) {
                if let Some(&target) = entries.get(&call.target)
                    && callers[target].last() != Some(&i)
                {
                    callers[target].push(i);
                }
            }
        }
        writeln!(out, "{REACH_SCOPE}")?;
        memory(index, names, &callers, Memory::Read, out)?;
        memory(index, names, &callers, Memory::Write, out)?;
    } else {
        writeln!(out, "This snapshot cannot attribute unknown memory causes (requires index version 9).")?;
    }

    let mut reasons = BTreeMap::<_, usize>::new();
    let mut inventoried = 0;
    for row in &index.functions {
        if let Some(sites) = &row.indirect_sites {
            inventoried += 1;
            for site in sites.iter().filter(|site| site.completeness != Completeness::Exhaustive) {
                *reasons.entry(site.reason.as_deref().unwrap_or("unspecified")).or_default() += 1;
            }
        }
    }
    writeln!(out, "Unresolved indirect-site reasons (inventory for {inventoried}/{} functions):", index.functions.len())?;
    if inventoried == 0 { return writeln!(out, "  site inventory unavailable"); }
    if reasons.is_empty() { return writeln!(out, "  none"); }
    let mut ranked: Vec<_> = reasons.into_iter().map(|(reason, count)| (Reverse(count), reason)).collect();
    ranked.sort_unstable();
    for (Reverse(count), reason) in ranked.iter().take(TOP) {
        writeln!(out, "  {reason}: {count} sites")?;
    }
    if ranked.len() > TOP { writeln!(out, "  ... {} more reasons", ranked.len() - TOP)?; }
    Ok(())
}

fn memory(index: &Index, names: &Names<'_>, callers: &[Vec<usize>], direction: Memory, out: &mut impl Write) -> io::Result<()> {
    let rows = &index.functions;
    let flags: Vec<_> = rows.iter().map(|row| direction.flag(row)).collect();
    let imported: Vec<_> = rows.iter().map(|row| direction.imported(row)).collect();
    let mut covered = vec![CauseSet::default(); rows.len()];
    let mut seen = vec![0; rows.len()];
    let mut pending = Vec::new();
    let mut roots = BinaryHeap::with_capacity(TOP + 1);
    let mut root_count = 0;
    for (root, row) in rows.iter().enumerate() {
        let causes = direction.causes(row);
        if causes.is_empty() { continue; }
        // Reuse the visit marks across roots; diamonds, duplicate calls and
        // cycles each count a consumer once. An export only affects its callers.
        let mark = root + 1;
        seen[root] = mark;
        if flags[root] {
            let mut here = causes;
            here.remove(UnknownCause::ExportTruncation);
            covered[root].union(here);
        }
        // Callers that cannot establish this row's fixed mode record their own cause.
        let inherited = direction.inherited(row);
        if !inherited.is_empty() {
            pending.extend(callers[root].iter().copied().filter(|&caller| {
                imported[caller] && std::mem::replace(&mut seen[caller], mark) != mark
            }));
        }
        let mut ancestors = 0;
        while let Some(node) = pending.pop() {
            ancestors += 1;
            covered[node].union(inherited);
            for &caller in &callers[node] {
                if imported[caller] && seen[caller] != mark {
                    seen[caller] = mark;
                    pending.push(caller);
                }
            }
        }
        for cause in causes.iter() {
            let count = usize::from(inherited.contains(cause)) * ancestors
                + usize::from(flags[root] && cause != UnknownCause::ExportTruncation);
            if count != 0 {
                root_count += 1;
                roots.push((Reverse(count), row.entry, cause, root));
                if roots.len() > TOP { roots.pop(); }
            }
        }
    }
    let blocked = flags.iter().filter(|&&flag| flag).count();
    let (mut failed, mut other) = (0, 0);
    for ((flag, causes), row) in flags.iter().zip(&covered).zip(rows) {
        if *flag && causes.is_empty() {
            if row.failure.is_some() { failed += 1 } else { other += 1 }
        }
    }
    let direction = match direction { Memory::Read => "reads", Memory::Write => "writes" };
    writeln!(out, "Unknown {direction}: {blocked} blocked functions ({failed} whose analysis failed, {other} unattributed)")?;
    let mut totals: BTreeMap<_, usize> = BTreeMap::new();
    for causes in covered {
        for cause in causes.iter() { *totals.entry(cause).or_default() += 1; }
    }
    let mut totals: Vec<_> = totals.into_iter().map(|(cause, count)| (Reverse(count), cause.as_str())).collect();
    totals.sort_unstable();
    for (Reverse(count), cause) in totals.iter().take(TOP) {
        writeln!(out, "  {cause}: {count} distinct consumers")?;
    }
    if totals.len() > TOP { writeln!(out, "  ... {} more causes", totals.len() - TOP)?; }
    let roots = roots.into_sorted_vec();
    if !roots.is_empty() { writeln!(out, "  Top roots:")?; }
    for (Reverse(count), entry, cause, root) in roots {
        writeln!(out, "    {}: {} ({count} consumers)", FnName(names, Some(&rows[root]), entry), cause.as_str())?;
    }
    if root_count > TOP { writeln!(out, "    ... {} more roots", root_count - TOP)?; }
    Ok(())
}

#[derive(Serialize)]
struct Function {
    entry: Pc,
    label: String,
    analysis_failed: bool,
    guarded_effects: bool,
    declared_contract: bool,
    proved_receipt: bool,
}

impl Function {
    fn new(names: &Names<'_>, row: &FunctionSummary) -> Self {
        Self {
            entry: row.entry,
            label: FnName(names, Some(row), row.entry).to_string(),
            analysis_failed: row.failure.is_some(),
            guarded_effects: row.effects.guarded,
            declared_contract: row.declared,
            proved_receipt: row.proved_receipt,
        }
    }
}

impl fmt::Display for Function {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.label)?;
        for (flag, label) in [(self.analysis_failed, "analysis failed"), (self.guarded_effects, "guarded-effects"),
            (self.declared_contract, "declared-contract"), (self.proved_receipt, "proved-receipt")]
        {
            if flag { write!(out, " [{label}]")?; }
        }
        Ok(())
    }
}

#[derive(Serialize)]
struct Callee {
    function: Function,
    sites: Vec<Pc>,
    omitted_sites: usize,
    unknown: bool,
    unknown_when_link_mode_matches: Option<bool>,
    export_truncation: bool,
    local_causes: Option<CauseSet>,
}

#[derive(Clone, Copy, Serialize)]
struct Hop {
    caller: Pc,
    site: Pc,
    callee: Pc,
}

#[derive(Serialize)]
struct Root {
    function: Function,
    causes: CauseSet,
    distance: usize,
    /// The prefix of one shortest path, in caller-to-callee order.
    path: Vec<Hop>,
}

/// A recorded direct call whose target has no row in this snapshot: nothing
/// here says what it does, nor that it causes the caller's unknown effects.
#[derive(Serialize)]
struct Unindexed {
    target: Pc,
    label: String,
    sites: Vec<Pc>,
    omitted_sites: usize,
}

#[derive(Serialize)]
struct Detail {
    unknown: bool,
    unknown_when_link_mode_matches: Option<bool>,
    local_causes: Option<CauseSet>,
    /// Where the local causes arose (V14), first by block then position.
    local_cause_sites: Option<Vec<CauseSite>>,
    local_cause_sites_truncated: bool,
    direct_callees: Vec<Callee>,
    omitted_direct_callees: usize,
    transitive_roots: Vec<Root>,
    omitted_transitive_roots: usize,
}

#[derive(Serialize)]
struct Explanation {
    function: Function,
    scope: &'static str,
    link_mode: Option<bool>,
    local_cause_sites_recorded: bool,
    reads: Detail,
    writes: Detail,
    unindexed_callees: Vec<Unindexed>,
    omitted_unindexed_callees: usize,
}

/// Forward dual of `memory`: start at a consumer, expand only imported-unknown
/// rows, but allow a root with an export cut (no unknown effect in its own row).
/// BFS visits each function once. PC order breaks shortest-path ties, with the
/// least recorded call-site PC chosen when more than one edge makes a hop.
fn shortest_roots(names: &Names<'_>, focus: &FunctionSummary, direction: Memory) -> (Vec<Root>, usize) {
    if !direction.imported(focus) { return (Vec::new(), 0); }
    let rows = names.indexed_functions();
    let mut previous = BTreeMap::from([(focus.entry, None)]);
    let mut pending = VecDeque::from([(focus, 0)]);
    let mut edges = Vec::new();
    let mut roots = Vec::new();
    let mut omitted = 0;
    while let Some((caller, distance)) = pending.pop_front() {
        if distance != 0 {
            let causes = direction.inherited(caller);
            if !causes.is_empty() {
                if roots.len() == ROOTS {
                    omitted += 1;
                } else {
                    let mut path = Vec::with_capacity(distance.min(PATH_HOPS));
                    let mut entry = caller.entry;
                    for hop in (0..distance).rev() {
                        let step: Hop = previous[&entry].expect("non-focus row has a predecessor");
                        if hop < PATH_HOPS { path.push(step); }
                        entry = step.caller;
                    }
                    path.reverse();
                    roots.push(Root { function: Function::new(names, caller), causes, distance, path });
                }
            }
        }
        if !direction.imported(caller) { continue; }
        edges.clear();
        edges.extend(direct_edges(caller).map(|edge| (edge.target, edge.source)));
        edges.sort_unstable();
        for &(callee, site) in &edges {
            if let Entry::Vacant(slot) = previous.entry(callee)
                && let Some(&row) = rows.get(&callee)
                && (direction.imported(row) || !direction.inherited(row).is_empty())
            {
                slot.insert(Some(Hop { caller: caller.entry, site, callee }));
                pending.push_back((row, distance + 1));
            }
        }
    }
    (roots, omitted)
}

impl Detail {
    fn new(names: &Names<'_>, focus: &FunctionSummary, calls: &BTreeMap<Pc, BTreeSet<Pc>>,
        direction: Memory, (recorded, sited): (bool, bool)) -> Self
    {
        let mut direct_callees = Vec::new();
        let mut omitted_direct_callees = 0;
        let rows = names.indexed_functions();
        for (pc, sites) in calls {
            let Some(&row) = rows.get(pc) else { continue; };
            let unknown = direction.flag(row);
            let export_truncation = recorded && direction.causes(row).contains(UnknownCause::ExportTruncation);
            if !unknown && !export_truncation { continue; }
            if direct_callees.len() == CALLEES {
                omitted_direct_callees += 1;
            } else {
                direct_callees.push(Callee {
                    function: Function::new(names, row),
                    sites: sites.iter().copied().take(CALL_SITES).collect(),
                    omitted_sites: sites.len().saturating_sub(CALL_SITES),
                    unknown,
                    unknown_when_link_mode_matches: direction.at_mode(row),
                    export_truncation,
                    local_causes: recorded.then(|| direction.causes(row)),
                });
            }
        }
        let (transitive_roots, omitted_transitive_roots) = if recorded { shortest_roots(names, focus, direction) } else { (Vec::new(), 0) };
        let (sites, truncated) = direction.sites(focus);
        Self { unknown: direction.flag(focus), unknown_when_link_mode_matches: direction.at_mode(focus),
            local_causes: recorded.then(|| direction.causes(focus)),
            local_cause_sites: sited.then(|| sites.to_vec()), local_cause_sites_truncated: truncated,
            direct_callees, omitted_direct_callees, transitive_roots, omitted_transitive_roots }
    }

    fn render(&self, names: &Names<'_>, direction: &str, out: &mut impl Write) -> io::Result<()> {
        let status = |flag| if flag { "unknown effect flagged" } else { "no unknown effect flagged" };
        write!(out, "{direction}: {}", status(self.unknown))?;
        if let Some(flag) = self.unknown_when_link_mode_matches { write!(out, "; matching link mode: {}", status(flag))?; }
        writeln!(out)?;
        match self.local_causes {
            None => writeln!(out, "  Local causes: unavailable (requires index version 9)")?,
            Some(causes) => writeln!(out, "  Local causes: {}", cause_names(causes))?,
        }
        if let Some(sites) = self.local_cause_sites.as_ref().filter(|sites| !sites.is_empty()) {
            writeln!(out, "  Local cause sites ({}{}):", sites.len(),
                if self.local_cause_sites_truncated { format!(" of more; the first {MAX_CAUSE_SITES} by block") } else { String::new() })?;
            for site in sites {
                write!(out, "    {} at block {}", site.cause.as_str(), site.block)?;
                match site.op {
                    Some(op) => write!(out, " op {op}")?,
                    None => write!(out, " (its call or transfer)")?,
                }
                match site.source {
                    Some(pc) => writeln!(out, " @{pc}")?,
                    None => writeln!(out, " (no single machine instruction)")?,
                }
            }
        }
        writeln!(out, "  Recorded direct callees with an unknown flag or cut export ({}):",
            self.direct_callees.len() + self.omitted_direct_callees)?;
        for callee in &self.direct_callees {
            write!(out, "    {} [{}]", callee.function, status(callee.unknown))?;
            if let Some(flag) = callee.unknown_when_link_mode_matches { write!(out, " [matching link mode: {}]", status(flag))?; }
            if callee.export_truncation { write!(out, " [cut export]")?; }
            if let Some(causes) = callee.local_causes { write!(out, "; local causes: {}", cause_names(causes))?; }
            write!(out, "; call sites:")?;
            for site in &callee.sites { write!(out, " {site}")?; }
            if callee.omitted_sites != 0 { write!(out, " … {} more sites", callee.omitted_sites)?; }
            writeln!(out)?;
        }
        if self.omitted_direct_callees != 0 { writeln!(out, "    … {} more callees", self.omitted_direct_callees)?; }
        if self.local_causes.is_some() {
            writeln!(out, "  Reachable unknown roots ({}; one shortest path each):",
                self.transitive_roots.len() + self.omitted_transitive_roots)?;
            let rows = names.indexed_functions();
            let label = |entry| FnName(names, rows.get(&entry).copied(), entry);
            for root in &self.transitive_roots {
                let hops = if root.distance == 1 { "hop" } else { "hops" };
                writeln!(out, "    {}: {} ({} {hops})", root.function, cause_names(root.causes), root.distance)?;
                write!(out, "      {}", label(root.path[0].caller))?;
                for step in &root.path { write!(out, " --{}--> {}", step.site, label(step.callee))?; }
                if root.distance > root.path.len() { write!(out, " … {} more hops", root.distance - root.path.len())?; }
                writeln!(out)?;
            }
            if self.omitted_transitive_roots != 0 { writeln!(out, "    … {} more roots", self.omitted_transitive_roots)?; }
        }
        Ok(())
    }
}

fn cause_names(causes: CauseSet) -> impl fmt::Display {
    fmt::from_fn(move |out| {
        if causes.is_empty() { return out.write_str("none recorded"); }
        for (i, cause) in causes.iter().enumerate() {
            if i != 0 { out.write_str(", ")?; }
            out.write_str(cause.as_str())?;
        }
        Ok(())
    })
}

pub(super) fn explain(index: &Index, names: &Names<'_>, focus: &FunctionSummary, json: bool, out: &mut impl Write) -> io::Result<()> {
    let mut calls = BTreeMap::<_, BTreeSet<_>>::new();
    for edge in direct_edges(focus) { calls.entry(edge.target).or_default().insert(edge.source); }
    let recorded = index.carries_unknown_causes();
    let rows = names.indexed_functions();
    let unindexed: Vec<_> = calls.iter().filter(|(pc, _)| !rows.contains_key(*pc)).collect();
    let report = Explanation {
        function: Function::new(names, focus),
        scope: REACH_SCOPE,
        link_mode: focus.effects_mode.map(|mode| mode.bit),
        local_cause_sites_recorded: index.carries_cause_sites(),
        reads: Detail::new(names, focus, &calls, Memory::Read, (recorded, index.carries_cause_sites())),
        writes: Detail::new(names, focus, &calls, Memory::Write, (recorded, index.carries_cause_sites())),
        unindexed_callees: unindexed.iter().take(CALLEES).map(|&(&target, sites)| Unindexed {
            target, label: FnName(names, None, target).to_string(),
            sites: sites.iter().copied().take(CALL_SITES).collect(),
            omitted_sites: sites.len().saturating_sub(CALL_SITES),
        }).collect(),
        omitted_unindexed_callees: unindexed.len().saturating_sub(CALLEES),
    };
    if json {
        serde_json::to_writer(&mut *out, &report)?;
        return writeln!(out);
    }
    writeln!(out, "Unknown memory effects for {}", report.function)?;
    writeln!(out, "{}", report.scope)?;
    if index.carries_cause_sites() {
        writeln!(out, "Local causes are recorded by direction with their first {MAX_CAUSE_SITES} sites in this body \
            (the operation, or the call or transfer ending a block).")?;
    } else if recorded {
        writeln!(out, "Local causes are recorded by direction; their source PCs and blocks are not recorded.")?;
    }
    if let Some(mode) = report.link_mode {
        writeln!(out, "The matching link mode is {}; the unconditional flags hold for other callers.", u8::from(mode))?;
    }
    report.reads.render(names, "Reads", out)?;
    report.writes.render(names, "Writes", out)?;
    if !report.unindexed_callees.is_empty() {
        writeln!(out, "Recorded direct call targets with no row in this snapshot ({}; what they do is not recorded here):",
            report.unindexed_callees.len() + report.omitted_unindexed_callees)?;
        for callee in &report.unindexed_callees {
            write!(out, "  {}; call sites:", callee.label)?;
            for site in &callee.sites { write!(out, " {site}")?; }
            if callee.omitted_sites != 0 { write!(out, " … {} more sites", callee.omitted_sites)?; }
            writeln!(out)?;
        }
        if report.omitted_unindexed_callees != 0 { writeln!(out, "  … {} more targets", report.omitted_unindexed_callees)?; }
    }
    Ok(())
}
