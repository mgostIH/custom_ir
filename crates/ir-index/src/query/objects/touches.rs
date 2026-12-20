//! Reverse multi-source BFS. Retain one parent per visited function per
//! landmark, materializing paths only for the final ranked intersection.
use super::*;
use crate::driver::parse_offset;
use crate::trace::Trace;
use std::collections::btree_map::Entry;

const SCOPE: &str = "Shortest indexed call paths to observed sites or entries, not exhaustive. Indirect and candidate edges are conditional. Trace filtering requires an observed entry PC; it does not show that a path executed or exclude other modes.";

// Bound suffixes are indivisible. A leaf reached through a specific
// binding must never become a free seed for all its other callers.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Prefix {
    target: Pc,
    call: Option<Pc>,
    tail: Option<usize>,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Step {
    distance: usize,
    next: Option<Pc>,
    site: Option<Pc>,
    evidence: &'static str,
    conditions: crate::CodePtrConditions,
    prefix: Option<Prefix>,
}

impl Step {
    fn local(site: Option<Pc>, evidence: &'static str) -> Self {
        Self { distance: 0, next: None, site, evidence, conditions: Default::default(), prefix: None }
    }
}

#[derive(Default)]
struct Tree {
    paths: BTreeMap<Pc, Step>,
    // Guarded leaf operations count for the leaf itself, but may be
    // entered only through the separately certified calling routes.
    guarded: BTreeMap<Pc, Step>,
}

fn seed(tree: &mut BTreeMap<Pc, Step>, owner: Pc, step: Step) {
    tree.entry(owner).and_modify(|old| *old = (*old).min(step)).or_insert(step);
}

fn charge(work: &mut usize, amount: usize) -> Result<(), String> {
    *work = work.checked_sub(amount).ok_or("call neighborhood exceeds work cap; narrow landmarks or reduce --hops")?;
    Ok(())
}

impl Lookup<'_, '_> {
    fn seeds(&self, value: &str, hops: usize, work: &mut usize) -> Result<Tree, String> {
        let mut tree = Tree::default();
        if let Some(pos) = value.rfind(['+', '-']) && let Some(offset) = parse_offset(&value[pos..]) {
            if pos == 0 { return Err("missing field selector".into()); }
            let view = self.subject(&value[..pos], Some(offset), Direction::Any)?;
            charge(work, view.work)?;
            for h in view.fields {
                charge(work, 1)?;
                let target = h.dispatcher.unwrap_or(h.function);
                let field = self.atlas.row(self.index, target).and_then(|f| f.local().param_fields.get(h.field?));
                if h.binding.is_some() && self.atlas.row(self.index,target).is_none_or(|f|
                    f.local().param_fields_truncated || field.is_none() && f.local().param_fields.iter().any(|p| Some(p.site) == h.site)) { continue; }
                let guarded = field.is_some_and(|p| !p.guards.is_empty());
                if let Some((caller, call)) = h.binding.or_else(|| h.dispatcher.map(|_| (h.function, h.source))) {
                    // A conditional placement is retained by --layout, not
                    // promoted to a caller witness without a matching route.
                    if guarded && h.dispatcher.is_none() { continue; }
                    let distance = h.tail.map_or(1, |i| self.atlas.tails[i].len());
                    if distance > hops { continue; }
                    let site = field.map_or(h.source, |p| p.source);
                    let evidence = if h.dispatcher.is_some() { "via-dispatcher" } else { "bound" };
                    let prefix = Some(Prefix { target, call, tail: h.tail });
                    seed(&mut tree.paths, caller, Step { distance, prefix, ..Step::local(site, evidence) });
                } else {
                    let seeds = if guarded { &mut tree.guarded } else { &mut tree.paths };
                    seed(seeds, target, Step::local(h.source, h.provenance));
                }
            }
            return Ok(tree);
        }
        let global = if value.contains("..") {
            self.index.select_global(self.names, value)?
        } else {
            match self.resolve(value)? {
                Subject::Object(selector) => selector,
                Subject::Function(pc) => {
                    charge(work, 1)?;
                    seed(&mut tree.paths, pc, Step::local(None, "entry"));
                    return Ok(tree);
                }
            }
        };
        let span = global.bytes(&self.index.header.semantic_contract.memory_regions);
        if span.is_empty() { return Ok(tree); }
        let first = global.start().saturating_sub(u64::from(u16::MAX).div_ceil(8) - 1);
        for (&at, hits) in self.atlas.touches.range(first..) {
            if u128::from(at) >= span.end { break; }
            charge(work, 1 + hits.len())?;
            for &(owner, source, width) in hits {
                if u128::from(at) + u128::from(width).div_ceil(8) > span.start {
                    seed(&mut tree.paths, owner, Step::local(source, "direct"));
                }
            }
        }
        Ok(tree)
    }

    fn paths(&self, value: &str, hops: usize, work: &mut usize) -> Result<Tree, String> {
        let mut tree = self.seeds(value, hops, work)?;
        // Initial costs range from zero to the bounded forwarding depth.
        // Process buckets in distance order; a cheaper path may supersede
        // a previously queued bound seed, never a settled node.
        let mut buckets = BTreeMap::<usize, Vec<Pc>>::new();
        for (&pc, step) in &tree.paths { buckets.entry(step.distance).or_default().push(pc); }
        while let Some((distance, frontier)) = buckets.pop_first() {
            if distance >= hops { break; }
            for target in frontier {
                if tree.paths[&target].distance != distance { continue; }
                for &(row, edge) in self.atlas.incoming.get(&target).into_iter().flatten() {
                    charge(work, 1)?;
                    let f = &self.index.functions[row];
                    let (site, evidence, conditions) = match edge {
                        CallRef::Edge(j) => {
                            let e = &f.joined().calls[j];
                            (Some(e.source), e.kind.as_str(), Default::default())
                        }
                        CallRef::Indirect(j) => {
                            let s = &f.joined().indirect_sites.as_ref().expect("typed site")[j];
                            let kind = match s.kind {
                                crate::SiteKind::ComputedCall => "computed-call",
                                crate::SiteKind::TrampolineCall => "trampoline-call",
                                crate::SiteKind::IndirectJump => unreachable!("not a call"),
                            };
                            (s.source, kind, s.evidence.conditions)
                        }
                    };
                    let step = Step { distance: distance + 1, next: Some(target), site, evidence, conditions, prefix: None };
                    match tree.paths.entry(f.entry) {
                        Entry::Vacant(slot) => { slot.insert(step); }
                        Entry::Occupied(mut slot) => {
                            if step >= *slot.get() { continue; }
                            let previous = slot.insert(step);
                            if previous.distance == step.distance { continue; }
                        }
                    }
                    buckets.entry(step.distance).or_default().push(f.entry);
                }
            }
        }
        charge(work, tree.paths.len() + tree.guarded.len())?;
        Ok(tree)
    }
}

fn observed(trace: &Trace) -> BTreeSet<Pc> {
    let mut seen = BTreeSet::new();
    let mut record = |pc,context| seen.extend(trace.exact(trace.code(pc,context)));
    for &pc in trace.hits.keys() { record(pc,None); }
    for &Pc(ctx,pc) in trace.contextual_hits.keys() { record(pc,Some(ctx)); }
    for (&pc,ranges) in &trace.mem_ranges {
        for m in ranges { record(pc,m.context); }
    }
    for o in trace.observations.values() { record(o.site.unwrap_or(o.entry),None); }
    for (&src, edges) in &trace.edges {
        for e in edges.keys() {
            record(src,e.src_context);
            record(e.dst,e.dst_context);
            if let Some(o) = e.owner { record(o,e.owner_context); }
        }
    }
    for (&src, calls) in &trace.call_samples {
        for c in calls {
            record(src,c.site_context);
            record(c.callee,c.callee_context);
            if let Some(o) = c.owner { record(o,c.owner_context); }
        }
    }
    for (&src, probes) in &trace.vptr_samples {
        for p in probes {
            record(src,p.site_context);
            if let Some(o) = p.owner { record(o,p.owner_context); }
        }
    }
    seen.extend(trace.snapshots.values().filter_map(|s| trace.exact(trace.snapshot_pc(s))));
    seen
}

#[derive(Serialize)]
struct Witness<'a> {
    landmark: &'a str,
    distance: usize,
    path: Vec<Pc>,
    calls: Vec<Option<Pc>>,
    call_conditions: Vec<crate::CodePtrConditions>,
    call_kinds: Vec<&'static str>,
    site: Option<Pc>,
    evidence: &'static str,
}

fn witness<'a>(landmark: &'a str, tree: &Tree, mut entry: Pc, atlas: &Atlas) -> Witness<'a> {
    let mut step = tree.guarded.get(&entry).copied().unwrap_or_else(|| tree.paths[&entry]);
    let distance = step.distance;
    let mut path = Vec::with_capacity(distance + 1);
    let mut calls = Vec::with_capacity(distance);
    let mut call_kinds = Vec::with_capacity(distance);
    let mut call_conditions = Vec::with_capacity(distance);
    path.push(entry);
    loop {
        let Some(next) = step.next else {
            if let Some(prefix) = step.prefix {
                let one = [(prefix.target, prefix.call)];
                let suffix = prefix.tail.map_or(one.as_slice(), |i| atlas.tails[i].as_slice());
                for &(target, source) in suffix {
                    path.push(target);
                    calls.push(source);
                    call_kinds.push("direct");
                    call_conditions.push(Default::default());
                }
            }
            return Witness { landmark, distance, path, calls, call_kinds, call_conditions, site: step.site, evidence: step.evidence };
        };
        calls.push(step.site);
        call_kinds.push(step.evidence);
        call_conditions.push(step.conditions);
        entry = next;
        path.push(entry);
        step = tree.paths[&entry];
    }
}

#[derive(Serialize)]
struct Candidate<'a> {
    entry: Pc,
    label: String,
    total_hops: usize,
    max_hops: usize,
    witnesses: Vec<Witness<'a>>,
}

pub(super) fn render(lookup: &Lookup<'_, '_>, first: &str, options: QueryOptions<'_>, out: &mut impl Write) -> Result<(), String> {
    let hops = options.hops.unwrap_or(2);
    let landmarks: Vec<_> = std::iter::once(first).chain(options.landmarks.iter().map(String::as_str)).collect();
    let mut work = 1 << 23;
    let trees = landmarks.iter().map(|s| lookup.paths(s, hops, &mut work)).collect::<Result<Vec<_>, _>>()?;
    let active = options.trace.map(observed);
    let mut rank = Vec::new();
    let smallest = trees.iter().min_by_key(|t| t.paths.len() + t.guarded.len()).expect("first landmark");
    for &entry in smallest.paths.keys().chain(smallest.guarded.keys().filter(|pc| !smallest.paths.contains_key(pc))) {
        if !lookup.atlas.rows.contains_key(&entry) || active.as_ref().is_some_and(|set| !set.contains(&entry)) { continue; }
        if let Some((total, max)) = trees.iter().try_fold((0, 0), |(sum, max), t| {
            let d = t.guarded.get(&entry).or_else(|| t.paths.get(&entry))?.distance;
            Some((sum + d, max.max(d)))
        }) {
            // Charge all output nodes before writing a byte. A linear
            // chain has linear search cost but quadratic witness output.
            charge(&mut work, total + landmarks.len())?;
            rank.push((total, max, entry.1, entry));
        }
    }
    rank.sort_unstable();
    let mut emit = || -> io::Result<()> {
        if options.json {
            write!(out, "{{\"query\":\"touches\",\"scope\":")?;
            serde_json::to_writer(&mut *out, SCOPE)?;
            write!(out, ",\"hops\":{hops},\"trace_filtered\":{},\"truncated\":{},\"landmarks\":", active.is_some(), lookup.atlas.truncated)?;
            serde_json::to_writer(&mut *out, &landmarks)?;
            write!(out, ",\"candidates\":[")?;
        } else {
            writeln!(out, "Touches {landmarks:?} hops={hops} trace_filtered={} candidates={}\n{SCOPE}", active.is_some(), rank.len())?;
            if lookup.atlas.truncated { writeln!(out, "Image field or slot inventory truncated")?; }
        }
        for (i, &(total_hops, max_hops, _, entry)) in rank.iter().enumerate() {
            let row = Candidate { entry, label: lookup.label(entry), total_hops, max_hops,
                witnesses: landmarks.iter().zip(&trees).map(|(name, tree)| witness(name, tree, entry, lookup.atlas)).collect() };
            if options.json {
                if i != 0 { write!(out, ",")?; }
                crate::display::write_address_json(out, &row)?;
            } else {
                writeln!(out, "{} total={total_hops} max={max_hops}", row.label)?;
                for w in row.witnesses {
                    write!(out, "  {} distance={}: {entry}", w.landmark, w.distance)?;
                    for (i, &pc) in w.path[1..].iter().enumerate() {
                        write!(out, " --{}@", w.call_kinds[i])?;
                        if let Some(site) = w.calls[i] { write!(out, "{site}")?; } else { write!(out, "no_pc")?; }
                        if !w.call_conditions[i].is_empty() { write!(out, " {}", w.call_conditions[i])?; }
                        write!(out, "--> {pc}")?;
                    }
                    write!(out, " {}", w.evidence)?;
                    if let Some(site) = w.site { write!(out, " at {site}")?; }
                    writeln!(out)?;
                }
            }
        }
        if options.json { writeln!(out, "]}}")?; }
        Ok(())
    };
    emit().map_err(|e| e.to_string())
}

#[test]
fn repeated_overlapping_hits_are_metered_before_deduplication() -> Result<(), String> {
    let index = Index::default();
    let names = index.query_names(None, None);
    let mut atlas = Atlas::default();
    atlas.touches.insert(0x9000, vec![(Pc(0, 0x100), None, 32); 32]);
    let lookup = Lookup { index: &index, names: &names, atlas: &atlas };
    let mut budget = 16;
    assert!(matches!(lookup.paths("0x9000..0x9004", 0, &mut budget), Err(e) if e.contains("work cap")));
    let mut budget = 64;
    assert_eq!(lookup.paths("0x9000..0x9004", 0, &mut budget)?.paths.len(), 1);
    Ok(())
}

#[test]
fn long_chain_exhausts_witness_budget_before_output() -> Result<(), String> {
    let mut index = Index::default();
    for i in 1..=4100 {
        let mut row = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, i);
            fixture.edit_identity().name = format!("node{i}");
            fixture
        };
        let entry = row.entry;
        if i > 1 { row.joined_mut().calls.push(CallEdge { source: entry, target: Pc(0, i - 1), kind: crate::EdgeKind::Direct,
            args: vec![], reads: None, location: None }); }
        index.functions.push(row);
    }
    let mut output = Vec::new();
    let err = index.query_with_options("--touches", Some("node1"), &mut output, None, None,
        QueryOptions { hops: Some(4100), ..Default::default() }).expect_err("quadratic output");
    assert!(err.contains("work cap") && output.is_empty(), "{err}");
    Ok(())
}
