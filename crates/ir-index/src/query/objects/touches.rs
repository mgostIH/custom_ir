//! Reverse multi-source BFS. Retain one parent per visited function per
//! landmark, materializing paths only for the final ranked intersection.
use super::*;
use crate::driver::parse_offset;
use crate::trace::Trace;
use std::collections::btree_map::Entry;

const SCOPE: &str = "Shortest indexed call paths to observed sites or entries, not exhaustive. Indirect and candidate edges are conditional. Trace filtering requires an observed entry PC; it does not show that a path executed or exclude other modes.";

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Step {
    distance: usize,
    next: Option<Pc>,
    site: Option<Pc>,
    evidence: &'static str,
}

type Tree = BTreeMap<Pc, Step>;

fn seed(tree: &mut Tree, owner: Pc, site: Option<Pc>, evidence: &'static str) {
    let step = Step { distance: 0, next: None, site, evidence };
    tree.entry(owner).and_modify(|old| *old = (*old).min(step)).or_insert(step);
}

impl Lookup<'_, '_> {
    fn seeds(&self, value: &str) -> Result<Tree, String> {
        let mut tree = Tree::new();
        if let Some(pos) = value.rfind(['+', '-']) && let Some(offset) = parse_offset(&value[pos..]) {
            if pos == 0 { return Err("missing field selector".into()); }
            for h in self.subject(&value[..pos], Some(offset), Direction::Any)?.fields {
                seed(&mut tree, h.function, h.source, h.provenance);
            }
            return Ok(tree);
        }
        let global = if value.contains("..") {
            self.index.select_global(self.names, value)?
        } else if let Some(global) = self.index.resolve_named_global(self.names, value)? {
            global
        } else if let Some(at) = address(&self.index.header, value)
            && !self.index.functions.iter().any(|f| f.entry.1 == at)
            && !self.atlas.incoming.keys().any(|pc| pc.1 == at) {
            Selector::Address(at)
        } else {
            seed(&mut tree, self.function(value)?, None, "entry");
            return Ok(tree);
        };
        let span = global.bytes();
        // Width is in bits and bounded by u16. Account for a selector inside
        // a wider access, using u128 for the last byte of the address space.
        let first = global.start().saturating_sub(u64::from(u16::MAX).div_ceil(8) - 1);
        for (&at, hits) in self.atlas.touches.range(first..) {
            if u128::from(at) >= span.end { break; }
            for &(owner, source, width) in hits {
                if u128::from(at) + u128::from(width).div_ceil(8) > span.start {
                    seed(&mut tree, owner, source, "direct");
                }
            }
        }
        Ok(tree)
    }

    fn paths(&self, value: &str, hops: usize, work: &mut usize) -> Result<Tree, String> {
        let mut tree = self.seeds(value)?;
        let mut frontier: Vec<_> = tree.keys().copied().collect();
        for distance in 1..=hops {
            if frontier.is_empty() { break; }
            let mut next = Vec::new();
            for target in frontier {
                for &(row, edge) in self.atlas.incoming.get(&target).into_iter().flatten() {
                    *work = work.checked_sub(1).ok_or("call neighborhood exceeds work cap; reduce --hops")?;
                    let f = &self.index.functions[row];
                    let call = &f.calls[edge];
                    let step = Step { distance, next: Some(target), site: Some(call.source), evidence: call.kind.as_str() };
                    match tree.entry(f.entry) {
                        Entry::Vacant(slot) => { slot.insert(step); next.push(f.entry); }
                        Entry::Occupied(mut slot) => if step < *slot.get() { slot.insert(step); },
                    }
                }
            }
            frontier = next;
        }
        *work = work.checked_sub(tree.len()).ok_or("call neighborhood exceeds work cap; reduce --hops")?;
        Ok(tree)
    }
}

fn observed(trace: &Trace) -> BTreeSet<u64> {
    trace.hits.keys().copied().chain(trace.edges.keys().copied())
        .chain(trace.edges.values().flat_map(|edges| edges.keys().map(|e| e.dst)))
        .chain(trace.snapshots.values().map(|s| s.entry))
        .chain(trace.observations.values().flat_map(|o| [Some(o.entry), o.site].into_iter().flatten())).collect()
}

#[derive(Serialize)]
struct Witness<'a> {
    landmark: &'a str,
    distance: usize,
    path: Vec<Pc>,
    calls: Vec<Pc>,
    call_kinds: Vec<&'static str>,
    site: Option<Pc>,
    evidence: &'static str,
}

fn witness<'a>(landmark: &'a str, tree: &Tree, mut entry: Pc) -> Witness<'a> {
    let distance = tree[&entry].distance;
    let mut path = Vec::with_capacity(distance + 1);
    let mut calls = Vec::with_capacity(distance);
    let mut call_kinds = Vec::with_capacity(distance);
    loop {
        path.push(entry);
        let step = tree[&entry];
        let Some(next) = step.next else {
            return Witness { landmark, distance, path, calls, call_kinds, site: step.site, evidence: step.evidence };
        };
        calls.push(step.site.expect("call site"));
        call_kinds.push(step.evidence);
        entry = next;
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
    let smallest = trees.iter().min_by_key(|t| t.len()).expect("first landmark");
    for &entry in smallest.keys() {
        if !lookup.atlas.rows.contains_key(&entry) || active.as_ref().is_some_and(|set| !set.contains(&entry.1)) { continue; }
        if let Some((total, max)) = trees.iter().try_fold((0, 0), |(sum, max), t| {
            let d = t.get(&entry)?.distance;
            Some((sum + d, max.max(d)))
        }) { rank.push((total, max, entry.1, entry)); }
    }
    rank.sort_unstable();
    let mut emit = || -> io::Result<()> {
        if options.json {
            write!(out, "{{\"query\":\"touches\",\"scope\":")?;
            serde_json::to_writer(&mut *out, SCOPE)?;
            write!(out, ",\"hops\":{hops},\"trace_filtered\":{},\"landmarks\":", active.is_some())?;
            serde_json::to_writer(&mut *out, &landmarks)?;
            write!(out, ",\"candidates\":[")?;
        } else {
            writeln!(out, "Touches {landmarks:?} hops={hops} trace_filtered={} candidates={}\n{SCOPE}", active.is_some(), rank.len())?;
        }
        for (i, &(total_hops, max_hops, _, entry)) in rank.iter().enumerate() {
            let row = Candidate { entry, label: lookup.label(entry), total_hops, max_hops,
                witnesses: landmarks.iter().zip(&trees).map(|(name, tree)| witness(name, tree, entry)).collect() };
            if options.json {
                if i != 0 { write!(out, ",")?; }
                serde_json::to_writer(&mut *out, &row)?;
            } else {
                writeln!(out, "{} total={total_hops} max={max_hops}", row.label)?;
                for w in row.witnesses {
                    write!(out, "  {} distance={}: {entry}", w.landmark, w.distance)?;
                    for ((site, kind), pc) in w.calls.iter().zip(&w.call_kinds).zip(&w.path[1..]) {
                        write!(out, " --{kind}@{site}--> {pc}")?;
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
