//! Call-graph queries over the snapshot's proved direct calls: the transitive
//! footprint below one function and the shortest call paths between two.
//! Nothing is relifted, and only `direct` edges between analyzed bodies are
//! followed: every other transfer is counted as a boundary, never guessed.
use super::{FnName, Names, lookup::{flags, write_regular_accesses}};
use crate::{Completeness, EdgeKind, FunctionSummary, Index, UnknownCause, display::Count, globals::Form};
use ir_analysis::effects::CauseSet;
use ir_analysis::Pc;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque, btree_map::Entry},
    io::{self, Write},
};

/// Default hop bound of `--call-paths`.
pub(super) const CALL_PATH_DEPTH: usize = 8;
/// How discovery spells an instruction it could not lift, in a row's diagnostics.
const UNSUPPORTED: &str = "UnsupportedInstruction";
type Functions<'a> = BTreeMap<Pc, &'a FunctionSummary>;

/// A row whose analysis succeeded: the only kind the walks enter or leave.
fn analyzed<'a>(functions: &Functions<'a>, pc: Pc) -> Option<&'a FunctionSummary> {
    functions.get(&pc).copied().filter(|f| f.failure.is_none())
}

/// Proved direct calls of `f` to analyzed bodies, by callee, each with its
/// ascending call-site PCs. `goal` is also a callee without an analyzed body:
/// a path may end at a function nothing is known about.
fn direct_calls(f: &FunctionSummary, functions: &Functions<'_>, goal: Option<Pc>) -> BTreeMap<Pc, BTreeSet<Pc>> {
    let mut calls = BTreeMap::<_, BTreeSet<_>>::new();
    for edge in &f.calls {
        let followed = edge.kind == EdgeKind::Direct && analyzed(functions, edge.target).is_some();
        if followed || matches!(edge.kind, EdgeKind::Direct | EdgeKind::DirectExternal) && goal == Some(edge.target) {
            calls.entry(edge.target).or_default().insert(edge.source);
        }
    }
    calls
}

#[derive(Default)]
struct Touch {
    reads: usize,
    writes: usize,
    /// Of those, placed by the effect analysis, and of those at one of several places.
    placed: usize,
    may: usize,
    functions: BTreeSet<Pc>,
    local: bool,
    depth: usize,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Coordinate {
    /// A labeled object's base, or the access's own address when unlabeled.
    Global(u64),
    Cell(u64),
    Table(u64, i64),
}

struct Subtree<'a> {
    /// Breadth-first: every function once, at its shortest call depth.
    order: Vec<(Pc, &'a FunctionSummary, usize)>,
    /// Callees first met at the depth limit, and so not entered.
    cut: BTreeSet<Pc>,
}

fn subtree<'a>(root: &'a FunctionSummary, functions: &Functions<'a>, depth: Option<usize>) -> Subtree<'a> {
    let mut seen = BTreeSet::from([root.entry]);
    let mut pending = VecDeque::from([(root, 0)]);
    let mut result = Subtree { order: Vec::new(), cut: BTreeSet::new() };
    while let Some((f, at)) = pending.pop_front() {
        result.order.push((f.entry, f, at));
        for &callee in direct_calls(f, functions, None).keys() {
            // Breadth-first order: a callee unseen at the limit has no shorter path.
            if depth.is_some_and(|limit| at >= limit) {
                if !seen.contains(&callee) { result.cut.insert(callee); }
            } else if seen.insert(callee) {
                pending.push_back((functions[&callee], at + 1));
            }
        }
    }
    result
}

impl Index {
    /// The footprint recorded below `target` along proved direct calls. The
    /// function's own effect flags are the proved summary; the listed
    /// observations are the subtree's recorded local access sites.
    pub(super) fn transitive_effects(
        &self, names: &Names<'_>, target: &str, depth: Option<usize>, limit: usize, out: &mut impl Write,
    ) -> io::Result<()> {
        let functions = names.indexed_functions();
        let entry = self.select_function(names, target, functions).map_err(io::Error::other)?;
        let label = |pc| FnName(names, functions.get(&pc).copied(), pc);
        let Some(root) = analyzed(functions, entry) else {
            return match functions.get(&entry).and_then(|f| f.failure.as_deref()) {
                Some(why) => writeln!(out, "Transitive effects of {}: its analysis failed ({why}); no summary and no call list is proved for it", label(entry)),
                None => writeln!(out, "Transitive effects of {}: no indexed body", label(entry)),
            };
        };
        let tree = subtree(root, functions, depth);
        writeln!(out, "Transitive effects of {} over proved direct calls (snapshot evidence; nothing relifted)", label(entry))?;
        let deepest = tree.order.last().map_or(0, |&(.., at)| at);
        write!(out, "  subtree: {} reachable below it (deepest shortest path {})",
            Count(tree.order.len() - 1, "function"), Count(deepest, "call"))?;
        match depth {
            Some(limit) if !tree.cut.is_empty() => writeln!(out, "; depth limit {limit}: {} not followed", Count(tree.cut.len(), "further callee"))?,
            Some(limit) => writeln!(out, "; depth limit {limit} not reached")?,
            None => writeln!(out)?,
        }

        // Transfers the walk does not follow, wherever they occur in the subtree.
        let mut external = BTreeSet::new();
        let mut candidates = 0;
        let (mut closed, mut corroborated, mut open) = (0, 0, 0);
        let mut unresolved = Vec::new();
        let mut unsupported = Vec::new();
        let mut legacy = Vec::new();
        let mut uninventoried = 0;
        for &(pc, f, _) in &tree.order {
            for edge in &f.calls {
                let direct = matches!(edge.kind, EdgeKind::Direct | EdgeKind::DirectExternal);
                if direct && (edge.kind == EdgeKind::DirectExternal || analyzed(functions, edge.target).is_none()) {
                    external.insert(edge.target);
                } else if !direct && edge.kind.is_call() {
                    candidates += 1;
                }
            }
            match &f.indirect_sites {
                Some(sites) => for site in sites {
                    match site.completeness {
                        Completeness::Exhaustive => closed += 1,
                        Completeness::Corroborated => corroborated += 1,
                        Completeness::Open => open += 1,
                    }
                },
                None => uninventoried += 1,
            }
            if f.local_unresolved { unresolved.push(pc); }
            if f.unmodeled_here { unsupported.push(pc); }
            // A snapshot from before the typed mark has only discovery's note.
            if !f.unmodeled && f.diagnostics.iter().any(|d| d.starts_with(UNSUPPORTED)) { legacy.push(pc); }
        }
        let list = |out: &mut dyn Write, items: &[Pc]| -> io::Result<()> {
            for (n, &pc) in items.iter().take(limit).enumerate() {
                write!(out, "{}{}", if n == 0 { " " } else { ", " }, label(pc))?;
            }
            if items.len() > limit { write!(out, "{}{} more", if limit == 0 { " " } else { ", " }, items.len() - limit)?; }
            writeln!(out)
        };
        writeln!(out, "  not followed: {} without an analyzed body; {} (closed {closed}, \
            partially evidenced {corroborated}, open {open}); {}",
            Count(external.len(), "direct target"), Count(closed + corroborated + open, "indirect site"),
            Count(candidates, "unproved call candidate"))?;
        if uninventoried != 0 {
            writeln!(out, "  indirect-site inventory unavailable for {} of the subtree", Count(uninventoried, "function"))?;
        }
        if !unresolved.is_empty() {
            write!(out, "  unresolved local transfers in {}:", Count(unresolved.len(), "function"))?;
            list(out, &unresolved)?;
        }
        if !unsupported.is_empty() {
            write!(out, "  an instruction the lifter does not model is in the body of {} (its effects, and execution past it, are not described):",
                Count(unsupported.len(), "function"))?;
            list(out, &unsupported)?;
        }
        if !legacy.is_empty() {
            write!(out, "  unsupported-instruction diagnostics without the typed mark (discovery evidence of an older snapshot) in {}:",
                Count(legacy.len(), "function"))?;
            list(out, &legacy)?;
        }

        let summary: Vec<_> = flags(root).collect();
        writeln!(out, "  proved summary of the function (effect analysis, including every modeled callee): {}",
            if summary.is_empty() { "none flagged".into() } else { summary.join(", ") })?;
        if root.effects.range_specialized {
            writeln!(out, "    range-specialized-effects: {}; the subtree below lists generic callee rows", crate::RANGE_SPECIALIZED_SCOPE)?;
        }
        let beyond = |unknown: bool| match (unknown, root.unmodeled) {
            (true, _) => "possible",
            (false, false) => "none: every modeled access has a region",
            (false, true) => "none among modeled instructions; the code below holds an unmodeled instruction",
        };
        writeln!(out, "    reads beyond recorded regions: {}; writes beyond recorded regions: {}",
            beyond(root.effects.unknown_read), beyond(root.effects.unknown_write))?;
        write_regular_accesses(out, names, root, limit)?;
        // A region need not have a global coordinate: say what the list below leaves out.
        let mut unlisted = crate::RelativePlaces::default();
        for &(_, f, _) in &tree.order {
            for (sum, own) in [(&mut unlisted.entry, f.unlisted.entry), (&mut unlisted.frame, f.unlisted.frame),
                (&mut unlisted.other, f.unlisted.other)]
            {
                for (total, n) in sum.iter_mut().zip(own) { *total = total.saturating_add(n); }
            }
        }
        if !unlisted.is_empty() {
            writeln!(out, "    regions without a global coordinate, not in the observations below: relative to an entry register \
                R{} W{} (callers place a callee's as via_call witnesses); in a frame R{} W{}; through a chain of cells R{} W{}",
                unlisted.entry[0], unlisted.entry[1], unlisted.frame[0], unlisted.frame[1], unlisted.other[0], unlisted.other[1])?;
        }
        if self.carries_unknown_causes() {
            for (direction, unknown, pick) in [
                ("reads", root.effects.unknown_read, (|f: &FunctionSummary| f.unknown_causes.read) as fn(&FunctionSummary) -> CauseSet),
                ("writes", root.effects.unknown_write, |f| f.unknown_causes.write),
            ] {
                if !unknown { continue; }
                // Where the unknown effect enters: functions of the subtree that record a local cause.
                // A call that does not establish a callee's link mode records `link_mode` itself.
                let mut by_cause = BTreeMap::<UnknownCause, Vec<Pc>>::new();
                for &(pc, f, _) in &tree.order {
                    for cause in pick(f).iter().filter(|&cause| pc == root.entry
                        || cause != UnknownCause::ExportTruncation && cause != UnknownCause::ModeFixedReturn)
                    {
                        by_cause.entry(cause).or_default().push(pc);
                    }
                }
                let mut ranked: Vec<_> = by_cause.into_iter().collect();
                ranked.sort_by(|(a, x), (b, y)| y.len().cmp(&x.len()).then(a.cmp(b)));
                writeln!(out, "    unknown {direction} enter through local causes in the subtree{}", if ranked.is_empty() { ": none recorded" } else { ":" })?;
                for (cause, functions) in &ranked {
                    write!(out, "      {} in {}:", cause.as_str(), Count(functions.len(), "function"))?;
                    list(out, functions)?;
                }
            }
        }

        // Where each effect enters: functions that have it while no analyzed
        // direct callee of theirs does.
        for (name, has) in [
            ("device-read", (|f: &FunctionSummary| f.effects.device_read) as fn(&FunctionSummary) -> bool),
            ("device-write", |f| f.effects.device_write),
            ("barrier", |f| f.effects.barrier),
            ("trap", |f| f.effects.trap),
            ("read-input", |f| f.effects.read_input),
        ] {
            let sources: Vec<_> = tree.order.iter().filter(|&&(_, f, _)| {
                has(f) && !direct_calls(f, functions, None).keys().any(|callee| has(functions[callee]))
            }).map(|&(pc, ..)| pc).collect();
            if !sources.is_empty() {
                write!(out, "  {name} enters in {}:", Count(sources.len(), "function"))?;
                list(out, &sources)?;
            }
        }

        let labels = names.object_labels();
        let mut touched = BTreeMap::<Coordinate, Touch>::new();
        let mut malformed = 0;
        for &(pc, f, at) in &tree.order {
            for access in &f.accesses {
                let coordinate = if access.cell {
                    Coordinate::Cell(access.base)
                } else if access.stride != 0 {
                    Coordinate::Table(access.base, access.stride)
                } else {
                    // The address in the access's own width and arithmetic, as the layouts use it.
                    let Ok(form) = Form::validate(access) else {
                        malformed += 1;
                        continue;
                    };
                    let address = form.coordinate(access, access.offset);
                    let mut object = None;
                    let _ = labels.visit(address, |candidate| -> Result<(), ()> {
                        object.get_or_insert(candidate.base);
                        Ok(())
                    });
                    Coordinate::Global(object.unwrap_or(address))
                };
                let touch = touched.entry(coordinate).or_insert_with(|| Touch { depth: at, ..Touch::default() });
                if access.write { touch.writes += 1 } else { touch.reads += 1 }
                touch.placed += usize::from(access.places != 0);
                touch.may += usize::from(access.places > 1);
                touch.functions.insert(pc);
                touch.local |= at == 0;
            }
        }
        writeln!(out, "  memory observations (recorded local access sites per function, with regions the effect analysis placed; \
            via_call witnesses are not repeated here):")?;
        if malformed != 0 {
            writeln!(out, "    {malformed} accesses with no valid address form are not listed")?;
        }
        for (title, pick) in [
            ("direct globals", (|c: &Coordinate| matches!(c, Coordinate::Global(_))) as fn(&Coordinate) -> bool),
            ("pointer-cell pointees", |c| matches!(c, Coordinate::Cell(_))),
            ("strided tables", |c| matches!(c, Coordinate::Table(..))),
        ] {
            let rows: Vec<_> = touched.iter().filter(|(c, _)| pick(c)).collect();
            let local = rows.iter().filter(|(_, touch)| touch.local).count();
            let (reads, writes) = rows.iter().fold((0, 0), |(r, w), (_, touch)| (r + touch.reads, w + touch.writes));
            writeln!(out, "    {title}: {} ({local} touched by the function itself, {} only below it); R{reads} W{writes}",
                rows.len(), rows.len() - local)?;
            for (coordinate, touch) in rows.iter().take(limit) {
                let scope = if touch.local { "local" } else { "below" };
                write!(out, "      [{scope}] ")?;
                match **coordinate {
                    Coordinate::Global(base) => write!(out, "{}", labels.address(base))?,
                    Coordinate::Cell(base) => write!(out, "pointee of {}", labels.address(base))?,
                    Coordinate::Table(base, stride) => write!(out, "{} stride {stride}", labels.address(base))?,
                }
                write!(out, " R{} W{} in {} (nearest at depth {})", touch.reads, touch.writes,
                    Count(touch.functions.len(), "function"), touch.depth)?;
                match (touch.placed, touch.may) {
                    (0, _) => writeln!(out)?,
                    (placed, 0) => writeln!(out, "; {placed} placed by the effect analysis")?,
                    (placed, may) => writeln!(out, "; {placed} placed by the effect analysis, {may} of them at one of several places (may touch)")?,
                }
            }
            if rows.len() > limit {
                writeln!(out, "      {} more omitted (use --witness-limit N or --all-witnesses)", rows.len() - limit)?;
            }
        }
        Ok(())
    }

    /// Shortest chains of proved direct calls from `from` to `to`, with the
    /// call sites of each hop. A missing path says nothing about indirect,
    /// unresolved or unknown callers.
    pub(super) fn call_paths(
        &self, names: &Names<'_>, (from, to): (&str, &str), depth: usize, limit: usize, out: &mut impl Write,
    ) -> io::Result<()> {
        let functions = names.indexed_functions();
        let start = self.select_function(names, from, functions).map_err(io::Error::other)?;
        let goal = self.select_function(names, to, functions).map_err(io::Error::other)?;
        let label = |pc| FnName(names, functions.get(&pc).copied(), pc);
        writeln!(out, "Direct-call paths from {} to {} (proved direct calls only, at most {})", label(start), label(goal), Count(depth, "call"))?;
        if analyzed(functions, start).is_none() {
            return writeln!(out, "  the source has no analyzed body: its calls are unknown");
        }
        let calls = |pc: Pc| direct_calls(functions[&pc], functions, Some(goal));
        // Levels of the breadth-first search from the source. The goal is
        // tested on edges, so a path back to the source itself is a cycle; a
        // goal without an analyzed body ends a path and starts none.
        let mut dist = BTreeMap::from([(start, 0usize)]);
        let mut frontier = vec![start];
        let mut length = None;
        for hop in 1..=depth {
            let mut next = Vec::new();
            for &pc in &frontier {
                for &callee in calls(pc).keys() {
                    if callee == goal { length = Some(hop); }
                    if analyzed(functions, callee).is_some() && let Entry::Vacant(unseen) = dist.entry(callee) {
                        unseen.insert(hop);
                        next.push(callee);
                    }
                }
            }
            if length.is_some() || next.is_empty() { break; }
            frontier = next;
        }
        let Some(length) = length else {
            let callers = self.functions.iter().filter(|f| f.calls.iter()
                .any(|edge| matches!(edge.kind, EdgeKind::Direct | EdgeKind::DirectExternal) && edge.target == goal)).count();
            let within = dist.len() - 1;
            writeln!(out, "  no such path: {} {} within {} of the source; \
                the target has {}", Count(within, "function"), if within == 1 { "is" } else { "are" }, Count(depth, "direct call"),
                Count(callers, "known direct caller"))?;
            return writeln!(out, "  indirect, unresolved and unknown transfers are not followed, so this is not a proof of unreachability");
        };
        // Count shortest paths to the goal from each function, deepest level
        // first. A saturated count is a lower bound.
        let mut by_level = vec![Vec::new(); length];
        for (&pc, &at) in &dist {
            if at < length { by_level[at].push(pc); }
        }
        let mut count = BTreeMap::<Pc, u64>::new();
        let step = |pc: Pc, at: usize, count: &BTreeMap<Pc, u64>| -> Vec<(Pc, u64)> {
            calls(pc).into_keys().filter_map(|callee| {
                if at + 1 == length {
                    (callee == goal).then_some((callee, 1))
                } else {
                    (dist.get(&callee) == Some(&(at + 1))).then(|| count.get(&callee).copied()).flatten()
                        .filter(|&n| n != 0).map(|n| (callee, n))
                }
            }).collect()
        };
        for at in (0..length).rev() {
            for &pc in &by_level[at] {
                let total = step(pc, at, &count).iter().fold(0u64, |sum, &(_, n)| sum.saturating_add(n));
                count.insert(pc, total);
            }
        }
        let total = count[&start];
        writeln!(out, "  shortest length {length}: {}{}{}", if total == u64::MAX { "at least " } else { "" },
            Count(usize::try_from(total).unwrap_or(usize::MAX), "path"),
            if total as u128 > limit as u128 { format!(", showing {limit}") } else { String::new() })?;
        // Depth-first in callee order: deterministic, and never a dead end.
        let mut stack = vec![(vec![start], step(start, 0, &count).into_iter())];
        let mut shown = 0;
        while shown < limit && let Some(top) = stack.len().checked_sub(1) {
            let Some((callee, _)) = stack[top].1.next() else { stack.pop(); continue };
            let mut extended = stack[top].0.clone();
            extended.push(callee);
            if extended.len() == length + 1 {
                shown += 1;
                writeln!(out, "  path {shown}:")?;
                for pair in extended.windows(2) {
                    let sites: Vec<_> = calls(pair[0])[&pair[1]].iter().map(Pc::to_string).collect();
                    writeln!(out, "    {} calls {} at {}", label(pair[0]), label(pair[1]), sites.join(", "))?;
                }
            } else {
                let at = extended.len() - 1;
                let options = step(callee, at, &count).into_iter();
                stack.push((extended, options));
            }
        }
        Ok(())
    }
}
