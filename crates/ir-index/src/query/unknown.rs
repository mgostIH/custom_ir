use super::{FnName, Names};
use crate::{Completeness, EdgeKind, Index, UnknownCause};
use ir_analysis::effects::CauseSet;
use std::{cmp::Reverse, collections::{BTreeMap, BinaryHeap}, io::{self, Write}};

const TOP: usize = 8;

pub(super) fn render(index: &Index, names: &Names<'_>, out: &mut impl Write) -> io::Result<()> {
    if index.carries_unknown_causes() {
        let entries: BTreeMap<_, _> = index.functions.iter().enumerate().map(|(i, f)| (f.entry, i)).collect();
        let mut callers = vec![Vec::new(); entries.len()];
        for (i, row) in index.functions.iter().enumerate() {
            for call in &row.calls {
                // Candidate targets and local transfers do not import effects.
                if matches!(call.kind, EdgeKind::Direct | EdgeKind::DirectExternal)
                    && let Some(&target) = entries.get(&call.target)
                    && callers[target].last() != Some(&i)
                {
                    callers[target].push(i);
                }
            }
        }
        writeln!(out, "Memory cause reachability follows recorded direct calls through unknown rows (not a per-call proof).")?;
        memory(index, names, &callers, false, out)?;
        memory(index, names, &callers, true, out)?;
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

fn memory(index: &Index, names: &Names<'_>, callers: &[Vec<usize>], write: bool, out: &mut impl Write) -> io::Result<()> {
    let rows = &index.functions;
    let flags: Vec<_> = rows.iter().map(|row| if write { row.effects.unknown_write } else { row.effects.unknown_read }).collect();
    // What a caller imports: a link-mode-fixed row's own flags hold only for a
    // call that does not establish its mode, and such a caller records
    // `link_mode` itself. A call that does imports the mode's coverage.
    let imported: Vec<_> = rows.iter().zip(&flags).map(|(row, &flag)| row.effects_mode.map_or(flag, |mode| {
        if write { mode.unknown_write } else { mode.unknown_read }
    })).collect();
    let mut covered = vec![CauseSet::default(); rows.len()];
    let mut seen = vec![0; rows.len()];
    let mut pending = Vec::new();
    let mut roots = BinaryHeap::with_capacity(TOP + 1);
    let mut root_count = 0;
    for (root, row) in rows.iter().enumerate() {
        let causes = if write { row.unknown_causes.write } else { row.unknown_causes.read };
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
        // A row that returns in one link mode publishes `link_mode` for callers that do not
        // establish it; those record the cause themselves. Where a call establishing the mode
        // still imports unknowns, every cause of the row (a nested `link_mode` too) reaches it.
        let mut inherited = causes;
        if row.effects_mode.is_some_and(|mode| !if write { mode.unknown_write } else { mode.unknown_read }) {
            inherited.remove(UnknownCause::LinkMode);
        }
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
    let direction = if write { "writes" } else { "reads" };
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
