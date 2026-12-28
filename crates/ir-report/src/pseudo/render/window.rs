//! Resolve SDK window/slice requests before projecting the display tree.
use super::*;
use crate::pseudo::{PseudoWindow, cfg::Cfg};

fn owning_site(listing: &PseudoPlan<'_>, mut site: Site) -> Option<(Site, &'static str)> {
    for step in 0..64 {
        match site {
            Site::Term(b) => {
                let n = index(b);
                if n >= listing.terms.len() {
                    return None;
                }
                return match listing.terms[n] {
                    PlanDisposition::FoldedInto(target) => {
                        site = target;
                        continue;
                    }
                    PlanDisposition::Elided(_) => None,
                    PlanDisposition::InlineGuard { .. } => Some((
                        site,
                        if step == 0 {
                            "guard"
                        } else {
                            "folded-into-guard"
                        },
                    )),
                    PlanDisposition::Printed
                    | PlanDisposition::Summarized(_)
                    | PlanDisposition::PreservedFallback => {
                        Some((site, if step == 0 { "direct" } else { "folded" }))
                    }
                };
            }
            Site::Inst(b, i) => {
                let stmt = listing.statements.get(index(b))?.get(i)?;
                match stmt.disposition {
                    PlanDisposition::FoldedInto(target) => site = target,
                    PlanDisposition::InlineGuard { trap_block } => {
                        if let Some(owner) = listing.guards.iter().position(
                            |g| matches!(g, Some((_, trap, _, _)) if trap.block == trap_block),
                        ) {
                            return Some((Site::Term(BlockId(owner as u32)), "guard"));
                        }
                        return None;
                    }
                    PlanDisposition::Elided(_) => return None,
                    PlanDisposition::Printed
                    | PlanDisposition::Summarized(_)
                    | PlanDisposition::PreservedFallback => {
                        let visible_summary = stmt.visible()
                            || (matches!(
                                stmt.disposition,
                                PlanDisposition::Summarized(SummaryKind::RetainedState)
                            ) && listing
                                .retained_summaries
                                .get(index(b))
                                .and_then(Option::as_ref)
                                .is_some_and(|s| {
                                    s.push
                                        .as_ref()
                                        .is_some_and(|p| p.site == site || p.sp_site == site)
                                        || s.writes.iter().any(|&(w, _, _, _)| w == site)
                                }));
                        if !visible_summary {
                            return None;
                        }
                        return Some((site, if step == 0 { "direct" } else { "folded" }));
                    }
                }
            }
        }
    }
    None
}

fn bfs_window_blocks(
    seeds: &[usize],
    radius: Option<usize>,
    limit: Option<usize>,
    allowed: Option<&std::collections::BTreeSet<usize>>,
    body: &Function,
    cfg: &Cfg,
) -> std::collections::BTreeSet<usize> {
    let mut selected = std::collections::BTreeSet::new();
    if let (None, Some(set)) = (radius, allowed) {
        // Without a radius cap, include all retained blocks directly (seeds first)
        // so unrelated intermediate blocks cannot disconnect retained predecessors.
        for &seed in seeds {
            if !set.contains(&seed) {
                continue;
            }
            if limit.is_some_and(|cap| selected.len() >= cap) {
                break;
            }
            selected.insert(seed);
        }
        for &blk in set {
            if limit.is_some_and(|cap| selected.len() >= cap) {
                break;
            }
            selected.insert(blk);
        }
        return selected;
    }
    let mut visited = std::collections::BTreeSet::new();
    let mut queue = std::collections::VecDeque::new();
    for &seed in seeds {
        if limit.is_some_and(|cap| selected.len() >= cap) {
            break;
        }
        if visited.insert(seed) {
            if allowed.is_none_or(|set| set.contains(&seed)) {
                selected.insert(seed);
            }
            queue.push_back((seed, 0usize));
        }
    }
    while let Some((n, dist)) = queue.pop_front() {
        if radius.is_some_and(|r| dist >= r) {
            continue;
        }
        if limit.is_some_and(|cap| selected.len() >= cap) {
            break;
        }
        // Traverse the full CFG even when filtering displayed blocks by `allowed`,
        // so non-retained intermediates do not disconnect retained blocks within radius.
        let succs = body.blocks[n].term.edges().map(|e| index(e.block));
        for next in succs.chain(cfg.pred[n].iter().copied()) {
            if limit.is_some_and(|cap| selected.len() >= cap) {
                break;
            }
            if visited.insert(next) {
                if allowed.is_none_or(|set| set.contains(&next)) {
                    selected.insert(next);
                }
                queue.push_back((next, dist + 1));
            }
        }
    }
    selected
}

fn site_block_idx(site: Site) -> usize {
    match site {
        Site::Inst(b, _) | Site::Term(b) => index(b),
    }
}

fn raw_site_text(listing: &PseudoPlan<'_>, site: Site) -> String {
    match site {
        Site::Inst(b, i) => listing
            .body
            .blocks
            .get(index(b))
            .and_then(|blk| blk.insts.get(i))
            .map_or_else(
                || format!("bb{}:{i}", b.0),
                |inst| display_inst(inst, listing.input.supplements.reg_names).to_string(),
            ),
        Site::Term(b) => listing
            .body
            .blocks
            .get(index(b))
            .map_or_else(|| format!("bb{}:term", b.0), |blk| blk.term.to_string()),
    }
}

pub(super) fn site_label(site: Site) -> String {
    match site {
        Site::Inst(b, i) => format!("bb{}:{i}", b.0),
        Site::Term(b) => format!("bb{}:term", b.0),
    }
}

pub(in crate::pseudo) struct Window {
    pub selection: BTreeSet<BlockId>,
    pub notes: Vec<u8>,
    pub owners: Option<BTreeSet<Site>>,
    pub fallbacks: BTreeMap<usize, Vec<(Site, String)>>,
}

pub(in crate::pseudo) fn select(
    listing: &PseudoPlan<'_>,
    window: &PseudoWindow,
) -> io::Result<Window> {
    let total = listing.body.blocks.len();
    let mut slice_retained_owners: Option<BTreeSet<Site>> = None;
    let mut slice_fallbacks: BTreeMap<usize, Vec<(Site, String)>> = BTreeMap::new();
    let mut slice_omitted_retained = 0usize;
    let mut slice_total_retained = 0usize;
    let mut header_lines: Vec<String> = Vec::new();
    let mut seed_lines: Vec<String> = Vec::new();
    let mut seed_block_omitted = 0usize;
    let mut default_capped = false;
    let shown: BTreeSet<usize> = match window {
        PseudoWindow::Head { limit_blocks } => {
            if *limit_blocks == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "--limit-blocks must be positive",
                ));
            }
            let shown = bfs_window_blocks(
                &[0],
                None,
                Some(*limit_blocks),
                None,
                listing.body,
                &listing.cfg,
            );
            header_lines.push("window: head".to_owned());
            shown
        }
        PseudoWindow::Blocks {
            blocks,
            limit_blocks,
        } => {
            if blocks.is_empty() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "--blocks requires at least one block",
                ));
            }
            for &b in blocks {
                if b >= total {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        format!("block bb{b} is out of range (function has {total} blocks)"),
                    ));
                }
            }
            let shown: BTreeSet<usize> = if let Some(cap) = limit_blocks {
                blocks.iter().copied().take(*cap).collect()
            } else {
                blocks.clone()
            };
            let omitted_req = blocks.len().saturating_sub(shown.len());
            if omitted_req > 0 {
                header_lines.push(format!(
                    "note: showing {} of {} requested block(s) ({omitted_req} omitted by limit_blocks)",
                    shown.len(),
                    blocks.len()
                ));
            }
            shown
        }
        PseudoWindow::AroundPc {
            pc,
            context,
            radius_blocks,
            limit_blocks,
        } => {
            let Some(provenance) = listing.annotations.provenance else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "no PC provenance available for --around-pc",
                ));
            };
            let suffix = context.map_or_else(String::new, |ctx| format!("/ctx{}", ctx.0));
            let mut seed_blocks = BTreeSet::new();
            for (&site, bundle) in provenance {
                let block = site_block_idx(site);
                if block < total
                    && bundle.iter().any(|src| {
                        src.address.pc == *pc
                            && context.is_none_or(|ctx| src.address.context == ctx)
                    })
                {
                    seed_blocks.insert(block);
                }
            }
            let mut fallback_note = None;
            if seed_blocks.is_empty() {
                // Keep exact L1 provenance primary. Only snap when `pc` matches the
                // entry or lies inside a surviving source instruction owned by this
                // function in the requested context — never infer folding from a hull.
                let entry_ctx_ok = context.is_none_or(|ctx| listing.entry.context == ctx);
                let entry_match = entry_ctx_ok && listing.entry.pc == *pc;
                if entry_match && total > 0 {
                    seed_blocks.insert(0);
                    fallback_note = Some(format!(
                        "note: exact PC {pc:#x}{suffix} folded in L1; anchored at entry (bb0)"
                    ));
                } else {
                    let mut best: Option<(u64, usize)> = None;
                    for (&site, bundle) in provenance {
                        let block = site_block_idx(site);
                        if block >= total {
                            continue;
                        }
                        for src in bundle.iter() {
                            if context.is_some_and(|ctx| src.address.context != ctx) {
                                continue;
                            }
                            let src_end = src.address.pc.saturating_add(src.bytes.len() as u64);
                            if *pc >= src.address.pc && *pc < src_end {
                                let cand = (src.address.pc, block);
                                if best.is_none_or(|b| cand < b) {
                                    best = Some(cand);
                                }
                            }
                        }
                    }
                    if let Some((anchor_pc, anchor_blk)) = best {
                        seed_blocks.insert(anchor_blk);
                        fallback_note = Some(format!(
                            "warning: mid-instruction PC {pc:#x}{suffix} lies inside instruction at {anchor_pc:#x} (bb{anchor_blk})"
                        ));
                    } else {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidInput,
                            format!(
                                "no L1 site has PC provenance for {pc:#x}{suffix} in this function"
                            ),
                        ));
                    }
                }
            }
            let seeds: Vec<_> = seed_blocks.iter().copied().collect();
            let shown = bfs_window_blocks(
                &seeds,
                Some(*radius_blocks),
                *limit_blocks,
                None,
                listing.body,
                &listing.cfg,
            );
            seed_block_omitted = seeds.iter().filter(|b| !shown.contains(b)).count();
            header_lines.push(format!(
                "around {pc:#x}{suffix} (radius={radius_blocks} blocks)"
            ));
            if let Some(note) = fallback_note {
                header_lines.push(note);
            }
            shown
        }
        PseudoWindow::Slice {
            direction,
            seed,
            seed_sites,
            retained_sites,
            retained_blocks,
            radius_blocks,
            limit_blocks,
            header_notes,
        } => {
            header_lines.push(format!("Slice ({direction}): seed={seed}"));
            header_lines.push(
                "May-dependence on normal success at the seed, not executable IR or a reachability proof."
                    .to_string(),
            );
            header_lines.extend(header_notes.iter().cloned());
            let mut owners = BTreeSet::new();
            for &site in retained_sites {
                owners.insert(site);
                if let Some((owner, _)) = owning_site(listing, site) {
                    owners.insert(owner);
                }
            }
            let mut seed_blocks = BTreeSet::new();
            for &site in seed_sites {
                let blk = site_block_idx(site);
                if blk < total {
                    seed_blocks.insert(blk);
                }
                match owning_site(listing, site) {
                    Some((owner, how)) => {
                        owners.insert(owner);
                        let owner_blk = site_block_idx(owner);
                        if owner_blk < total {
                            seed_blocks.insert(owner_blk);
                        }
                        if how == "direct" {
                            seed_lines.push(format!(
                                "seed {} -> {} ({how})",
                                site_label(site),
                                site_label(owner)
                            ));
                        } else {
                            seed_lines.push(format!(
                                "seed {} -> {} ({how}; raw L1: {})",
                                site_label(site),
                                site_label(owner),
                                raw_site_text(listing, site)
                            ));
                        }
                    }
                    None => {
                        let text = raw_site_text(listing, site);
                        seed_lines.push(format!(
                            "seed {} -> raw L1 fallback: {text}",
                            site_label(site)
                        ));
                        if blk < total {
                            slice_fallbacks.entry(blk).or_default().push((site, text));
                        }
                    }
                }
            }
            let mut allowed: BTreeSet<usize> = retained_blocks
                .iter()
                .copied()
                .filter(|&b| b < total)
                .collect();
            for &b in &seed_blocks {
                allowed.insert(b);
            }
            slice_total_retained = allowed.len();
            let seeds: Vec<_> = if seed_blocks.is_empty() {
                allowed.iter().copied().collect()
            } else {
                seed_blocks.into_iter().collect()
            };
            default_capped =
                limit_blocks.is_none() && radius_blocks.is_none() && allowed.len() > 24;
            let cap = (*limit_blocks).or_else(|| default_capped.then_some(24));
            let shown = bfs_window_blocks(
                &seeds,
                *radius_blocks,
                cap,
                Some(&allowed),
                listing.body,
                &listing.cfg,
            );
            seed_block_omitted = seeds.iter().filter(|b| !shown.contains(b)).count();
            slice_omitted_retained = allowed.len().saturating_sub(shown.len());
            slice_retained_owners = Some(owners);
            shown
        }
    };
    let omitted = total.saturating_sub(shown.len());
    let out = &mut Vec::new();
    let window_prefix = if let Some(first) = header_lines
        .first()
        .filter(|h| h.starts_with("window: ") || h.starts_with("around "))
    {
        let rest = first.strip_prefix("window: ").unwrap_or(first);
        let p = format!("{rest}; ");
        header_lines.remove(0);
        p
    } else {
        String::new()
    };
    for line in header_lines {
        writeln!(out, "  // {}", note_text(&line))?;
    }
    if slice_retained_owners.is_some() {
        writeln!(
            out,
            "  // Window: {window_prefix}shown {}/{} blocks ({omitted} omitted; {}/{slice_total_retained} retained slice blocks shown, {slice_omitted_retained} retained omitted; window omission, not semantic elision).",
            shown.len(),
            total,
            shown.len()
        )?;
    } else {
        writeln!(
            out,
            "  // Window: {window_prefix}shown {}/{} blocks; omitted {omitted} blocks (window omission, not semantic elision).",
            shown.len(),
            total
        )?;
    }
    if seed_block_omitted > 0 {
        if default_capped {
            writeln!(
                out,
                "  // {seed_block_omitted} matching seed block(s) omitted by default 24-block cap (pass --limit-blocks to adjust)."
            )?;
        } else {
            writeln!(
                out,
                "  // {seed_block_omitted} matching seed block(s) omitted by --limit-blocks."
            )?;
        }
    }
    for line in seed_lines.iter().take(16) {
        writeln!(out, "  // {}", note_text(line))?;
    }
    if seed_lines.len() > 16 {
        writeln!(
            out,
            "  // ... ({} more seed mapping(s) omitted)",
            seed_lines.len() - 16
        )?;
    }
    Ok(Window {
        selection: shown.into_iter().map(|n| BlockId(n as u32)).collect(),
        notes: std::mem::take(out),
        owners: slice_retained_owners,
        fallbacks: slice_fallbacks,
    })
}
