//! Stateless formatting of a completed plan. Only emission-local annotation
//! deduplication lives here; layout, effects and folds are already decided.
use super::{calls, cfg::index, facts::{Def, entry_read, resolve_alias, value}, mechanics::ReturnValue,
    plan::{Dispatch, GuardEdges, MemoryAddress, PlanDisposition, PseudoPlan, Statement, Step, SummaryKind, emitted_operands, expr}, predicate::{Guard, Predicate}};
use ir_core::{ast::*, provenance::{Address, Site}, text::display_inst};
use ir_index::display::Offset;
use std::{borrow::Cow, collections::{BTreeMap, BTreeSet, HashMap, HashSet}, io::{self, Write}};

#[derive(Default)]
pub(super) struct RenderState {
    noted_sites: HashSet<Address>,
    trace_sites: HashSet<Address>,
    statement_sites: HashSet<Address>,
    fp_policies: Vec<(FpPolicy, &'static str)>,
    pc_base: Option<(u64, ContextId)>,
    pc_probe: Option<(u64, ContextId, isize)>,
    uniform_regs: BTreeMap<RegId, Width>,
    compact_widths: bool,
    pub(super) calls: calls::CallInterns,
}

impl RenderState {
    fn for_plan(plan: &PseudoPlan<'_>) -> Self {
        let mut state = Self::default();
        if plan.opts.strict || plan.opts.verbose {
            return state;
        }
        state.uniform_regs = collect_uniform_regs(plan);
        state.compact_widths = true;
        state.fp_policies = collect_fp_policies(plan);
        state.calls = calls::CallInterns::build(plan);
        state
    }

    fn uniform_reg(&self, reg: RegId, width: Width) -> bool {
        self.compact_widths && self.uniform_regs.get(&reg) == Some(&width)
    }

    fn fp_policy_tag(&self, policy: FpPolicy) -> Option<&'static str> {
        self.fp_policies.iter().find(|(p, _)| *p == policy).map(|(_, tag)| *tag)
    }

    fn relative_pc(&self, addr: Address) -> Option<u64> {
        let (base_pc, base_ctx) = self.pc_base?;
        if addr.context != base_ctx {
            return None;
        }
        let delta = addr.pc.checked_sub(base_pc)?;
        (delta <= 0x100_000).then_some(delta)
    }
}

fn arch_reg_width(input: &crate::dossier::Input<'_>, reg: RegId) -> Option<Width> {
    let bank = match input.isa {
        "x86" => &arch_common::registers::x86::BANK,
        "arm" | "thumb" | "gba" => &arch_common::registers::gba::BANK,
        "mips" => &arch_common::registers::mips::BANK,
        _ => return None,
    };
    let expected_name = bank.name(reg)?;
    let actual_name = input.supplements.reg_names?(reg)?;
    (actual_name == expected_name).then(|| bank.width(reg))?
}

fn collect_uniform_regs(plan: &PseudoPlan<'_>) -> BTreeMap<RegId, Width> {
    let mut seen: BTreeMap<RegId, Option<Width>> = BTreeMap::new();
    let mut observe = |reg: RegId, width: Width| {
        if arch_reg_width(plan.input, reg) != Some(width) {
            seen.insert(reg, None);
            return;
        }
        seen.entry(reg)
            .and_modify(|prev| {
                if *prev != Some(width) {
                    *prev = None;
                }
            })
            .or_insert(Some(width));
    };
    for block in &plan.body.blocks {
        for inst in &block.insts {
            if let Op::ReadReg(reg, width) | Op::WriteReg(reg, width) = inst.op {
                observe(reg, width);
            }
        }
    }
    for (&reg, &width) in &plan.entry_params {
        if let Some(width) = width {
            observe(reg, width);
        }
    }
    drop(observe);
    for (&reg, &width) in &plan.entry_params {
        if width.is_none() {
            seen.insert(reg, None);
        }
    }
    seen.into_iter().filter_map(|(r, w)| Some((r, w?))).collect()
}

fn fp_policy_text(policy: FpPolicy) -> String {
    if policy == FpPolicy::default() {
        return "ieee".to_string();
    }
    let toggle = |enabled| if enabled { "on" } else { "off" };
    let nan = match policy.nan {
        NanPolicy::First => "first",
        NanPolicy::FirstNegative => "first_negative",
        NanPolicy::Canonical => "canonical",
    };
    let tininess = match policy.tininess {
        Tininess::Before => "before",
        Tininess::After => "after",
    };
    format!(
        "daz={}, ftz={}, nan={nan}, tininess={tininess}, trap_subnormal={}",
        toggle(policy.daz),
        toggle(policy.ftz),
        toggle(policy.trap_subnormal)
    )
}

fn fp_format_text(format: FpFormat) -> &'static str {
    match format {
        FpFormat::F32 => "f32",
        FpFormat::F64 => "f64",
    }
}

fn format_fp_op(out: &mut impl Write, inst: FpInst, state: &RenderState) -> io::Result<()> {
    let format = fp_format_text(inst.format);
    let signedness = |signed| if signed { "signed" } else { "unsigned" };
    match inst.kind {
        FpKind::Add => write!(out, "fadd[{format}")?,
        FpKind::Sub => write!(out, "fsub[{format}")?,
        FpKind::Mul => write!(out, "fmul[{format}")?,
        FpKind::Div => write!(out, "fdiv[{format}")?,
        FpKind::Sqrt => write!(out, "fsqrt[{format}")?,
        FpKind::Fma => write!(out, "ffma[{format}")?,
        FpKind::Eq => write!(out, "feq[{format}")?,
        FpKind::Lt => write!(out, "flt[{format}")?,
        FpKind::Le => write!(out, "fle[{format}")?,
        FpKind::Unordered => write!(out, "funordered[{format}")?,
        FpKind::ToInt { width, signed } => write!(out, "ftoi[{format}, {}, {width}", signedness(signed))?,
        FpKind::FromInt { width, signed } => write!(out, "itof[{}, {width}, {format}", signedness(signed))?,
        FpKind::Convert(dst) => write!(out, "fconvert[{format}, {}", fp_format_text(dst))?,
    }
    match state.fp_policy_tag(inst.policy) {
        Some("FP0") => {}
        Some(tag) => write!(out, ", {tag}")?,
        None => write!(out, ", {}", fp_policy_text(inst.policy))?,
    }
    write!(out, "]")
}

fn collect_fp_policies(plan: &PseudoPlan<'_>) -> Vec<(FpPolicy, &'static str)> {
    const TAGS: [&str; 8] = ["FP0", "FP1", "FP2", "FP3", "FP4", "FP5", "FP6", "FP7"];
    let mut order: Vec<(FpPolicy, usize)> = Vec::new();
    for (n, stmts) in plan.statements.iter().enumerate() {
        for (i, stmt) in stmts.iter().enumerate() {
            if stmt.verbatim || plan.dead[n][i] {
                continue;
            }
            if !stmt.visible() && !stmt.inst.results.first().is_some_and(|r| plan.folded.contains_key(&r.id)) {
                continue;
            }
            if let Op::Fp(fp) = stmt.inst.op {
                if let Some((_, count)) = order.iter_mut().find(|(p, _)| *p == fp.policy) {
                    *count += 1;
                } else {
                    order.push((fp.policy, 1));
                }
            }
        }
    }
    // Order most frequent first so the dominant policy becomes FP0 (omitted at op sites).
    order.sort_by_key(|a| std::cmp::Reverse(a.1));
    let mut hoisted = Vec::new();
    for (policy, count) in order {
        let Some(&tag) = TAGS.get(hoisted.len()) else { break; };
        let text = fp_policy_text(policy);
        let inline_cost = (text.len() + 2) * count;
        let header_cost = if tag == "FP0" {
            format!("  // {tag} (default on unlabeled fp ops): {text}\n").len()
        } else {
            format!("  // {tag}: {text}\n").len()
        };
        let ref_cost = if tag == "FP0" { 0 } else { (tag.len() + 2) * count };
        if count >= 2 && inline_cost > header_cost + ref_cost {
            hoisted.push((policy, tag));
        }
    }
    hoisted
}

fn choose_pc_base(plan: &PseudoPlan<'_>) -> Option<(u64, ContextId)> {
    if plan.opts.strict || plan.opts.verbose || plan.annotations.provenance.is_none() {
        return None;
    }
    let entry = plan.input.supplements.display_entry(plan.entry);
    let header_cost = format!("; PCs relative to {:#x}, ctx{}", entry.pc, entry.context.0).len();
    let mut probe = RenderState {
        pc_probe: Some((entry.pc, entry.context, 0)),
        ..RenderState::default()
    };
    let mut sink = io::sink();
    let _ = emit_guards(&mut sink, plan, &mut probe);
    let _ = plan.emit_layout(&mut sink, &mut probe);
    let saved = probe.pc_probe.map_or(0, |(_, _, saved)| saved);
    (saved > header_cost as isize).then_some((entry.pc, entry.context))
}

fn has_guard_notes(listing: &PseudoPlan<'_>, n: usize, trap: &Edge, resumes: Option<usize>) -> bool {
    let mut addrs = Vec::new();
    if let Some(prov) = listing.annotations.provenance {
        for site in [Some(Site::Term(BlockId(n as u32))), resumes.map(|i| Site::Inst(trap.block, i)), Some(Site::Term(trap.block))]
            .into_iter()
            .flatten()
        {
            if let Some(bundle) = prov.get(&site) {
                addrs.extend(bundle.iter().map(|s| s.address));
            }
        }
    }
    for addr in addrs {
        if let Some(overlay) = listing.overlay
            && (overlay.site_note(listing.entry, addr).is_some() || overlay.site_note_utf16le(listing.entry, addr).is_some())
        {
            return true;
        }
        if let Some(pres) = listing.annotations.trace {
            let trace = pres.trace;
            if trace.hits_at(addr.into()).is_some()
                || trace.edges_at(addr.into(), listing.entry.into())
                    .any(|(edge, _)| edge.kind != ir_index::trace::EdgeKind::DirectCall)
            {
                return true;
            }
        }
    }
    false
}

pub(super) enum EntryName<'a> {
    Alias(Cow<'a, str>),
    Register(Cow<'static, str>),
}

impl std::fmt::Display for EntryName<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Alias(name) => out.write_str(name),
            Self::Register(name) => write!(out, "entry_{name}"),
        }
    }
}

pub(super) fn function(out: &mut impl Write, listing: &PseudoPlan<'_>) -> io::Result<()> {
    listing.function_name(out)?;
    function_after_name(out, listing)
}

// Leave the editable header separate from the immutable, planned body.
pub(super) fn function_after_name(out: &mut impl Write, listing: &PseudoPlan<'_>) -> io::Result<()> {
    let state = &mut RenderState::for_plan(listing);
    state.pc_base = choose_pc_base(listing);
    let opts = listing.opts;
    listing.header(out, state, listing.elided_flags)?;
    if !opts.strict {
        listing.call_legend_in(out, state)?;
        for &(policy, tag) in &state.fp_policies {
            if tag == "FP0" {
                writeln!(out, "  // {tag} (default on unlabeled fp ops): {}", fp_policy_text(policy))?;
            } else {
                writeln!(out, "  // {tag}: {}", fp_policy_text(policy))?;
            }
        }
    }
    if let Some(proofs) = listing.sat_proofs() {
        let suffix = proofs.authority.suffix();
        for note in &proofs.branches {
            writeln!(out, "  // {}{}", note_text(note), note_text(&suffix))?;
        }
    }
    emit_guards(out, listing, state)?;
    listing.emit_layout(out, state)?;
    listing.elided_site_notes(out, state)?;
    writeln!(out, "}}")
}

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
                    PlanDisposition::InlineGuard { .. } => {
                        Some((site, if step == 0 { "guard" } else { "folded-into-guard" }))
                    }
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
                        if let Some(owner) = listing.guards.iter().position(|g| {
                            matches!(g, Some((_, trap, _, _)) if trap.block == trap_block)
                        }) {
                            return Some((Site::Term(BlockId(owner as u32)), "guard"));
                        }
                        return None;
                    }
                    PlanDisposition::Elided(_) => return None,
                    PlanDisposition::Printed
                    | PlanDisposition::Summarized(_)
                    | PlanDisposition::PreservedFallback => {
                        let visible_summary = stmt.visible()
                            || (matches!(stmt.disposition, PlanDisposition::Summarized(SummaryKind::RetainedState))
                                && listing.retained_summaries.get(index(b)).and_then(Option::as_ref).is_some_and(|s| {
                                    s.push.as_ref().is_some_and(|p| p.site == site || p.sp_site == site)
                                        || s.writes.iter().any(|&(w, _, _, _)| w == site)
                                }));
                        if !visible_summary { return None; }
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
    cfg: &super::cfg::Cfg,
) -> std::collections::BTreeSet<usize> {
    let mut selected = std::collections::BTreeSet::new();
    if let (None, Some(set)) = (radius, allowed) {
        // Without a radius cap, include all retained blocks directly (seeds first)
        // so unrelated intermediate blocks cannot disconnect retained predecessors.
        for &seed in seeds {
            if !set.contains(&seed) { continue; }
            if limit.is_some_and(|cap| selected.len() >= cap) { break; }
            selected.insert(seed);
        }
        for &blk in set {
            if limit.is_some_and(|cap| selected.len() >= cap) { break; }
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

fn site_label(site: Site) -> String {
    match site {
        Site::Inst(b, i) => format!("bb{}:{i}", b.0),
        Site::Term(b) => format!("bb{}:term", b.0),
    }
}

pub(super) fn window(
    out: &mut impl Write,
    listing: &PseudoPlan<'_>,
    window: &super::PseudoWindow,
) -> io::Result<()> {
    use std::collections::BTreeSet;
    let total = listing.body.blocks.len();
    let state = &mut RenderState::for_plan(listing);
    // Keep absolute coordinates inside focused windows so excerpts stay self-contained.
    state.pc_base = None;
    let mut slice_retained_owners: Option<BTreeSet<Site>> = None;
    let mut slice_fallbacks: BTreeMap<usize, Vec<(Site, String)>> = BTreeMap::new();
    let mut slice_omitted_retained = 0usize;
    let mut slice_total_retained = 0usize;
    let mut header_lines: Vec<String> = Vec::new();
    let mut seed_lines: Vec<String> = Vec::new();
    let mut seed_block_omitted = 0usize;
    let mut default_capped = false;
    let shown: BTreeSet<usize> = match window {
        super::PseudoWindow::Head { limit_blocks } => {
            if *limit_blocks == 0 {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "--limit-blocks must be positive"));
            }
            let shown = bfs_window_blocks(&[0], None, Some(*limit_blocks), None, listing.body, &listing.cfg);
            header_lines.push("window: head".to_owned());
            shown
        }
        super::PseudoWindow::Blocks { blocks, limit_blocks } => {
            if blocks.is_empty() {
                return Err(io::Error::new(io::ErrorKind::InvalidInput, "--blocks requires at least one block"));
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
        super::PseudoWindow::AroundPc { pc, context, radius_blocks, limit_blocks } => {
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
                        src.address.pc == *pc && context.is_none_or(|ctx| src.address.context == ctx)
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
                            format!("no L1 site has PC provenance for {pc:#x}{suffix} in this function"),
                        ));
                    }
                }
            }
            let seeds: Vec<_> = seed_blocks.iter().copied().collect();
            let shown = bfs_window_blocks(&seeds, Some(*radius_blocks), *limit_blocks, None, listing.body, &listing.cfg);
            seed_block_omitted = seeds.iter().filter(|b| !shown.contains(b)).count();
            header_lines.push(format!("around {pc:#x}{suffix} (radius={radius_blocks} blocks)"));
            if let Some(note) = fallback_note {
                header_lines.push(note);
            }
            shown
        }
        super::PseudoWindow::Slice {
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
                            seed_lines.push(format!("seed {} -> {} ({how})", site_label(site), site_label(owner)));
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
                        seed_lines.push(format!("seed {} -> raw L1 fallback: {text}", site_label(site)));
                        if blk < total {
                            slice_fallbacks.entry(blk).or_default().push((site, text));
                        }
                    }
                }
            }
            let mut allowed: BTreeSet<usize> = retained_blocks.iter().copied().filter(|&b| b < total).collect();
            for &b in &seed_blocks {
                allowed.insert(b);
            }
            slice_total_retained = allowed.len();
            let seeds: Vec<_> = if seed_blocks.is_empty() {
                allowed.iter().copied().collect()
            } else {
                seed_blocks.into_iter().collect()
            };
            default_capped = limit_blocks.is_none() && radius_blocks.is_none() && allowed.len() > 24;
            let cap = (*limit_blocks).or_else(|| default_capped.then_some(24));
            let shown = bfs_window_blocks(&seeds, *radius_blocks, cap, Some(&allowed), listing.body, &listing.cfg);
            seed_block_omitted = seeds.iter().filter(|b| !shown.contains(b)).count();
            slice_omitted_retained = allowed.len().saturating_sub(shown.len());
            slice_retained_owners = Some(owners);
            shown
        }
    };
    let omitted = total.saturating_sub(shown.len());
    listing.function_name(out)?;
    listing.header(out, state, listing.elided_flags)?;
    if !listing.opts.strict {
        listing.call_legend_in(out, state)?;
        for &(policy, tag) in &state.fp_policies {
            if tag == "FP0" {
                writeln!(out, "  // {tag} (default on unlabeled fp ops): {}", fp_policy_text(policy))?;
            } else {
                writeln!(out, "  // {tag}: {}", fp_policy_text(policy))?;
            }
        }
    }
    if let Some(proofs) = listing.sat_proofs() {
        let suffix = proofs.authority.suffix();
        for note in &proofs.branches {
            writeln!(out, "  // {}{}", note_text(note), note_text(&suffix))?;
        }
    }
    let window_prefix = if let Some(first) = header_lines.first().filter(|h| h.starts_with("window: ") || h.starts_with("around ")) {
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
            writeln!(out, "  // {seed_block_omitted} matching seed block(s) omitted by default 24-block cap (pass --limit-blocks to adjust).")?;
        } else {
            writeln!(out, "  // {seed_block_omitted} matching seed block(s) omitted by --limit-blocks.")?;
        }
    }
    for line in seed_lines.iter().take(16) {
        writeln!(out, "  // {}", note_text(line))?;
    }
    if seed_lines.len() > 16 {
        writeln!(out, "  // ... ({} more seed mapping(s) omitted)", seed_lines.len() - 16)?;
    }

    let mut block_param_owner: HashMap<ValueId, usize> = HashMap::new();
    let mut emitted_defs: HashSet<ValueId> = listing.body.params.iter().map(|p| p.id).collect();
    for (blk_idx, blk) in listing.body.blocks.iter().enumerate() {
        for p in &blk.params {
            block_param_owner.insert(p.id, blk_idx);
            if shown.contains(&blk_idx) {
                emitted_defs.insert(p.id);
            }
        }
        if shown.contains(&blk_idx) {
            for (i, stmt) in listing.statements[blk_idx].iter().enumerate() {
                if !stmt.visible() { continue; }
                let site = Site::Inst(BlockId(blk_idx as u32), i);
                if slice_retained_owners.as_ref().is_some_and(|o| !o.contains(&site)) { continue; }
                for res in &stmt.inst.results {
                    emitted_defs.insert(res.id);
                }
            }
        }
    }
    let mut external_defs: BTreeMap<u32, usize> = BTreeMap::new();
    let mut record_external = |arg: &Operand| {
        let mut stack = vec![resolve_alias(&listing.aliases, arg)];
        let mut seen = HashSet::new();
        while let Some(cur) = stack.pop() {
            let Some(id) = value(cur) else { continue; };
            if !seen.insert(id) { continue; }
            if let Some(def) = listing.values.def(cur) {
                let def_blk = site_block_idx(def.site);
                if listing.folded.contains_key(&id) {
                    for inner in emitted_operands(&listing.addresses, &listing.rewrites, def.site, def.inst) {
                        stack.push(resolve_alias(&listing.aliases, inner));
                    }
                } else if !emitted_defs.contains(&id) {
                    external_defs.entry(id.0).or_insert(def_blk);
                }
            } else if let Some(&def_blk) = block_param_owner.get(&id)
                && !emitted_defs.contains(&id)
            {
                external_defs.entry(id.0).or_insert(def_blk);
            }
        }
    };

    for &n in &shown {
        let omitted_preds: Vec<_> = listing.cfg.pred[n]
            .iter()
            .copied()
            .filter(|p| !shown.contains(p))
            .collect();
        if !omitted_preds.is_empty() {
            write!(out, "  // omitted incoming: ")?;
            for (i, pred) in omitted_preds.iter().take(8).enumerate() {
                if i != 0 { write!(out, ", ")?; }
                write!(out, "bb{pred}")?;
                if let Some(pc) = block_entry_pc(listing.annotations.provenance, *pred) {
                    write!(out, " @ {pc:#x}")?;
                }
            }
            if omitted_preds.len() > 8 {
                write!(out, ", ... ({} total)", omitted_preds.len())?;
            }
            writeln!(out)?;
        }
        listing.label(out, n, 1)?;
        if let Some((Guard::Alignment { bytes, proved: true, .. }, trap, _, resumes)) = listing.guards[n] {
            if listing.repeated.contains(&n) {
                write!(out, "    // proved: {bytes}B alignment by earlier guard")?;
            } else {
                write!(out, "    // proved: {bytes}B stack alignment under {} frame", listing.input.abi_name)?;
            }
            listing.guard_trace(out, state, n, trap, resumes, true)?;
            writeln!(out)?;
        }
        let mut skipped_insts = 0usize;
        for (i, stmt) in listing.statements[n].iter().enumerate() {
            if !stmt.visible() { continue; }
            let site = Site::Inst(BlockId(n as u32), i);
            if let Some(owners) = &slice_retained_owners
                && !owners.contains(&site)
            {
                skipped_insts += 1;
                continue;
            }
            for arg in emitted_operands(&listing.addresses, &listing.rewrites, site, stmt.inst) {
                record_external(arg);
            }
            indent(out, 2)?;
            listing.instruction(out, state, n, i, stmt)?;
            writeln!(out)?;
        }
        if let Some(summary) = listing.retained_summaries.get(n).and_then(Option::as_ref)
            && let Some(owners) = &slice_retained_owners
        {
            if let Some(push) = &summary.push && !owners.contains(&push.site) && !owners.contains(&push.sp_site) {
                skipped_insts += 1;
            }
            for &(site, _, _, _) in &summary.writes {
                if !owners.contains(&site) {
                    skipped_insts += 1;
                }
            }
        }
        if skipped_insts > 0 {
            writeln!(out, "    // {skipped_insts} non-slice statement(s) in bb{n} omitted.")?;
        }
        if let Some(fallbacks) = slice_fallbacks.get(&n) {
            for (site, text) in fallbacks {
                writeln!(out, "    // seed {} raw L1 fallback: {}", site_label(*site), note_text(text))?;
            }
        }
        if let Some(rendered) = listing.rendered.get(n) {
            for arg in rendered {
                record_external(arg);
            }
            if let Some((_, _, go, _)) = listing.guards[n] {
                for arg in listing.edge_args(go) {
                    record_external(arg);
                }
            } else {
                for edge in listing.body.blocks[n].term.edges() {
                    for arg in listing.edge_args(edge) {
                        record_external(arg);
                    }
                }
            }
        } else {
            listing.body.blocks[n].term.visit_operands(|arg| record_external(arg));
        }
        listing.emit_retained_state_filtered(out, state, n, 2, slice_retained_owners.as_ref(), &mut record_external)?;
        listing.term_in(out, state, n, 2, false)?;
        let mut omitted_succs = Vec::new();
        for edge in listing.body.blocks[n].term.edges() {
            let succ = index(edge.block);
            if !shown.contains(&succ) && !omitted_succs.contains(&succ) {
                omitted_succs.push(succ);
            }
        }
        if !omitted_succs.is_empty() {
            write!(out, "    // omitted outgoing: ")?;
            for (i, succ) in omitted_succs.iter().take(8).enumerate() {
                if i != 0 { write!(out, ", ")?; }
                write!(out, "bb{succ}")?;
                if let Some(pc) = block_entry_pc(listing.annotations.provenance, *succ) {
                    write!(out, " @ {pc:#x}")?;
                }
            }
            if omitted_succs.len() > 8 {
                write!(out, ", ... ({} total)", omitted_succs.len())?;
            }
            writeln!(out)?;
        }
    }
    if !external_defs.is_empty() {
        write!(out, "  // external defs: ")?;
        for (i, (&val, &def_blk)) in external_defs.iter().take(24).enumerate() {
            if i != 0 { write!(out, ", ")?; }
            write!(out, "%{val} (bb{def_blk})")?;
        }
        if external_defs.len() > 24 {
            write!(out, ", ... (+{} more)", external_defs.len() - 24)?;
        }
        writeln!(out)?;
    }
    writeln!(out, "}}")
}

fn emit_guards(out: &mut impl Write, listing: &PseudoPlan<'_>, state: &mut RenderState) -> io::Result<()> {
    let input = listing.input;
    let opts = listing.opts;
    let aggregate_guards = !opts.strict && !opts.verbose;
    let mut guard_groups: BTreeMap<u64, (usize, usize)> = BTreeMap::new();
    let mut individual_guards: Vec<(usize, &Edge, Option<usize>, u64)> = Vec::new();
    for (n, &guard) in listing.guards.iter().enumerate() {
        if let Some((Guard::Alignment { bytes, proved: true, .. }, trap, _, resumes)) = guard {
            if aggregate_guards && !has_guard_notes(listing, n, trap, resumes) {
                let entry = guard_groups.entry(bytes).or_insert((0, 0));
                entry.0 += 1;
                if listing.repeated.contains(&n) {
                    entry.1 += 1;
                }
            } else {
                individual_guards.push((n, trap, resumes, bytes));
            }
        }
    }
    for (bytes, (count, repeated)) in guard_groups {
        if count == 1 {
            if let Some((n, &guard)) = listing.guards.iter().enumerate().find(|(n, g)| {
                matches!(g, Some((Guard::Alignment { bytes: b, proved: true, .. }, trap, _, resumes))
                    if *b == bytes && !has_guard_notes(listing, *n, trap, *resumes))
            }) && let Some((_, trap, _, resumes)) = guard
            {
                if listing.repeated.contains(&n) {
                    write!(out, "  // proved: {bytes}B alignment by earlier guard")?;
                } else {
                    write!(out, "  // proved: {bytes}B stack alignment under {} frame", input.abi_name)?;
                }
                listing.guard_trace(out, state, n, trap, resumes, true)?;
                writeln!(out)?;
            }
        } else if repeated == 0 {
            writeln!(
                out,
                "  // {count} alignment guards proved ({bytes} B, {} frame); --verbose for sites.",
                input.abi_name
            )?;
        } else if repeated == count {
            writeln!(
                out,
                "  // {count} alignment guards proved ({bytes} B, by earlier guard); --verbose for sites."
            )?;
        } else {
            let frame_proved = count - repeated;
            writeln!(
                out,
                "  // {count} alignment guards proved ({bytes} B: {frame_proved} {} frame, {repeated} by earlier guard); --verbose for sites.",
                input.abi_name
            )?;
        }
    }
    for (n, trap, resumes, bytes) in individual_guards {
        if listing.repeated.contains(&n) {
            write!(out, "  // proved: {bytes}B alignment by earlier guard")?;
        } else {
            write!(out, "  // proved: {bytes}B stack alignment under {} frame", input.abi_name)?;
        }
        listing.guard_trace(out, state, n, trap, resumes, true)?;
        writeln!(out)?;
    }
    if let Some(model) = listing.status_model && listing.dominated_controls != 0 {
        writeln!(out, "  // {} dominated {} control guard(s) elided; checked bits unchanged.", listing.dominated_controls, model.name)?;
    }
    Ok(())
}

impl<'a> PseudoPlan<'a> {
    fn emit_layout(&self, out: &mut impl Write, state: &mut RenderState) -> io::Result<()> {
        let mut after_else = false;
        for &step in &self.layout {
            match step {
                Step::Block(n, d) => self.block(out, state, n, d)?,
                Step::Label(n, d) => self.label(out, n, d)?,
                Step::Instructions(n, d) => self.instructions(out, state, n, d)?,
                Step::Term(n, d) => self.term(out, state, n, d)?,
                Step::Guard(n, d) => self.render_guard(out, state, n, d, self.guards[n].expect("planned guard"))?,
                Step::Linear { n, depth, .. } | Step::Call(n, depth) => {
                    let term = &self.body.blocks[n].term;
                    let site = Site::Term(BlockId(n as u32));
                    if matches!(term, Term::Call { .. }) {
                        self.emit_retained_state_in(out, state, n, depth)?;
                        indent(out, depth)?;
                        self.call(out, state, n, term)?;
                        self.trace(out, state, site, false)?;
                        self.receipt_notes(out, n)?;
                        writeln!(out)?;
                    }
                    if matches!(step, Step::Linear { bind: true, .. }) {
                        self.bind(out, state, term.edges().next().expect("linear edge"), depth, Some(site))?;
                    }
                }
                Step::Preheader(n, edge) => self.bind(out, state, edge, 2, Some(Site::Term(BlockId(n as u32))))?,
                Step::Bind(edge, d, site) => self.bind(out, state, edge, d, site)?,
                Step::Goto(edge, d, site) => self.goto(out, state, edge, d, site)?,
                Step::Join(n) => writeln!(out, "    goto bb{n};")?,
                Step::If(n, cond, inverted, depth) => {
                    if !after_else { indent(out, depth)?; }
                    write!(out, "if (")?;
                    self.condition(out, state, n, cond, inverted)?;
                    write!(out, ") {{")?;
                    self.trace(out, state, Site::Term(BlockId(n as u32)), false)?;
                    writeln!(out)?;
                }
                Step::ElseIf(d) => { indent(out, d)?; write!(out, "}} else ")?; }
                Step::Else(d) => { indent(out, d)?; writeln!(out, "}} else {{")?; }
                Step::Close(d) => { indent(out, d)?; writeln!(out, "}}")?; }
                Step::Switch(selector, d) => self.switch_header(out, state, selector, d)?,
                Step::Case(n, key, d) => self.case_label(out, state, n, key, d)?,
                Step::Default(d) => { indent(out, d)?; writeln!(out, "default:")?; }
                Step::Break(d) => { indent(out, d)?; writeln!(out, "break;")?; }
                Step::While(n, cond, inverted) => {
                write!(out, "    while (")?;
                self.condition(out, state, n, cond, inverted)?;
                write!(out, ") {{")?;
                self.trace(out, state, Site::Term(BlockId(n as u32)), false)?;
                writeln!(out)?;
                }
                Step::Do => writeln!(out, "    do {{")?,
                Step::Loop => writeln!(out, "    loop {{")?,
                Step::Backedge(d) => { indent(out, d)?; writeln!(out, "continue;")?; }
                Step::LoopTest(n, test, cond, inverted) => {
                    write!(out, "      loop_more_bb{n}: bv1 = ")?;
                    self.condition(out, state, test, cond, inverted)?;
                    write!(out, ";")?;
                    self.trace(out, state, Site::Term(BlockId(test as u32)), false)?;
                    writeln!(out, "\n      if (loop_more_bb{n}) {{")?;
                }
                Step::Continue(n) => writeln!(out, "      }}\n    }} while (loop_more_bb{n});")?,
                Step::DoWhile(test, cond, inverted, _) => {
                    write!(out, "    }} while (")?;
                    self.condition(out, state, test, cond, inverted)?;
                    write!(out, ");")?;
                    self.trace(out, state, Site::Term(BlockId(test as u32)), false)?;
                    writeln!(out)?;
                }
            }
            after_else = matches!(step, Step::ElseIf(_));
        }
        Ok(())
    }

    fn switch_header(&self, out: &mut impl Write, state: &RenderState, (context, target): (Option<&Operand>, &Operand), depth: usize) -> io::Result<()> {
        indent(out, depth)?;
        write!(out, "switch (")?;
        if let Some(context) = context {
            write!(out, "(u{}(", self.values.width(context).bits())?;
            self.operand_in(out, state, context, false)?;
            write!(out, "), ")?;
        }
        write!(out, "u{}(", self.values.width(target).bits())?;
        self.operand_in(out, state, target, false)?;
        if context.is_some() {
            write!(out, ")")?;
        }
        writeln!(out, ")) {{")
    }

    fn case_label(&self, out: &mut impl Write, state: &mut RenderState, block: usize, (context, target): (Option<u64>, u64), depth: usize) -> io::Result<()> {
        indent(out, depth)?;
        if let Some(context) = context {
            write!(out, "case ({context:#x}, {target:#x}): // bb{block}")?;
        } else {
            write!(out, "case {target:#x}: // bb{block}")?;
        }
        self.trace(out, state, Site::Term(BlockId(block as u32)), true)?;
        writeln!(out)
    }

    fn function_name(&self, out: &mut impl Write) -> io::Result<()> {
        write!(out, "fn {}", calls::display_name(self.input, self.overlay, self.entry, !self.opts.strict))
    }

    fn header(&self, out: &mut impl Write, state: &mut RenderState, elided: bool) -> io::Result<()> {
        write!(out, "(")?;
        let open = self.signature.open;
        for (i, param) in self.body.params.iter().enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            write!(out, "{param}")?;
        }
        if !self.opts.strict {
            let mut separator = if self.body.params.is_empty() { "" } else { ", " };
            for &reg in &self.signature.regs {
                write!(out, "{separator}{}: ", self.entry_name(reg))?;
                if let Some(width) = self.entry_params[&reg] { write!(out, "{width}")?; }
                else { write!(out, "?")?; }
                separator = ", ";
            }
            if open { write!(out, "{separator}...")?; }
        }
        write!(out, ")")?;
        if !self.body.returns.is_empty() {
            write!(out, " -> (")?;
            for (i, width) in self.body.returns.iter().enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{width}")?;
            }
            write!(out, ")")?;
        }
        let display_entry = self.input.supplements.display_entry(self.entry);
        write!(
            out,
            " {{ // @{:#x} (ctx {})",
            display_entry.pc, display_entry.context.0
        )?;
        if self.annotations.trace.is_some()
            && !self.annotations.provenance.is_some_and(|p| {
                self.input.functions.get(&self.entry).is_some_and(|body| {
                    p.iter().any(|(site, bundle)| {
                        let in_body = match site {
                            Site::Inst(block, index) => body
                                .blocks
                                .get(block.0 as usize)
                                .is_some_and(|b| *index < b.insts.len()),
                            Site::Term(block) => (block.0 as usize) < body.blocks.len(),
                        };
                        in_body && bundle.iter().any(|s| s.address == self.entry)
                    })
                })
            })
        {
            self.runtime_notes(out, state, self.entry)?;
        }
        if !self.opts.strict {
            write!(out, "; witnessed {} register inputs; {}arity unproved", self.input.abi_name,
                if open { "open entry, " } else { "" })?;
            if self.has_entry_stack() {
                write!(out, "; entry_{} is the immutable entry stack pointer", self.reg(self.input.abi.stack_pointer))?;
            }
            if let Some((base_pc, base_ctx)) = state.pc_base {
                write!(out, "; PCs relative to {base_pc:#x}, ctx{}", base_ctx.0)?;
            }
        }
        writeln!(out)?;
        if let Some(comment) = self.overlay.and_then(|o| o.function_comment(self.entry)) {
            writeln!(out, "  // {}", note_text(comment))?;
        }
        if !self.opts.strict
            && let Some(overlay) = self.overlay
        {
            if let Some((rname, rtype, renum)) = overlay.return_hint(self.entry) {
                let mut parts = Vec::new();
                if let Some(v) = rname { parts.push(format!("name={}", note_text(v))); }
                if let Some(v) = rtype { parts.push(format!("type={}", note_text(v))); }
                if let Some(v) = renum { parts.push(format!("enum={}", note_text(v))); }
                if !parts.is_empty() {
                    writeln!(out, "  // return hint: {} [overlay]", parts.join(" "))?;
                }
            }
            for local in &self.local_notes {
                let (status, reason) = local.status();
                write!(out, "  // local hint: {}; {status}", note_text(&local.hint()))?;
                if let Some(reason) = reason { write!(out, " ({reason:?})")?; }
                writeln!(out)?;
            }
        }
        if self.opts.strict && let Some(signature) = self.signature.capabilities {
            let mut used = self.input.abi.all_arg_registers()
                .filter(|reg| signature.inputs.contains_key(reg)).peekable();
            if used.peek().is_some() {
                write!(out, "  // ABI inputs:")?;
                for reg in used {
                    let name = self.reg(reg);
                    write!(out, " {name}")?;
                    if let Some(alias) = self.param_label(&name, false)
                    {
                        write!(out, "={}", note_text(alias))?;
                    }
                }
                writeln!(out)?;
            }
        }
        if !self.mechanics.implicit_restores.is_empty() {
            write!(out, "  // Prologue saves and exit restores are implicit for:")?;
            for &reg in &self.mechanics.implicit_restores { write!(out, " {}", self.reg(reg))?; }
            writeln!(out)?;
        }
        if let Some(anchor) = self.local_anchor {
            writeln!(out, "  // local_N: entry {}{} + hex byte offset N", self.reg(self.input.abi.stack_pointer), Offset(anchor.into()))?;
        }
        if !self.opts.strict {
            self.render_capabilities(out)?;
            self.compact_notes(out, elided)?;
        }
        let targets = self.effects.get(&self.entry).map(|e| &e.transitive_callees);
        let local;
        let targets = if let Some(set) = targets {
            set
        } else {
            local = self
                .body
                .blocks
                .iter()
                .filter_map(|b| ir_analysis::extract::destination(&b.term))
                .filter(|target| self.input.functions.contains_key(target))
                .collect::<BTreeSet<_>>();
            &local
        };
        if !targets.is_empty() && (self.opts.strict || self.opts.verbose) {
            let limit = if self.opts.verbose {
                targets.len()
            } else {
                self.opts.max_inline_callees
            };
            write!(out, "  // via modeled calls: {}", targets.len())?;
            for (i, &target) in targets.iter().take(limit).enumerate() {
                write!(
                    out,
                    "{}{}",
                    if i == 0 { ": " } else { ", " },
                    calls::display_name(self.input, self.overlay, target, !self.opts.strict)
                )?;
            }
            if targets.len() > limit {
                write!(out, " … ({} more)", targets.len() - limit)?;
            }
            writeln!(out)?;
        }
        Ok(())
    }

    fn render_capabilities(&self, out: &mut impl Write) -> io::Result<()> {
        let Some(signature) = self.signature.capabilities else { return Ok(()); };
        let mut lines = Vec::new();
        let format_node = |node: ir_analysis::Node| -> Option<String> {
            let inferred = self.input.analysis.types.get(node.0)?;
            let has_tag = |tag: ir_analysis::Tag| inferred.tags.contains(&tag);
            let strong_of = |tag: ir_analysis::Tag| {
                inferred.evidence.keys().any(|c| c.tag == tag && c.strength == ir_analysis::Strength::Strong)
            };
            let weak_of = |tag: ir_analysis::Tag| {
                inferred.evidence.keys().any(|c| c.tag == tag && c.strength == ir_analysis::Strength::Weak)
            };
            let has_code = has_tag(ir_analysis::Tag::CodePointer);
            let has_ptr = has_tag(ir_analysis::Tag::Pointer);
            let has_int = has_tag(ir_analysis::Tag::Integer);
            let has_signed = has_tag(ir_analysis::Tag::Signed);
            let has_unsigned = has_tag(ir_analysis::Tag::Unsigned);
            let has_bool = has_tag(ir_analysis::Tag::Boolean);
            let has_f32 = has_tag(ir_analysis::Tag::Float32);
            let has_f64 = has_tag(ir_analysis::Tag::Float64);
            let any_group = |tags: &[ir_analysis::Tag], pred: &dyn Fn(ir_analysis::Tag) -> bool| tags.iter().copied().any(pred);
            let int_tags = [ir_analysis::Tag::Integer, ir_analysis::Tag::Signed, ir_analysis::Tag::Unsigned, ir_analysis::Tag::Boolean];
            let fp_tags = [ir_analysis::Tag::Float32, ir_analysis::Tag::Float64];
            let sign_tags = [ir_analysis::Tag::Signed, ir_analysis::Tag::Unsigned];
            let mut strong_conflicts = Vec::new();
            let mut mixed_conflicts = Vec::new();
            let mut weak_conflicts = Vec::new();
            let mut observed_conflicts = Vec::new();
            let has_evidence = !inferred.evidence.is_empty();
            let mut check_pair = |label: &'static str, a_tags: &[ir_analysis::Tag], b_tags: &[ir_analysis::Tag], a_present: bool, b_present: bool| {
                if !(a_present && b_present) {
                    return;
                }
                if !has_evidence {
                    observed_conflicts.push(label);
                    return;
                }
                let a_strong = any_group(a_tags, &strong_of);
                let b_strong = any_group(b_tags, &strong_of);
                let a_weak = any_group(a_tags, &weak_of);
                let b_weak = any_group(b_tags, &weak_of);
                match (a_strong, b_strong) {
                    (true, true) => strong_conflicts.push(label),
                    (true, false) if b_weak => mixed_conflicts.push(format!("{label}(weak)")),
                    (false, true) if a_weak => mixed_conflicts.push(format!("{label}(strong-rhs)")),
                    (false, false) if a_weak && b_weak => weak_conflicts.push(label),
                    _ => observed_conflicts.push(label),
                }
            };
            let has_any_int = has_int || has_signed || has_unsigned || has_bool;
            let has_any_fp = has_f32 || has_f64;
            check_pair("code_ptr+data_ptr", &[ir_analysis::Tag::CodePointer], &[ir_analysis::Tag::Pointer], has_code, has_ptr);
            check_pair("code_ptr+fp", &[ir_analysis::Tag::CodePointer], &fp_tags, has_code, has_any_fp);
            check_pair("code_ptr+int", &[ir_analysis::Tag::CodePointer], &int_tags, has_code, has_any_int);
            check_pair("data_ptr+fp", &[ir_analysis::Tag::Pointer], &fp_tags, has_ptr, has_any_fp);
            check_pair("data_ptr+int", &[ir_analysis::Tag::Pointer], &int_tags, has_ptr, has_any_int);
            check_pair("int+fp", &int_tags, &fp_tags, has_any_int, has_any_fp);
            check_pair("signed+unsigned", &[ir_analysis::Tag::Signed], &[ir_analysis::Tag::Unsigned], has_signed, has_unsigned);
            check_pair("f32+f64", &[ir_analysis::Tag::Float32], &[ir_analysis::Tag::Float64], has_f32, has_f64);
            check_pair("bool+signedness", &[ir_analysis::Tag::Boolean], &sign_tags, has_bool, has_signed || has_unsigned);
            let fields: Vec<_> = inferred.fields().collect();
            let has_conflict = !strong_conflicts.is_empty()
                || !mixed_conflicts.is_empty()
                || !weak_conflicts.is_empty()
                || !observed_conflicts.is_empty();
            if fields.is_empty() && !has_code && !has_conflict {
                return None;
            }
            let mut parts = Vec::new();
            if has_code { parts.push("callable".to_string()); }
            if has_ptr { parts.push("ptr".to_string()); }
            if !strong_conflicts.is_empty() {
                parts.push(format!("strong_conflict:{}", strong_conflicts.join("|")));
            }
            if !mixed_conflicts.is_empty() {
                parts.push(format!("mixed_evidence:{}", mixed_conflicts.join("|")));
            }
            if !weak_conflicts.is_empty() {
                parts.push(format!("weak_conflict:{}", weak_conflicts.join("|")));
            }
            if !observed_conflicts.is_empty() {
                parts.push(format!("observed_tag_conflict:{}", observed_conflicts.join("|")));
            }
            let direct_self_cycle = fields.iter().any(|(_, targets)| targets.contains(&node));
            for (field, _) in fields.iter().take(6) {
                let dir = match field.access {
                    ir_analysis::AccessKind::Load => "r",
                    ir_analysis::AccessKind::Store => "w",
                };
                let order = if field.big_endian { "(be)" } else { "" };
                parts.push(format!("{}:{dir}:{}{order}", Offset(i128::from(field.offset)), field.width));
            }
            if fields.len() > 6 { parts.push(format!("...+{} fields", fields.len() - 6)); }
            if direct_self_cycle { parts.push("direct self-cycle".to_string()); }
            if !fields.is_empty() || has_ptr { parts.push("...".to_string()); }
            Some(format!("{{{}}}", parts.join(", ")))
        };
        for &reg in &self.signature.regs {
            if let Some(&node) = signature.inputs.get(&reg)
                && let Some(desc) = format_node(node)
            {
                lines.push(format!("{} {desc}", self.entry_name(reg)));
            }
        }
        for (&reg, &node) in &signature.outputs {
            if let Some(desc) = format_node(node) {
                lines.push(format!("ret:{} {desc}", self.reg(reg)));
            }
        }
        if !lines.is_empty() {
            writeln!(
                out,
                "  // capabilities (observed, not must-analysis or nominal types; open ... remainder): {}",
                lines.join("; "),
            )?;
        }
        Ok(())
    }

    fn compact_notes(&self, out: &mut impl Write, elided: bool) -> io::Result<()> {
        let open_abi_call = super::facts::open_call_flag_elisions(self.input) && self.call_args.iter().enumerate().any(|(n, call)| {
            !call.known && !call.observation.retains_state()
                && (matches!(self.body.blocks[n].term, Term::Call { .. }) || self.mechanics.tails[n])
        });
        let live_rewrite = |pred: &dyn Fn(&expr::Rewrite<'_>) -> bool| {
            self.rewrites.iter().any(|(&site, rewrite)| {
                let Site::Inst(b, i) = site else { return false; };
                if self.dead[index(b)][i] { return false; }
                let inst = &self.body.blocks[index(b)].insts[i];
                if let Some(r) = inst.results.first()
                    && self.folded.contains_key(&r.id)
                    && self.sat_proofs().is_some_and(|p| p.constants.contains_key(&r.id))
                {
                    return false;
                }
                pred(rewrite)
            })
        };
        let rounding = live_rewrite(&|rewrite| matches!(rewrite, expr::Rewrite::Rounding(_)));
        let sse_status = live_rewrite(&|rewrite| matches!(rewrite, expr::Rewrite::SseStatus(_) | expr::Rewrite::SseComplete(_)));
        let sse_de = live_rewrite(&|rewrite| matches!(
            rewrite,
            expr::Rewrite::SseStatus(s) | expr::Rewrite::SseComplete(super::status::SseComplete { status: s, .. })
                if !matches!(s.denormal, super::status::SseDenormal::None)
        ));
        let sse_complete = live_rewrite(&|rewrite| matches!(rewrite, expr::Rewrite::SseComplete(_)));
        let denormal_f32 = live_rewrite(&|rewrite| matches!(
            rewrite,
            expr::Rewrite::SseStatus(s) | expr::Rewrite::SseComplete(super::status::SseComplete { status: s, .. })
                if matches!(s.denormal, super::status::SseDenormal::One(FpFormat::F32, _) | super::status::SseDenormal::Two(FpFormat::F32, _, _))
        ));
        let denormal_f64 = live_rewrite(&|rewrite| matches!(
            rewrite,
            expr::Rewrite::SseStatus(s) | expr::Rewrite::SseComplete(super::status::SseComplete { status: s, .. })
                if matches!(s.denormal, super::status::SseDenormal::One(FpFormat::F64, _) | super::status::SseDenormal::Two(FpFormat::F64, _, _))
        ));
        let insert_low8 = live_rewrite(&|rewrite| matches!(rewrite, expr::Rewrite::InsertLow { bits: 8, .. }));
        let insert_low32 = live_rewrite(&|rewrite| matches!(rewrite, expr::Rewrite::InsertLow { bits: 32, .. }));
        let status_note = (self.elided_status.elided > 0 || self.opts.verbose && self.elided_status.retained > 0).then(|| {
            if self.input.isa == "mips" {
                format!(
                    "$fcsr sticky writes: {} elided, {} retained; enables, traps and rounding kept.",
                    self.elided_status.elided, self.elided_status.retained
                )
            } else {
                format!(
                    "MXCSR sticky writes: {} elided, {} retained; control checks and rounding kept (opaque ABI calls do not observe incoming status).",
                    self.elided_status.elided, self.elided_status.retained
                )
            }
        });
        let fields = !self.opts.verbose && self.addresses.iter().any(|(&site, address)| {
            let (Site::Inst(b, i), &MemoryAddress::Field(..)) = (site, address) else { return false; };
            let n = index(b);
            let block = &self.body.blocks[n];
            if self.visible(n, i, &block.insts[i]) {
                return self.overlay.is_none() || self.accesses[&site].field.as_ref().is_some_and(|field| field.inferred());
            }
            // A folded single-level call still spells field_N; a vtable
            // dispatch instead spells its two offsets as vtable_N/slot_N.
            block.insts[i].results.first().is_some_and(|r| self.folded.contains_key(&r.id)
                && self.uses.get(&r.id) == Some(&(Site::Term(b), 1)))
                && self.dispatches.get(&n).is_some_and(|d| d.field.as_ref().is_some_and(|field| field.inferred()))
        });
        let retained_push = self.retained_summaries.iter().any(|s| s.as_ref().is_some_and(|s| s.push.is_some()));
        let retained_commit = self.retained_summaries.iter().any(|s| s.as_ref().is_some_and(|s| !s.writes.is_empty()));
        let notes = [
            fields.then_some("field_N: inferred hex byte offset N (mN = -N)."),
            elided.then_some("ABI-dead flags elided (assumes ABI-conforming callers)."),
            open_abi_call.then_some("The standard ABI does not pass arithmetic flags as arguments to suspected open calls."),
            status_note.as_deref(),
            self.rewrites.values().any(|r| matches!(r, expr::Rewrite::FpStatus(_))).then_some(
                "fp_complete($fcsr): replace Cause[17:12] with zext6(flags); only if !trap, OR flags into [6:2] and set C[23] if supplied. Other bits unchanged."),
            sse_status.then_some(if sse_de {
                "sse_status(f[, de=d]):bv6 = concat(f[0..3], d & (f[4:3]==0), f[4]); default de=0."
            } else {
                "sse_status(f):bv6 = concat(f[0..3], 0:bv1, f[4])."
            }),
            sse_complete.then_some("sse_complete(m, f[, de=d]):bv32 = m | zext32(sse_status(f[, de=d]))."),
            denormal_f32.then_some("denormal_f32(a[, b]): subnormal source(s) without NaN operand."),
            denormal_f64.then_some("denormal_f64(a[, b]): subnormal source(s) without NaN operand."),
            insert_low8.then_some("insert_low8(x:bv64, v:bv8):bv64 = concat(x[63:8], v)."),
            insert_low32.then_some("insert_low32(x:bv128, v:bv32):bv128 = concat(x[127:32], v)."),
            retained_push.then_some("push_returnN.le(ret): *(bvN*)(sp - N/8) = ret; sp -= N/8 (retained before transfer)."),
            retained_commit.then_some("commit { ... }: ordered pre-call register writes retained before transfer."),
            self.folded_call_reads.then_some("Redundant call-result captures use the unchanged register in their continuation."),
            rounding.then_some("rm(x):bv3 = concat(0:bv1, x[13] ^ x[14], x[14]); x[14:13] 00/01/10/11 -> 000/010/011/001."),
        ];
        let mut notes = notes.into_iter().flatten();
        if let Some(first) = notes.next() {
            write!(out, "  // {first}")?;
            for note in notes { write!(out, " {note}")?; }
            writeln!(out)?;
        }
        Ok(())
    }

    fn block(&self, out: &mut impl Write, state: &mut RenderState, n: usize, depth: usize) -> io::Result<()> {
        self.label(out, n, depth)?;
        self.instructions(out, state, n, depth + 1)
    }

    fn label(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        indent(out, depth)?;
        write!(out, "bb{n}")?;
        let mut params = self.body.blocks[n].params.iter()
            .filter(|p| self.opts.strict || self.live_params.contains(&p.id)).peekable();
        if params.peek().is_some() {
            write!(out, "(")?;
            for (i, param) in params.enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{param}")?;
            }
            write!(out, ")")?;
        }
        writeln!(out, ":")
    }

    fn instructions(&self, out: &mut impl Write, state: &mut RenderState, n: usize, depth: usize) -> io::Result<()> {
        for (i, stmt) in self.statements[n].iter().enumerate() {
            if !stmt.visible() { continue; }
            indent(out, depth)?;
            self.instruction(out, state, n, i, stmt)?;
            writeln!(out)?;
        }
        Ok(())
    }

    fn instruction(&self, out: &mut impl Write, state: &mut RenderState, n: usize, i: usize, stmt: &Statement<'_>) -> io::Result<()> {
        let inst = stmt.inst;
        let site = Site::Inst(BlockId(n as u32), i);
        if stmt.verbatim {
            write!(
                out,
                "{};",
                display_inst(inst, self.input.supplements.reg_names)
            )?;
        } else {
            for (r_idx, result) in inst.results[..stmt.result_count].iter().enumerate() {
                if r_idx != 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{result}")?;
            }
            if !inst.results.is_empty() {
                write!(out, " = ")?;
            }
            self.expression_in(out, state, inst, Some(site))?;
            write!(out, ";")?;
        }
        self.trace(out, state, site, false)?;
        Ok(())
    }

    pub fn operand(&self, out: &mut impl Write, arg: &Operand, address: bool) -> io::Result<()> {
        self.operand_in(out, &RenderState::default(), arg, address)
    }

    pub(super) fn operand_in(&self, out: &mut impl Write, state: &RenderState, arg: &Operand, address: bool) -> io::Result<()> {
        let arg = resolve_alias(&self.aliases, arg);
        match arg {
            Operand::Imm(bits) => self.literal(out, bits, address),
            Operand::Value(id) => {
                if let Some(proofs) = self.sat_proofs() && let Some(bits) = proofs.constants.get(id) {
                    self.literal(out, bits, address)?;
                    let suffix = proofs.authority.suffix();
                    return write!(out, " /* proved by sat-smt{} */", note_text(&suffix));
                }
                if self.folded.contains_key(id) {
                    let def = self.values.def(arg).expect("a folded SSA definition");
                    if let Op::Const(bits) = &def.inst.op { self.literal(out, bits, address) }
                    else { self.expression_in(out, state, def.inst, Some(def.site)) }
                } else {
                    write!(out, "%{}", id.0)
                }
            }
        }
    }

    fn literal_bare(&self, out: &mut impl Write, bits: &Bits, address: bool) -> io::Result<()> {
        if bits.width().bits() <= 64 {
            let addr = bits.low_u64();
            if !self.opts.strict
                && (address
                    || self.has_address_label(addr)
                    || self
                        .overlay
                        .is_some_and(|o| o.image_preview(addr).is_some()))
            {
                self.address(out, addr)?;
            } else {
                write!(out, "{addr:#x}")?;
            }
        } else if let Some(num) = bits.as_biguint() {
            write!(out, "0x{num:x}")?;
        }
        Ok(())
    }

    pub(super) fn note_operand(&self, out: &mut impl Write, arg: &Operand) -> io::Result<()> {
        let arg = resolve_alias(&self.aliases, arg);
        if let Operand::Value(id) = arg && let Some(proofs) = self.sat_proofs()
            && let Some(bits) = proofs.constants.get(id)
        {
            let suffix = proofs.authority.suffix();
            return write!(out, "{bits}:{} (proved by sat-smt{})", bits.width(), note_text(&suffix));
        }
        if value(arg).is_some_and(|id| self.folded.contains_key(&id)) {
            let mut rendered = Vec::new();
            self.operand(&mut rendered, arg, false)?;
            let text = std::str::from_utf8(&rendered).map_err(io::Error::other)?;
            // Folded expressions can carry field, label or proof annotations.
            // Keep the expression, but render those delimiters as brackets.
            for (i, section) in text.split("/*").enumerate() {
                if i != 0 { out.write_all(b"[")?; }
                for (j, part) in section.split("*/").enumerate() {
                    if j != 0 { out.write_all(b"]")?; }
                    out.write_all(part.as_bytes())?;
                }
            }
            return Ok(());
        }
        self.exact_value(out, arg)
    }

    fn literal(&self, out: &mut impl Write, bits: &Bits, address: bool) -> io::Result<()> {
        if bits.width().bits() <= 64 {
            let addr = bits.low_u64();
            if !self.opts.strict
                && (address
                    || self.has_address_label(addr)
                    || self
                        .overlay
                        .is_some_and(|o| o.image_preview(addr).is_some()))
            {
                self.address(out, addr)?;
            } else {
                write!(out, "{addr:#x}")?;
            }
        } else if let Some(num) = bits.as_biguint() {
            write!(out, "0x{num:x}")?;
        }
        write!(out, ":{}", bits.width())
    }

    pub fn has_address_label(&self, addr: u64) -> bool {
        self.overlay.is_some_and(|o| o.global_name(addr).is_some())
            || self.readonly_string(addr).is_some()
    }

    pub fn address(&self, out: &mut impl Write, addr: u64) -> io::Result<()> {
        if let Some(name) = self.overlay.and_then(|o| o.global_name(addr)) {
            write!(out, "{} /* {addr:#x} */", identifier(name))?;
        } else {
            write!(out, "{addr:#x}")?;
        }
        if let Some(preview) = self.overlay.and_then(|o| o.image_preview(addr)) {
            write!(out, " /* .rdata: {:?} */", note_text(&preview))?;
        } else if let Some(string) = self.readonly_string(addr) {
            // Input's readonly spans do not retain section names.
            write!(out, " /* readonly: {:?} */", note_text(string))?;
        }
        Ok(())
    }

    fn readonly_string(&self, addr: u64) -> Option<&str> {
        if self.input.discovery.admitted_windows(self.entry).iter().any(|&(start, last)| {
            addr >= start.pc && addr <= last
        }) || self.input.functions.contains_key(&Address { context: self.entry.context, pc: addr }) {
            return None;
        }
        let ranges = self.image.ranges();
        let (base, bytes) = ranges[ranges
            .partition_point(|&(base, _)| base <= addr)
            .checked_sub(1)?];
        let tail = bytes.get(usize::try_from(addr - base).ok()?..)?;
        ir_passes::bytes::decode_utf8_cstr_borrowed(tail, 3, 80)
    }

    fn expression_in(&self, out: &mut impl Write, state: &RenderState, inst: &Inst, site: Option<Site>) -> io::Result<()> {
        if let Some(rewrite) = site.and_then(|site| self.rewrites.get(&site)) {
            return match rewrite {
                expr::Rewrite::Multiply(base, factor) => {
                    let width = factor.width();
                    write!(out, "(")?;
                    self.operand_in(out, state, base, false)?;
                    if let Some(wide) = factor.as_biguint() {
                        write!(out, " * 0x{wide:x}:{width})")
                    } else {
                        write!(out, " * {:#x}:{width})", factor.low_u64())
                    }
                }
                expr::Rewrite::BorrowMask { condition, nonzero } => {
                    let width = inst.results[0].width;
                    write!(out, "select<{width}>(")?;
                    self.operand_in(out, state, condition, false)?;
                    if *nonzero { write!(out, " != 0")?; }
                    write!(out, ", ")?;
                    self.literal(out, &Bits::low_ones(width, width.bits()), false)?;
                    write!(out, ", 0x0:{width})")
                }
                expr::Rewrite::SignedZero(x, op) => {
                    write!(out, "(s{}(", self.values.width(x).bits())?;
                    self.operand_in(out, state, x, false)?;
                    write!(out, ") {op} 0)")
                }
                expr::Rewrite::Extend { base, bits, signed } => {
                    let sign = if *signed { 's' } else { 'z' };
                    write!(out, "{sign}ext{}(trunc{bits}(", self.values.width(base).bits())?;
                    self.operand_in(out, state, base, false)?;
                    write!(out, "))")
                }
                expr::Rewrite::Offset { base, sext, delta } => {
                    write!(out, "(")?;
                    self.literal(out, delta, false)?;
                    write!(out, " + ")?;
                    if *sext { write!(out, "sext{}(", delta.width().bits())?; }
                    self.operand_in(out, state, base, false)?;
                    if *sext { write!(out, ")")?; }
                    write!(out, ")")
                }
                expr::Rewrite::Literal(bits) => self.literal(out, bits, false),
                expr::Rewrite::EntryStack(offset) => self.entry_stack_in(out, state, *offset),
                expr::Rewrite::FpStatus(update) => {
                    write!(out, "fp_complete(")?;
                    self.operand_in(out, state, update.base, false)?;
                    write!(out, ", flags=")?;
                    self.operand_in(out, state, update.flags, false)?;
                    write!(out, ", trap=")?;
                    self.operand_in(out, state, update.trap, false)?;
                    if let Some(condition) = update.condition {
                        write!(out, ", C=")?;
                        self.operand_in(out, state, condition, false)?;
                    }
                    write!(out, ")")
                }
                expr::Rewrite::Rounding(capture) => {
                    write!(out, "rm(")?;
                    self.operand_in(out, state, capture, false)?;
                    write!(out, ")")
                }
                expr::Rewrite::SseStatus(status) => self.sse_status_in(out, state, status),
                expr::Rewrite::SseComplete(complete) => {
                    write!(out, "sse_complete(")?;
                    self.operand_in(out, state, complete.base, false)?;
                    write!(out, ", ")?;
                    self.sse_status_args_in(out, state, &complete.status)?;
                    write!(out, ")")
                }
                expr::Rewrite::InsertLow { base, value, bits } => {
                    write!(out, "insert_low{bits}(")?;
                    self.operand_in(out, state, base, false)?;
                    write!(out, ", ")?;
                    self.operand_in(out, state, value, false)?;
                    write!(out, ")")
                }
            };
        }
        let args = inst.args.as_slice();
        match (&inst.op, args) {
            (Op::Const(bits), []) => {
                if state.compact_widths && inst.results.len() == 1 && inst.results[0].width == bits.width() {
                    return self.literal_bare(out, bits, false);
                }
                return self.literal(out, bits, false);
            }
            (Op::ReadReg(reg, width), []) => {
                if let Some(offset) = inst.results.first().and_then(|b| self.stack_reads.get(&b.id)) {
                    return self.entry_stack_in(out, state, *offset);
                }
                if let Some(site) = site && !self.opts.strict && let Some(origin) = self.param_origin(inst, site) {
                    if state.uniform_reg(origin, *width) {
                        return write!(out, "{}", self.entry_name(origin));
                    }
                    return write!(out, "{}:{width}", self.entry_name(origin));
                }
                let name = self.reg(*reg);
                if inst.results.first().is_some_and(|b| self.folded.contains_key(&b.id)) {
                    if state.uniform_reg(*reg, *width) {
                        return write!(out, "{name}");
                    }
                    return write!(out, "{name}:{width}");
                }
                write!(out, "read_reg<{width}>({name})")?;
                if self.input.abi.is_arg_register(*reg)
                    && let Some(site) = site
                    && let Some(alias) = self.param_label(&name, false)
                    && entry_read(self.input, self.body, &self.cfg, site, *reg)
                {
                    write!(out, " /* {} */", note_text(alias))?;
                }
                return Ok(());
            }
            (Op::WriteReg(reg, width), [arg]) => {
                if state.uniform_reg(*reg, *width) {
                    write!(out, "{} = ", self.reg(*reg))?;
                    let arg = resolve_alias(&self.aliases, arg);
                    let sat_const = self.sat_proofs()
                        .is_some_and(|p| value(arg).is_some_and(|id| p.constants.contains_key(&id)));
                    if !sat_const && let Operand::Imm(bits) = arg && bits.width() == *width {
                        return self.literal_bare(out, bits, false);
                    }
                    if !sat_const
                        && let Some(def) = self.values.def(arg)
                        && self.folded.contains_key(&value(arg).expect("def implies value"))
                        && let Op::Const(bits) = &def.inst.op
                        && bits.width() == *width
                    {
                        return self.literal_bare(out, bits, false);
                    }
                    return self.operand_in(out, state, arg, false);
                }
                write!(out, "{}:{width} = ", self.reg(*reg))?;
                return self.operand_in(out, state, arg, false);
            }
            (Op::ReadMem(_), [_]) => return self.memory_in(out, state, site, false),
            (Op::WriteMem(_), [_, data]) => {
                self.memory_in(out, state, site, true)?;
                write!(out, " = ")?;
                return self.operand_in(out, state, data, false);
            }
            (Op::Binary(op), [a, b]) => return self.binary_in(out, state, *op, a, b),
            (Op::Unary(op), [_]) => write!(out, "{}<{}>", op.name(), inst.results[0].width)?,
            (Op::Adc | Op::Sbb, [a, b, _]) if self.simple_carry(inst) => {
                return self.binary_in(out, state, if inst.op == Op::Adc { Binary::Add } else { Binary::Sub }, a, b);
            }
            (Op::Adc, _) => write!(out, "adc<{}>", inst.results[0].width)?,
            (Op::Sbb, _) => write!(out, "sbb<{}>", inst.results[0].width)?,
            (Op::Select, _) => write!(out, "select<{}>", inst.results[0].width)?,
            (Op::Extract { lo, width }, _) => write!(out, "extract<{lo}, {width}>")?,
            (Op::Concat, _) => write!(out, "concat<{}>", inst.results[0].width)?,
            (Op::ZExt(w), _) => write!(out, "zext{}", w.bits())?,
            (Op::SExt(w), _) => write!(out, "sext{}", w.bits())?,
            (Op::Trunc(w), _) => write!(out, "trunc{}", w.bits())?,
            (Op::LaneMap { lane, op }, _) => write!(out, "lane_map<{lane}, {}>", op.name())?,
            (Op::ByteSelect, _) => write!(out, "byte_select<{}>", inst.results[0].width)?,
            (Op::Fp(fp), _) if !self.opts.strict => format_fp_op(out, *fp, state)?,
            (Op::Fp(_) | Op::Observe(_), _) => {
                let op = Inst { op: inst.op.clone(), args: Vec::new(), results: Vec::new() };
                write!(out, "{op}")?;
            }
            (Op::ReadInput(id, w), _) => write!(out, "read_input[{id}, {w}]")?,
            (Op::Havoc(w), _) => write!(out, "havoc<{w}>")?,
            (Op::Trap(reason), _) => write!(out, "trap[{reason}]")?,
            (Op::Barrier(reason), _) => write!(out, "barrier[{reason}]")?,
            (Op::DeviceRead(id, w), _) => write!(out, "device_read[{id}, {w}]")?,
            (Op::DeviceWrite(id, w), _) => write!(out, "device_write[{id}, {w}]")?,
            _ => unreachable!("verified L1 instruction"),
        }
        self.operands_in(out, state, args)
    }

    fn binary_in(&self, out: &mut impl Write, state: &RenderState, op: Binary, a: &Operand, b: &Operand) -> io::Result<()> {
        let operator = match op {
            Binary::Add => "+",
            Binary::Sub => "-",
            Binary::Mul => "*",
            Binary::And => "&",
            Binary::Or => "|",
            Binary::Xor => "^",
            Binary::Eq => "==",
            Binary::Ne => "!=",
            Binary::ULt | Binary::SLt => "<",
            Binary::ULe | Binary::SLe => "<=",
            Binary::Shl if !self.opts.strict => "<<",
            Binary::LShr if !self.opts.strict => ">>",
            Binary::AShr if !self.opts.strict => ">>s",
            Binary::UDiv
            | Binary::SDiv
            | Binary::URem
            | Binary::SRem
            | Binary::Shl
            | Binary::LShr
            | Binary::AShr
            | Binary::Rol
            | Binary::Ror => {
                return write!(out, "{}<{}>(", op.name(), self.values.width(a))
                    .and_then(|()| self.operand_in(out, state, a, false))
                    .and_then(|()| write!(out, ", "))
                    .and_then(|()| self.operand_in(out, state, b, false))
                    .and_then(|()| write!(out, ")"));
            }
        };
        let width = self.values.width(a);
        if op == Binary::Add && !self.opts.strict {
            for (base, addend) in [(a, b), (b, a)] {
                let addend = resolve_alias(&self.aliases, addend);
                if let Some(bits) = self.values.bits(addend) && let Some(magnitude) = negative_addend(bits) {
                    write!(out, "(")?;
                    self.operand_in(out, state, base, false)?;
                    if let Some(wide) = magnitude.as_biguint() {
                        return write!(out, " - 0x{wide:x}:{width})");
                    }
                    // A typed entry pointer fixes the modular width of a
                    // displacement. Do not elide the type on an arbitrary SSA sum.
                    if matches!(width, Width::B32 | Width::B64) && magnitude.low_u64() <= u16::MAX.into()
                        && self.entry_param(base).is_some()
                    {
                        return write!(out, " - {:#x})", magnitude.low_u64());
                    }
                    return write!(out, " - {:#x}:{width})", magnitude.low_u64());
                }
            }
        }
        if op.is_comparison() {
            if !self.opts.strict && matches!(op, Binary::Eq | Binary::Ne) && width == self.values.width(b) {
                write!(out, "(")?;
                self.equality_in(out, state, a, operator, b)?;
                write!(out, ")")?;
                self.maybe_enum_comment(out, a, b)?;
                return Ok(());
            }
            let ty = if matches!(op, Binary::SLt | Binary::SLe) {
                's'
            } else {
                'u'
            };
            write!(out, "({ty}{}(", width.bits())?;
            self.operand_in(out, state, a, false)?;
            write!(out, ") {operator} {ty}{}(", width.bits())?;
            self.operand_in(out, state, b, false)?;
            write!(out, "))")?;
            self.maybe_enum_comment(out, a, b)?;
            return Ok(());
        }
        if self.opts.strict || self.values.width(b) != width { write!(out, "{width}")?; }
        write!(out, "(")?;
        self.operand_in(out, state, a, false)?;
        write!(out, " {operator} ")?;
        self.operand_in(out, state, b, false)?;
        write!(out, ")")?;
        if matches!(op, Binary::And | Binary::Or | Binary::Xor) {
            self.maybe_enum_comment(out, a, b)?;
        }
        Ok(())
    }

    fn maybe_return_enum_comment(&self, out: &mut impl Write, arg: &Operand) -> io::Result<()> {
        if self.opts.strict {
            return Ok(());
        }
        let Some(overlay) = self.overlay else {
            return Ok(());
        };
        let Some((_, _, Some(enum_ref))) = overlay.return_hint(self.entry) else {
            return Ok(());
        };
        let arg = resolve_alias(&self.aliases, arg);
        if let Some(bits) = self.values.bits(arg)
            && bits.width().bits() <= 64
            && let Some(formatted) = overlay.enum_hint_named(enum_ref, bits.low_u64(), bits.width().bits())
        {
            write!(out, " /* {} (overlay: {}) */", note_text(&formatted), note_text(enum_ref))?;
        }
        Ok(())
    }

    fn maybe_enum_comment(&self, out: &mut impl Write, a: &Operand, b: &Operand) -> io::Result<()> {
        if self.opts.strict {
            return Ok(());
        }
        let Some(overlay) = self.overlay else {
            return Ok(());
        };
        for arg in [b, a] {
            let arg = resolve_alias(&self.aliases, arg);
            if let Some(bits) = self.values.bits(arg)
                && bits.width().bits() <= 64
            {
                let val = bits.low_u64();
                // Never annotate address/pointer constants as enum values.
                if self.has_address_label(val) || overlay.image_preview(val).is_some() {
                    continue;
                }
                if let Some((enum_name, formatted)) = overlay.enum_hint(val, bits.width().bits()) {
                    write!(out, " /* {} (overlay: {}) */", note_text(&formatted), note_text(&enum_name))?;
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    fn equality_in(&self, out: &mut impl Write, state: &RenderState, lhs: &Operand, op: &str, rhs: &Operand) -> io::Result<()> {
        for (i, (arg, other)) in [(lhs, rhs), (rhs, lhs)].into_iter().enumerate() {
            if i != 0 { write!(out, " {op} ")?; }
            if self.values.small(arg) == Some(0) && self.values.bits(other).is_none()
                && !self.has_address_label(0) && self.overlay.is_none_or(|o| o.image_preview(0).is_none())
                && !value(arg).is_some_and(|id| self.sat_proofs().is_some_and(|p| p.constants.contains_key(&id)))
            {
                write!(out, "0")?;
            } else {
                self.operand_in(out, state, arg, false)?;
            }
        }
        Ok(())
    }

    fn memory_in(
        &self,
        out: &mut impl Write,
        state: &RenderState,
        site: Option<Site>,
        store: bool,
    ) -> io::Result<()> {
        let view = &self.accesses[&site.expect("planned memory access")];
        let addr = view.address;
        let Access {
            width,
            endian,
            align,
        } = view.access;
        if let Some(MemoryAddress::Local(offset)) = site.and_then(|site| self.addresses.get(&site)) {
            if store { write!(out, "{width} ")?; }
            if let Some(name) = self.resolved_locals.get(offset) {
                write!(out, "{name}")?;
            } else {
                let displacement = offset.abs_diff(self.local_anchor.expect("known local anchor"));
                write!(out, "local_{displacement:x}")?;
            }
        } else if let Some(&MemoryAddress::Stack(offset)) = site.and_then(|site| self.addresses.get(&site)) {
            if store { write!(out, "*({width}*)")?; }
            else { write!(out, "*")?; }
            if offset == 0 { write!(out, "(")?; }
            self.entry_stack_in(out, state, offset)?;
            if offset == 0 { write!(out, ")")?; }
        } else if let Some(&MemoryAddress::Field(base, offset)) = site.and_then(|site| self.addresses.get(&site)) {
            let field = view.field.as_ref().expect("planned field spelling");
            if let Some(alts) = &field.alternatives {
                write!(out, "*({width}*)(")?;
                self.object_in(out, state, base)?;
                if offset != 0 {
                    write!(out, " {} {:#x}", if offset < 0 { "-" } else { "+" }, offset.unsigned_abs())?;
                }
                write!(out, ") /* {}:{width} ({}): {}; base=", Offset(offset.into()), field.evidence, note_text(alts))?;
                self.exact_value(out, base)?;
                write!(out, " */")?;
            } else {
                let compact = !self.opts.verbose && field.inferred();
                if compact && store { write!(out, "{width} ")?; }
                self.object_in(out, state, base)?;
                write!(out, "->{}", identifier(&field.name))?;
                if !compact {
                    write!(out, " /* {}:{width} ({})", Offset(offset.into()), field.evidence)?;
                    if let Some(ty) = field.ty {
                        write!(out, " ({})", note_text(ty))?;
                    }
                    write!(out, "; base=")?;
                    self.exact_value(out, base)?;
                    write!(out, " */")?;
                }
            }
        } else if !self.opts.strict && store && width == self.input.abi.pointer_width
            && let Some(reg) = self.entry_param(addr)
        {
            // Same width spelling as a local store. The entry parameter is
            // already typed; retain the access width, endianness and alignment.
            write!(out, "{width} *{}", self.entry_name(reg))?;
        } else if !self.opts.strict && !store {
            write!(out, "*")?;
            if self.entry_param(addr).is_some() {
                self.object_in(out, state, addr)?;
            } else if value(addr).is_some_and(|id| !self.folded.contains_key(&id)) {
                self.operand_in(out, state, addr, true)?;
            } else {
                write!(out, "(")?;
                self.operand_in(out, state, addr, true)?;
                write!(out, ")")?;
            }
        } else {
            write!(out, "*({width}*)(")?;
            self.operand_in(out, state, addr, true)?;
            write!(out, ")")?;
        }
        if endian == Endian::Big || align != 1 {
            write!(
                out,
                " /* {} align={align} */",
                if endian == Endian::Big { "be" } else { "le" }
            )?;
        }
        if !self.opts.strict && let Some(strided) = view.strided {
            use ir_analysis::stride::{AddressArithmetic, IndexKind};
            write!(out, " /* byte-stride: ")?;
            match strided.arithmetic {
                AddressArithmetic::Native => {
                    write!(out, "base{}{:+}*", Offset(i128::from(strided.offset)), strided.stride)?;
                }
                AddressArithmetic::SignExtended { word, .. } => {
                    write!(out, "sext_{word}(low_{word}(base){}{:+}*", Offset(i128::from(strided.offset)), strided.stride)?;
                }
            }
            let fmt_val = |id: ir_core::ast::ValueId| -> io::Result<String> {
                let mut buf = Vec::new();
                let arg = Operand::Value(id);
                if self.folded.contains_key(&id) || self.aliases.contains_key(&id) {
                    self.operand(&mut buf, &arg, false)?;
                } else {
                    write!(buf, "%{}", id.0)?;
                }
                let text = String::from_utf8(buf).map_err(io::Error::other)?;
                Ok(text.replace("/*", "/ *").replace("*/", "* /"))
            };
            match strided.index_kind {
                IndexKind::Value => write!(out, "{}", fmt_val(strided.index)?)?,
                IndexKind::Iteration => write!(out, "k")?,
            }
            if let AddressArithmetic::SignExtended { outer_offset, .. } = strided.arithmetic {
                write!(out, ")")?;
                if outer_offset != 0 {
                    write!(out, "{}", Offset(i128::from(outer_offset)))?;
                }
            }
            if matches!(strided.index_kind, IndexKind::Iteration) {
                write!(out, "; k via phi %{}", strided.index.0)?;
            }
            if let Some((lo, hi)) = strided.count_bound {
                write!(out, "; index_bound=[{lo:#x}..={hi:#x}]")?;
            }
            if let Some(bound) = strided.symbolic_bound {
                use ir_analysis::value::Relation::*;
                let op = match bound.relation {
                    Ult => "<u", Ule => "<=u", Slt => "<s", Sle => "<=s", Eq => "=", Ne => "!=",
                };
                write!(out, "; index {op} {}", fmt_val(bound.rhs)?)?;
            }
            write!(out, " */")?;
        }
        if !self.opts.strict && let Some(note) = &view.array_note {
            write!(out, " /* overlay-array: {} */", note_text(note))?;
        }
        Ok(())
    }

    fn entry_stack_in(&self, out: &mut impl Write, state: &RenderState, offset: i64) -> io::Result<()> {
        let abi = self.input.abi;
        let sp = abi.stack_pointer;
        if state.uniform_reg(sp, abi.pointer_width) {
            if offset == 0 { return write!(out, "entry_{}", self.reg(sp)); }
            return write!(out, "(entry_{} {} {:#x})", self.reg(sp), if offset < 0 { "-" } else { "+" }, offset.unsigned_abs());
        }
        if offset == 0 { return write!(out, "entry_{}:{}", self.reg(sp), abi.pointer_width); }
        write!(out, "(entry_{}:{} {} {:#x}:{})", self.reg(sp), abi.pointer_width,
            if offset < 0 { "-" } else { "+" }, offset.unsigned_abs(), abi.pointer_width)
    }

    fn object(&self, out: &mut impl Write, base: &Operand) -> io::Result<()> {
        self.object_in(out, &RenderState::default(), base)
    }

    fn object_in(&self, out: &mut impl Write, state: &RenderState, base: &Operand) -> io::Result<()> {
        if let Some(reg) = self.entry_param(base) {
            write!(out, "{}", self.entry_name(reg))
        } else {
            self.operand_in(out, state, base, false)
        }
    }

    pub(super) fn entry_name(&self, reg: RegId) -> EntryName<'_> {
        self.entry_aliases.get(&reg).map_or_else(|| EntryName::Register(self.reg(reg)),
            |name| EntryName::Alias(Cow::Borrowed(name)))
    }

    fn exact_value(&self, out: &mut impl Write, base: &Operand) -> io::Result<()> {
        // Avoid nesting address-preview comments inside the spelling's annotation.
        if let Some(id) = value(base) {
            write!(out, "%{}", id.0)
        } else if let Operand::Imm(bits) = base {
            write!(out, "{bits}:{}", bits.width())
        } else {
            unreachable!()
        }
    }

    /// A dispatch shape is evidence about captured loads, not permission
    /// to reload them. Only fold_dispatches can authorize the inline form.
    pub(super) fn call_stack_in(&self, out: &mut impl Write, state: &RenderState, n: usize) -> io::Result<()> {
        if let Some((base, offset)) = self.mechanics.call_stack.get(n).copied().flatten() {
            let abi = self.input.abi;
            if state.uniform_reg(abi.stack_pointer, abi.pointer_width) {
                write!(out, "{} = ", self.reg(abi.stack_pointer))?;
                self.operand_in(out, state, base, false)?;
                if offset != 0 {
                    write!(out, " {} {:#x}", if offset < 0 { "-" } else { "+" }, offset.unsigned_abs())?;
                }
                write!(out, "; ")?;
            } else {
                write!(out, "{}:{} = ", self.reg(abi.stack_pointer), abi.pointer_width)?;
                self.operand_in(out, state, base, false)?;
                if offset != 0 {
                    write!(out, " {} {:#x}:{}", if offset < 0 { "-" } else { "+" }, offset.unsigned_abs(), abi.pointer_width)?;
                }
                write!(out, "; ")?;
            }
        }
        Ok(())
    }

    pub fn dispatch_name(
        &self,
        out: &mut impl Write,
        dispatch: &Dispatch<'_, '_>,
        annotate: bool,
    ) -> io::Result<()> {
        if dispatch.inline || self.entry_param(dispatch.base).is_some() {
            self.object(out, dispatch.base)?;
        } else if !annotate {
            self.note_operand(out, dispatch.base)?;
        } else {
            self.operand(out, dispatch.base, false)?;
        }
        if let Some(vptr) = dispatch.vptr {
            if vptr == 0 {
                write!(out, "->vtable")?;
            } else {
                write!(out, "->{}", field_name("vtable", vptr))?;
            }
            write!(out, "->{}", field_name("slot", dispatch.offset))
        } else {
            match &dispatch.field {
                Some(field) => write!(out, "->{}", identifier(&field.name)),
                None => write!(out, "->{}", field_name("slot", dispatch.offset)),
            }
        }
    }

    pub fn dispatch_details(
        &self,
        out: &mut impl Write,
        dispatch: &Dispatch<'_, '_>,
    ) -> io::Result<()> {
        let offset = Offset(dispatch.offset.into());
        if let Some(vptr) = dispatch.vptr {
            write!(
                out,
                "vptr{}, slot{offset}; dispatch shape",
                Offset(vptr.into())
            )
        } else {
            let field = dispatch.field.as_ref().expect("a one-level dispatch field");
            if let Some(alts) = &field.alternatives {
                write!(out, "{offset}; {}: {}", field.evidence, note_text(alts))
            } else {
                write!(out, "{offset}; {}", field.evidence)
            }
        }
    }

    fn sse_status_in(&self, out: &mut impl Write, state: &RenderState, status: &super::status::SseStatus<'_>) -> io::Result<()> {
        write!(out, "sse_status(")?;
        self.sse_status_args_in(out, state, status)?;
        write!(out, ")")
    }

    fn sse_status_args_in(&self, out: &mut impl Write, state: &RenderState, status: &super::status::SseStatus<'_>) -> io::Result<()> {
        self.operand_in(out, state, status.flags, false)?;
        match status.denormal {
            super::status::SseDenormal::None => Ok(()),
            super::status::SseDenormal::Other(raw) => {
                write!(out, ", de=")?;
                self.operand_in(out, state, raw, false)
            }
            super::status::SseDenormal::One(format, a) => {
                write!(out, ", de=denormal_{}(", fp_format_text(format))?;
                self.operand_in(out, state, a, false)?;
                write!(out, ")")
            }
            super::status::SseDenormal::Two(format, a, b) => {
                write!(out, ", de=denormal_{}(", fp_format_text(format))?;
                self.operand_in(out, state, a, false)?;
                write!(out, ", ")?;
                self.operand_in(out, state, b, false)?;
                write!(out, ")")
            }
        }
    }

    fn operands_in(&self, out: &mut impl Write, state: &RenderState, args: &[Operand]) -> io::Result<()> {
        write!(out, "(")?;
        for (i, arg) in args.iter().enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            self.operand_in(out, state, arg, false)?;
        }
        write!(out, ")")
    }

    fn trace(&self, out: &mut impl Write, state: &mut RenderState, site: Site, started: bool) -> io::Result<bool> {
        state.statement_sites.clear();
        self.trace_part(out, state, site, started)
    }

    // Folded operands and any additional sites on this same statement
    // share one first-seen address set. A new printed statement resets it.
    fn trace_part(&self, out: &mut impl Write, state: &mut RenderState, site: Site, mut started: bool) -> io::Result<bool> {
        let visit = |out: &mut _, state: &mut RenderState, arg: &Operand, started| {
            if value(arg).is_some_and(|id| self.folded.contains_key(&id)) {
                self.trace_part(out, state, self.values.def(arg).expect("a folded SSA definition").site, started)
            } else {
                Ok(started)
            }
        };
        match site {
            Site::Inst(b, i) => {
                let args = &self.body.blocks[index(b)].insts[i].args;
                if let Some(rewrite) = self.rewrites.get(&site) {
                    let mut fuel = if matches!(rewrite, expr::Rewrite::SseStatus(_) | expr::Rewrite::SseComplete(_)) { 64 } else { 8 };
                    let mut seen = HashSet::new();
                    for arg in args { started = self.trace_condition(out, state, arg, started, &mut fuel, &mut seen)?; }
                    for arg in rewrite.operands() {
                        started = visit(out, state, resolve_alias(&self.aliases, arg), started)?;
                    }
                } else if let Some(MemoryAddress::Field(base, _)) = self.addresses.get(&site)
                    && value(base).is_some_and(|id| self.folded.contains_key(&id))
                    && matches!(self.values.def(base).map(|d| &d.inst.op), Some(Op::ReadMem(_)))
                {
                    started = visit(out, state, base, started)?;
                } else {
                    for arg in args { started = visit(out, state, arg, started)?; }
                }
            }
            Site::Term(b) => {
                if self.opts.strict {
                    let mut status: io::Result<()> = Ok(());
                    self.body.blocks[index(b)].term.visit_operands(|arg| {
                        if status.is_ok() {
                            status = visit(out, state, arg, started).map(|next| { started = next; });
                        }
                    });
                    status?;
                } else {
                    for arg in &self.rendered[index(b)] { started = visit(out, state, arg, started)?; }
                    if let Term::BranchIf { cond, .. } = &self.body.blocks[index(b)].term {
                        let mut seen = HashSet::new();
                        started = self.trace_condition(out, state, cond, started, &mut 32, &mut seen)?;
                    }
                }
            }
        }
        self.trace_provenance(out, state, site, started)
    }

    fn trace_condition(&self, out: &mut impl Write, state: &mut RenderState, cond: &Operand, mut started: bool, fuel: &mut u8, seen: &mut HashSet<Site>) -> io::Result<bool> {
        if *fuel != 0 && let Some(Def { inst, site: site @ Site::Inst(b, i), .. }) = self.values.def(cond)
            && self.dead[index(b)][i]
            && seen.insert(site)
        {
            *fuel -= 1;
            for arg in &inst.args { started = self.trace_condition(out, state, arg, started, fuel, seen)?; }
            started = self.trace_provenance(out, state, site, started)?;
        }
        Ok(started)
    }

    fn trace_provenance(&self, out: &mut impl Write, state: &mut RenderState, site: Site, mut started: bool) -> io::Result<bool> {
        if let Some(bundle) = self
            .annotations.provenance
            .and_then(|p| p.get(&site))
            .filter(|b| !b.is_empty())
        {
            if !started {
                write!(out, " //")?;
            }
            started = true;
            for src in bundle.iter() {
                if !self.opts.strict && !self.opts.verbose && !state.statement_sites.insert(src.address) {
                    continue;
                }
                if let Some((base_pc, base_ctx, saved)) = state.pc_probe.as_mut()
                    && src.address.context == *base_ctx
                    && let Some(delta) = src.address.pc.checked_sub(*base_pc)
                    && delta <= 0x100_000
                {
                    let full_len = format!("@{:#x}", src.address.pc).len() as isize;
                    let rel_len = format!("@+{delta:#x}").len() as isize;
                    *saved += full_len - rel_len;
                }
                if let Some(delta) = state.relative_pc(src.address) {
                    write!(out, " @+{delta:#x}")?;
                } else {
                    write!(out, " @{:#x}", src.address.pc)?;
                    if src.address.context != self.entry.context {
                        write!(out, ":c{}", src.address.context.0)?;
                    }
                }
                let notes = self.site_notes(src.address);
                if notes.0.is_some() || notes.1.is_some() {
                    if !self.opts.strict { state.noted_sites.insert(src.address); }
                    write_site_notes(out, notes)?;
                }
                self.runtime_notes(out, state, src.address)?;
            }
            if self.opts.verbose {
                let block = match site { Site::Inst(b, _) | Site::Term(b) => b };
                write!(out, " (bb{})", block.0)?;
            }
        }
        Ok(started)
    }

    fn runtime_notes(&self, out: &mut impl Write, state: &mut RenderState, address: Address) -> io::Result<()> {
        let Some(presentation) = self.annotations.trace else { return Ok(()); };
        let trace = presentation.trace;
        let hits = trace.hits_at(address.into());
        let mut observed = trace.edges_at(address.into(),self.entry.into())
            .filter(|(edge, _)| edge.kind != ir_index::trace::EdgeKind::DirectCall).peekable();
        if hits.is_none() && observed.peek().is_none() || !state.trace_sites.insert(address) { return Ok(()); }
        if let Some(hits) = hits { write!(out, " /* trace: hit {hits}× */")?; }
        if observed.peek().is_some() {
            for (edge, count) in observed.by_ref().take(8) {
                let dst = trace.code(edge.dst,edge.dst_context);
                let label = "Observed";
                write!(out, " /* {label} ({}) -> {:#x}", ir_index::trace::PROVENANCE, dst.0)?;
                if let Some(ctx) = dst.1 { write!(out,"/ctx{ctx}")?; }
                write!(out," hit {count}×")?;
                if let Some(vptr) = edge.vptr {
                    write!(out, " vptr={vptr:#x}")?;
                    if let Some(class) = presentation.classes.get(&vptr) {
                        write!(out, " RTTI {}", note_text(class))?;
                    }
                }
                write!(out, " */")?;
            }
            let omitted = observed.count();
            if omitted > 0 { write!(out, " /* trace: {omitted} more observed witnesses */")?; }
        }
        Ok(())
    }

    fn site_notes(&self, address: Address) -> (Option<&str>, Option<&str>) {
        self.overlay.map_or((None, None), |overlay| (
            overlay.site_note(self.entry, address),
            overlay.site_note_utf16le(self.entry, address),
        ))
    }

    fn elided_site_notes(&self, out: &mut impl Write, state: &mut RenderState) -> io::Result<()> {
        if self.opts.strict || self.overlay.is_none() && self.annotations.trace.is_none() { return Ok(()); }
        let Some(provenance) = self.annotations.provenance else { return Ok(()); };
        for src in provenance.values().flat_map(|bundle| bundle.iter()) {
            if state.noted_sites.contains(&src.address) { continue; }
            let notes = self.site_notes(src.address);
            let at = src.address;
            let observed = self.annotations.trace.is_some_and(|p| !state.trace_sites.contains(&at)
                && (p.trace.hits_at(at.into()).is_some() || p.trace.edges_at(at.into(),self.entry.into())
                    .any(|(edge,_)| edge.kind != ir_index::trace::EdgeKind::DirectCall)));
            if notes.0.is_none() && notes.1.is_none() && !observed { continue; }
            state.noted_sites.insert(src.address);
            write!(out, "  // elided site @{:#x}", src.address.pc)?;
            if src.address.context != self.entry.context { write!(out, ":c{}", src.address.context.0)?; }
            write_site_notes(out, notes)?;
            self.runtime_notes(out, state, at)?;
            writeln!(out)?;
        }
        Ok(())
    }

    fn condition(
        &self,
        out: &mut impl Write,
        state: &RenderState,
        n: usize,
        cond: &Operand,
        inverted: bool,
    ) -> io::Result<()> {
        let complement = if inverted {
            match self.comparisons[n].and_then(Predicate::operator) {
                Some("==") => Some("!="),
                Some("!=") => Some("=="),
                Some("<") => Some(">="),
                Some("<=") => Some(">"),
                Some(">") => Some("<="),
                Some(">=") => Some("<"),
                _ => None,
            }
        } else {
            None
        };
        if let Some(fp) = self.fp_comparisons[n] {
            let effective = if inverted { fp.negate() } else { fp };
            if let Some(op) = effective.operator() {
                write!(out, "{op}(")?;
                self.operand_in(out, state, effective.lhs, false)?;
                write!(out, ", ")?;
                self.operand_in(out, state, effective.rhs, false)?;
                return write!(out, ")");
            }
        }
        let inverted = inverted && complement.is_none();
        if inverted {
            write!(out, "!(")?;
        }
        if let Some(pred) = self.comparisons[n] {
            let sign = if pred.signed() { 's' } else { 'u' };
            let width = self.values.width(pred.lhs).bits();
            let op = complement.unwrap_or_else(|| pred.operator().expect("a renderable predicate"));
            if pred.equality().is_some() && self.values.width(pred.lhs) == self.values.width(pred.rhs) {
                return self.equality_in(out, state, pred.lhs, op, pred.rhs);
            }
            if pred.test {
                write!(out, "(")?;
            }
            write!(out, "{sign}{width}(")?;
            self.operand_in(out, state, pred.lhs, false)?;
            write!(out, ") {} {sign}{width}(", if pred.test { "&" } else { op })?;
            self.operand_in(out, state, pred.rhs, false)?;
            write!(out, ")")?;
            if pred.test {
                write!(out, ") {op} 0")?;
            }
        } else {
            self.operand_in(out, state, cond, false)?;
        }
        if inverted {
            write!(out, ")")?;
        }
        Ok(())
    }

    fn term(&self, out: &mut impl Write, state: &mut RenderState, n: usize, depth: usize) -> io::Result<()> {
        self.term_in(out, state, n, depth, true)
    }

    fn term_in(&self, out: &mut impl Write, state: &mut RenderState, n: usize, depth: usize, emit_retained: bool) -> io::Result<()> {
        let site = Site::Term(BlockId(n as u32));
        let term = &self.body.blocks[n].term;
        if let Some(guard @ (_, _, go, _)) = self.guards[n] {
            self.render_guard(out, state, n, depth, guard)?;
            return self.goto(out, state, go, depth, None);
        }
        match term {
            Term::Jump(edge) => return self.goto(out, state, edge, depth, Some(site)),
            Term::BranchIf { cond, yes, no } => {
                indent(out, depth)?;
                write!(out, "if (")?;
                self.condition(out, state, n, cond, false)?;
                if !self.opts.strict && !self.opts.verbose
                    && self.edge_args(yes).next().is_none() && self.edge_args(no).next().is_none()
                {
                    write!(out, ") goto bb{}; else goto bb{};", yes.block.0, no.block.0)?;
                    self.trace(out, state, site, false)?;
                    return writeln!(out);
                }
                write!(out, ") {{")?;
                self.trace(out, state, site, false)?;
                writeln!(out)?;
                self.goto(out, state, yes, depth + 1, None)?;
                indent(out, depth)?;
                writeln!(out, "}} else {{")?;
                self.goto(out, state, no, depth + 1, None)?;
                indent(out, depth)?;
                return writeln!(out, "}}");
            }
            Term::Call { continuation, .. } => {
                if emit_retained {
                    self.emit_retained_state_in(out, state, n, depth)?;
                }
                indent(out, depth)?;
                self.call(out, state, n, term)?;
                if !self.opts.strict && !self.opts.verbose && !self.return_joins.contains_key(&index(continuation.block)) {
                    write!(out, " goto bb{}", continuation.block.0)?;
                    self.edge_operands(out, state, continuation)?;
                    write!(out, ";")?;
                    self.trace(out, state, site, false)?;
                    self.receipt_notes(out, n)?;
                    return writeln!(out);
                }
                self.trace(out, state, site, false)?;
                self.receipt_notes(out, n)?;
                writeln!(out)?;
                return self.goto(out, state, continuation, depth, None);
            }
            Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => {}
        }
        indent(out, depth)?;
        if !self.opts.strict && self.mechanics.tails[n] {
            self.call(out, state, n, term)?;
            self.trace(out, state, site, false)?;
            self.receipt_notes(out, n)?;
            return writeln!(out);
        }
        if !self.opts.strict && let Some(results) = &self.mechanics.returns[n] {
            write!(out, "return")?;
            if let [arg] = results.as_slice() {
                write!(out, " ")?;
                self.return_value(out, state, *arg)?;
                if let ReturnValue::Expr(expr) = *arg {
                    self.maybe_return_enum_comment(out, expr)?;
                }
            } else if !results.is_empty() {
                write!(out, " (")?;
                for (i, arg) in results.iter().enumerate() {
                    if i != 0 { write!(out, ", ")?; }
                    self.return_value(out, state, *arg)?;
                }
                write!(out, ")")?;
            }
            write!(out, ";")?;
            self.trace(out, state, site, false)?;
            return writeln!(out);
        }
        match term {
            Term::IndirectJump { context, target } => {
                write!(out, "jump_indirect(")?;
                self.operand_in(out, state, context, false)?;
                write!(out, ", ")?;
                self.operand_in(out, state, target, true)?;
                write!(out, ")")?;
            }
            Term::Return(args) if args.is_empty() => write!(out, "return")?,
            Term::Return(args) => {
                write!(out, "return ")?;
                self.operands_in(out, state, args)?;
                if args.len() == 1 {
                    self.maybe_return_enum_comment(out, &args[0])?;
                }
            }
            Term::TrapExit(reason) => write!(out, "trap_exit[{reason}]")?,
            Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } => unreachable!(),
        }
        write!(out, ";")?;
        self.trace(out, state, site, false)?;
        writeln!(out)
    }

    fn emit_retained_state_in(&self, out: &mut impl Write, state: &mut RenderState, n: usize, depth: usize) -> io::Result<()> {
        self.emit_retained_state_filtered(out, state, n, depth, None, &mut |_| {})
    }

    fn emit_retained_state_filtered(
        &self,
        out: &mut impl Write,
        state: &mut RenderState,
        n: usize,
        depth: usize,
        owners: Option<&BTreeSet<Site>>,
        record_external: &mut impl FnMut(&Operand),
    ) -> io::Result<()> {
        let Some(summary) = self.retained_summaries.get(n).and_then(Option::as_ref) else {
            return Ok(());
        };
        if let Some(push) = &summary.push
            && owners.is_none_or(|set| set.contains(&push.site) || set.contains(&push.sp_site))
        {
            indent(out, depth)?;
            write!(out, "push_return{}.le({:#x});", push.bits, push.return_pc)?;
            state.statement_sites.clear();
            let started = self.trace_part(out, state, push.site, false)?;
            self.trace_part(out, state, push.sp_site, started)?;
            writeln!(out)?;
        }
        let writes: Vec<_> = summary.writes.iter().copied()
            .filter(|&(site, _, _, _)| owners.is_none_or(|set| set.contains(&site)))
            .collect();
        if !writes.is_empty() {
            indent(out, depth)?;
            write!(out, "commit {{ ")?;
            for (idx, &(_, reg, width, arg)) in writes.iter().enumerate() {
                record_external(arg);
                if idx != 0 { write!(out, ", ")?; }
                if state.uniform_reg(reg, width) {
                    write!(out, "{}=", self.reg(reg))?;
                } else {
                    write!(out, "{}:{width}=", self.reg(reg))?;
                }
                self.operand_in(out, state, arg, false)?;
            }
            write!(out, " }};")?;
            state.statement_sites.clear();
            let mut started = false;
            for &(site, _, _, _) in &writes {
                started = self.trace_part(out, state, site, started)?;
            }
            writeln!(out)?;
        }
        Ok(())
    }

    fn receipt_notes(&self, out: &mut impl Write, block: usize) -> io::Result<()> {
        let Some(proofs) = self.annotations.proofs else { return Ok(()); };
        let id = BlockId(block as u32);
        for rec in proofs.site_receipts.iter().filter(|r| r.call_block == id) {
            write!(out, " // {}", note_text(&rec.format_summary()))?;
        }
        Ok(())
    }

    fn return_value(&self, out: &mut impl Write, state: &RenderState, value: ReturnValue<'_>) -> io::Result<()> {
        match value {
            ReturnValue::Expr(arg) => self.operand_in(out, state, arg, false),
            ReturnValue::Reg(reg, width) if state.uniform_reg(reg, width) => write!(out, "{}", self.reg(reg)),
            ReturnValue::Reg(reg, width) => write!(out, "{}:{width}", self.reg(reg)),
        }
    }

    fn render_guard(&self, out: &mut impl Write, state: &mut RenderState, n: usize, depth: usize, guard: GuardEdges<'_>) -> io::Result<()> {
        let (guard, trap, _, resumes) = guard;
        let site = Site::Term(BlockId(n as u32));
        let trap_block = &self.body.blocks[index(trap.block)];
        let mode = if matches!(trap_block.term, Term::Jump(_)) { "resumes" } else { "exits" };
        let reason = if let Term::TrapExit(reason) = trap_block.term { reason }
            else if let Some(i) = resumes && let Op::Trap(reason) = trap_block.insts[i].op { reason }
            else { unreachable!("recognized guard") };
        if guard.proved() { return Ok(()); }
        let explicit_callback = resumes.is_some();
        indent(out, depth)?;
        match guard {
            Guard::Alignment { ptr, bytes, .. } => {
                write!(out, "require_aligned(")?;
                self.operand_in(out, state, ptr, false)?;
                write!(out, ", {bytes})")?;
            }
            Guard::ControlState { capture: captured, mask, expected, model, .. } => {
                if model.default_guard() == Some((mask, expected)) {
                    write!(out, "require_default_mxcsr(")?;
                } else {
                    write!(out, "require_control({}, mask={mask:#x}, expected={expected:#x}, ", model.name)?;
                }
                let base = resolve_alias(&self.aliases, captured);
                if model.default_guard() != Some((mask, expected)) || self.values.def(base).is_none_or(|d| !matches!(d.inst.op, Op::ReadReg(..)))
                    || !self.register_current(base, site)
                { self.operand_in(out, state, base, false)?; }
                write!(out, ")")?;
            }
            Guard::Fault { cond, trap_on_true } => {
                write!(out, "require(")?;
                if trap_on_true { write!(out, "!(")?; }
                self.operand_in(out, state, cond, false)?;
                if trap_on_true { write!(out, ")")?; }
                write!(out, ")")?;
            }
        }
        // The guard matcher has proved a single-predecessor flush-only
        // prefix, followed by the matching trap. Keep the architectural
        // commits in order, and all their source PCs, on the same statement.
        if let Some(i) = resumes && i != 0 && matches!(trap_block.term, Term::TrapExit(_))
            && trap_block.insts[i].args.is_empty()
            && self.statements[index(trap.block)][..i].iter()
                .all(|s| !s.visible() || matches!(s.inst.op, Op::WriteReg(..)))
        {
            write!(out, " else trap_exit[{reason}]; // trap[{reason}](); snapshot: {{")?;
            for (j, flush) in trap_block.insts[..i].iter().enumerate() {
                if !self.visible(index(trap.block), j, flush) { continue; }
                write!(out, " ")?;
                self.expression_in(out, state, flush, Some(Site::Inst(trap.block, j)))?;
                write!(out, ";")?;
            }
            write!(out, " }}")?;
            self.guard_trace(out, state, n, trap, resumes, true)?;
            for j in 0..i { self.trace_part(out, state, Site::Inst(trap.block, j), true)?; }
            return writeln!(out);
        }
        if explicit_callback {
            write!(out, " else {{ // trap[{reason}] ({mode})")?;
            self.guard_trace(out, state, n, trap, resumes, true)?;
            writeln!(out)?;
            self.instructions(out, state, index(trap.block), depth + 1)?;
            if matches!(trap_block.term, Term::TrapExit(_)) {
                self.term(out, state, index(trap.block), depth + 1)?;
            }
            indent(out, depth)?;
            return writeln!(out, "}}");
        }
        if matches!(guard, Guard::ControlState { .. }) && reason == TrapReason::FpControlState { write!(out, "; // fp_control_state ({mode})")?; }
        else { write!(out, "; // trap[{reason}] ({mode})")?; }
        self.guard_trace(out, state, n, trap, resumes, true)?;
        writeln!(out)
    }

    fn guard_trace(
        &self,
        out: &mut impl Write, state: &mut RenderState,
        n: usize,
        trap: &Edge,
        resumes: Option<usize>,
        started: bool,
    ) -> io::Result<()> {
        write!(out, "; bb{} trap bb{}", n, trap.block.0)?;
        let mut started = self.trace(out, state, Site::Term(BlockId(n as u32)), started)?;
        if let Some(i) = resumes {
            started = self.trace_part(out, state, Site::Inst(trap.block, i), started)?;
        }
        self.trace_part(out, state, Site::Term(trap.block), started)?;
        Ok(())
    }

    fn edge_return(&self, out: &mut impl Write, state: &mut RenderState, edge: &Edge, depth: usize, site: Option<Site>) -> io::Result<bool> {
        let Some(&end) = self.return_joins.get(&index(edge.block)) else { return Ok(false); };
        indent(out, depth)?;
        write!(out, "return ")?;
        self.operand_in(out, state, &edge.args[0], false)?;
        self.maybe_return_enum_comment(out, &edge.args[0])?;
        write!(out, ";")?;
        let ret = Site::Term(BlockId(end as u32));
        if let Some(site) = site {
            let started = self.trace(out, state, site, false)?;
            self.trace_part(out, state, ret, started)?;
        } else {
            self.trace(out, state, ret, false)?;
        }
        writeln!(out)?;
        Ok(true)
    }

    fn edge_operands(&self, out: &mut impl Write, state: &RenderState, edge: &Edge) -> io::Result<()> {
        let mut args = self.edge_args(edge).peekable();
        if args.peek().is_none() { return Ok(()); }
        write!(out, "(")?;
        for (i, arg) in args.enumerate() {
            if i != 0 { write!(out, ", ")?; }
            self.operand_in(out, state, arg, false)?;
        }
        write!(out, ")")
    }

    fn goto(
        &self,
        out: &mut impl Write, state: &mut RenderState,
        edge: &Edge,
        depth: usize,
        site: Option<Site>,
    ) -> io::Result<()> {
        if self.edge_return(out, state, edge, depth, site)? { return Ok(()); }
        indent(out, depth)?;
        write!(out, "goto bb{}", edge.block.0)?;
        self.edge_operands(out, state, edge)?;
        write!(out, ";")?;
        if let Some(site) = site {
            self.trace(out, state, site, false)?;
        }
        writeln!(out)
    }

    /// Structured edges retain parallel SSA parameter bindings, including backedges.
    fn bind(
        &self,
        out: &mut impl Write, state: &mut RenderState,
        edge: &Edge,
        depth: usize,
        site: Option<Site>,
    ) -> io::Result<()> {
        if self.edge_return(out, state, edge, depth, site)? { return Ok(()); }
        let empty = self.edge_args(edge).next().is_none();
        if !self.opts.verbose && empty {
            let Some(site @ Site::Term(b)) = site else { return Ok(()); };
            if matches!(self.body.blocks[index(b)].term, Term::Call { .. }) { return Ok(()); }
            let Some(provenance) = self.annotations.provenance else { return Ok(()); };
            if provenance.get(&site).is_none_or(|bundle| {
                self.cfg.pred[index(b)].iter().any(|&p| provenance.get(&Site::Term(BlockId(p as u32))) == Some(bundle))
            }) { return Ok(()); }
        }
        indent(out, depth)?;
        if empty {
            write!(out, "// next bb{}", edge.block.0)?;
        } else {
            write!(out, "bind bb{}", edge.block.0)?;
            self.edge_operands(out, state, edge)?;
            write!(out, ";")?;
        }
        if let Some(site) = site {
            self.trace(out, state, site, empty)?;
        }
        writeln!(out)
    }
}

fn negative_addend(bits: &Bits) -> Option<Bits> {
    let width = bits.width();
    let top = width.bits() - 1;
    if let Some(value) = bits.as_biguint() {
        let sign = Bits::one_hot(width, top)?;
        let sign = sign.as_biguint()?;
        (value > sign).then(|| Bits::from_biguint(width, (sign << 1usize) - value))
    } else {
        (bits.low_u64() > 1u64 << top).then(|| Bits::from_u64(width, bits.low_u64().wrapping_neg()))
    }
}

pub(super) fn field_name(prefix: &str, offset: i64) -> String {
    format!(
        "{prefix}_{}{:x}",
        if offset < 0 { "m" } else { "" },
        offset.unsigned_abs()
    )
}

fn write_site_notes(out: &mut impl Write, (note, utf16): (Option<&str>, Option<&str>)) -> io::Result<()> {
    if let Some(note) = note { write!(out, " [{}]", note_text(note))?; }
    if let Some(text) = utf16 { write!(out, " [UTF-16LE: {}]", note_text(text))?; }
    Ok(())
}

fn indent(out: &mut impl Write, depth: usize) -> io::Result<()> {
    for _ in 0..depth {
        write!(out, "  ")?;
    }
    Ok(())
}

fn block_entry_pc(provenance: Option<&ir_core::provenance::Provenance>, block: usize) -> Option<u64> {
    let prov = provenance?;
    let id = BlockId(block as u32);
    prov.get(&Site::Inst(id, 0))
        .or_else(|| prov.get(&Site::Term(id)))
        .and_then(|bundle| bundle.first())
        .map(|src| src.address.pc)
}

pub(super) fn note_text(text: &str) -> Cow<'_, str> {
    if !text.contains("*/") && !text.chars().any(char::is_control) { return Cow::Borrowed(text); }
    let mut escaped = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c.is_control() { escaped.extend(c.escape_debug()); }
        else {
            escaped.push(c);
            if c == '*' && chars.peek() == Some(&'/') { escaped.push(' '); }
        }
    }
    Cow::Owned(escaped)
}

pub(super) fn simple_identifier(part: &str) -> bool {
    part.as_bytes().first().is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

pub(super) fn identifier(name: &str) -> Cow<'_, str> {
    if name.split("::").all(simple_identifier) {
        Cow::Borrowed(name)
    } else {
        Cow::Owned(format!("{:?}", note_text(name)))
    }
}
