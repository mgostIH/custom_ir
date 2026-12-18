use super::parse::resolve_block;
use super::*;

/// Behavior not represented by explicit edges can reach retained machine code.
pub(crate) fn open_transfer(subject: &Subject<'_, '_>, abi: &arch_common::Abi<'_>) -> Result<Option<OpenCfg>, String> {
    open_transfer_except(subject, abi, |_, _| false)
}

pub(crate) fn open_transfer_except(
    subject: &Subject<'_, '_>,
    abi: &arch_common::Abi<'_>,
    mut matched: impl FnMut(BlockId, Address) -> bool,
) -> Result<Option<OpenCfg>, String> {
    let f = subject.prepared.function();
    let open = |n, reason| {
        let block = BlockId(n as u32);
        let source =
            subject.provenance.get(&Site::Term(block)).and_then(|bundle| bundle.last()).map(|inst| inst.address);
        OpenCfg { block: Some(block), source, call: None, reason }
    };
    if let Some(call) = subject.reentry_call {
        return Ok(Some(OpenCfg {
            block: None,
            source: Some(call.source),
            call: Some(call),
            reason: "direct call into retained code",
        }));
    }
    // A receipt proves boundary behavior, not which machine PCs the callee
    // visits before returning. Substitution can erase a visit to this caller.
    if let Some(summary) = subject.summarized.first() {
        let source = summary.pc.map(Address::from);
        let call = source.map(|source| discover::DirectCallSite {
            source,
            original_target: summary.entry,
            linked_target: summary.entry,
        });
        return Ok(Some(OpenCfg {
            block: None,
            source,
            call,
            reason: "substituted receipt does not rule out re-entry",
        }));
    }
    for (n, block) in f.blocks.iter().enumerate() {
        if ir_sat::prune::synthetic_exit(block) {
            return Ok(Some(open(n, "synthetic lift exit")));
        }
        if matches!(block.term, Term::Call { .. }) {
            // A continuation is not the callee body.
            let Some(target) = destination(&block.term) else {
                return Ok(Some(open(n, "unresolved indirect call")));
            };
            if matched(BlockId(n as u32), target) {
                continue;
            }
            let mut issue = open(n, "opaque direct call may re-enter retained code");
            issue.source = subject
                .provenance
                .get(&Site::Term(BlockId(n as u32)))
                .and_then(|bundle| bundle.first())
                .map(|inst| inst.address);
            issue.call = issue.source.map(|source| {
                subject
                    .redirected_calls
                    .iter()
                    .find(|call| call.source == source && call.linked_target == target)
                    .copied()
                    .unwrap_or(discover::DirectCallSite { source, original_target: target, linked_target: target })
            });
            return Ok(Some(issue));
        }
    }
    let mut jumps = f.blocks.iter().enumerate().filter(|(_, b)| matches!(b.term, Term::IndirectJump { .. }));
    let Some(first) = jumps.next() else {
        return Ok(None);
    };
    let recovered;
    let frame = if let Some(frame) = subject.prepared.frame() {
        frame
    } else {
        recovered = if let Some(entry) = subject.entry {
            ir_analysis::frame::recover_at(f, abi, FrameContract::StrictFlatMemory, entry.context)?
        } else {
            ir_analysis::frame::recover_with_contract(f, abi, FrameContract::StrictFlatMemory)?
        };
        &recovered
    };
    Ok(std::iter::once(first)
        .chain(jumps)
        .find(|(n, _)| !frame.machine_returns.contains_key(&BlockId(*n as u32)))
        .map(|(n, _)| open(n, "unresolved indirect jump")))
}

pub(super) fn query_block(
    scope: &Scope<'_, '_>,
    text: &str,
    names: Option<&Names>,
    returns: Option<&Frame>,
    inlined: bool,
) -> Result<BlockId, String> {
    if text != "return" {
        return resolve_block(names, scope.function().blocks.len(), text);
    }
    let literal = names.and_then(|n| n.blocks.get("return")).copied();
    let exits = return_blocks(scope, returns, inlined, literal)?;
    if exits.len() != 1 {
        return Err("ambiguous return target; select the desired bbN".to_owned());
    }
    Ok(exits[0])
}

// Only single-site selectors may resolve a literal label. Aggregate return
// bounds must cover every semantic exit, regardless of block spelling.
pub(super) fn return_blocks(
    scope: &Scope<'_, '_>,
    returns: Option<&Frame>,
    inlined: bool,
    literal: Option<BlockId>,
) -> Result<Vec<BlockId>, String> {
    let function = scope.function();
    let exits: Vec<_> = function
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(n, b)| {
            let id = BlockId(n as u32);
            (matches!(b.term, Term::Return(_)) || returns.is_some_and(|fr| fr.machine_returns.contains_key(&id)))
                .then_some(id)
        })
        .collect();
    let Some(&at) = exits.first() else {
        return literal.map(|b| vec![b]).ok_or_else(|| {
            "no explicit or frame-proved machine return (a machine return may need --private-stack)".to_owned()
        });
    };
    if literal != Some(at) || exits.len() > 1 {
        for (n, b) in function.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            if matches!(b.term, Term::IndirectJump { .. })
                && !returns.is_some_and(|fr| fr.machine_returns.contains_key(&id))
                && (!inlined || check::reach(scope, id)? != Verdict::Proved)
            {
                return Err("unclassified indirect exit; select an explicit bbN".to_owned());
            }
        }
    }
    if literal.is_some_and(|label| label != at || exits.len() > 1) {
        return Err("ambiguous return target; select the desired bbN".to_owned());
    }
    Ok(exits)
}

pub(crate) fn pc_site(
    provenance: &Provenance,
    facts: &ir_analysis::value::ValueAnalysis,
    selector: GuestSite,
) -> Result<(BlockId, Site), String> {
    let pc = selector.code().address().pc;
    let mut matching = BTreeMap::new();
    for (&site, bundle) in provenance {
        if !bundle.iter().any(|source| selector.matches(source.address)) {
            continue;
        }
        let at = match site {
            Site::Inst(at, _) | Site::Term(at) => at,
        };
        // Site orders instructions before terminators; keep the earliest within a block.
        matching.entry(at).or_insert(site);
    }
    if matching.is_empty() {
        return Err(format!("no retained L1 site has PC {pc:#x}"));
    }
    // One instruction may lift to several blocks (guards and the continuing arm).
    // Its earliest retained dominating site is the boundary, not the last micro-op.
    matching
        .iter()
        .find(|&(at, _)| matching.keys().all(|other| facts.dominates(at.0 as usize, other.0 as usize)))
        .map(|(&at, &site)| (at, site))
        .ok_or_else(|| format!("PC {pc:#x} has multiple block sites; select a bbN"))
}

pub(super) fn check_alignment(scope: &Scope<'_, '_>, blocks: impl IntoIterator<Item = BlockId>) -> Result<(), String> {
    check_alignment_at(scope, blocks.into_iter().map(Site::Term))
}

/// Check the pre-effect prefix at each site and full predecessor blocks,
/// including prior visits to the selected block through a backedge.
pub(crate) fn check_alignment_at(scope: &Scope<'_, '_>, sites: impl IntoIterator<Item = Site>) -> Result<(), String> {
    let f = scope.function();
    let mut preds = vec![Vec::new(); f.blocks.len()];
    for (n, b) in f.blocks.iter().enumerate() {
        for edge in b.term.edges() {
            preds[edge.block.0 as usize].push(BlockId(n as u32));
        }
    }
    let mut seen = vec![None; f.blocks.len()];
    let mut pending: Vec<_> = sites.into_iter().collect();
    while let Some(site) = pending.pop() {
        let (at, stop) = match site {
            Site::Inst(at, i) => (at, i),
            Site::Term(at) => (at, f.blocks[at.0 as usize].insts.len()),
        };
        let n = at.0 as usize;
        if seen[n].is_some_and(|end| end >= stop) {
            continue;
        }
        let previous = seen[n].replace(stop);
        for inst in &f.blocks[n].insts[previous.unwrap_or(0)..stop] {
            if let Op::ReadMem(access) = inst.op
                && access.align > 1
            {
                let mask = u64::from(access.align - 1);
                if !scope
                    .facts()
                    .operand(at, &inst.args[0])
                    .and_then(|v| v.known_bits())
                    .is_some_and(|(z, _)| z & mask == mask)
                {
                    return Err(format!(
                        "load alignment at bb{n} is not proved; check the lossless body without --assume-aligned-loads"
                    ));
                }
            }
        }
        if previous.is_none() {
            pending.extend(preds[n].iter().copied().map(Site::Term));
        }
    }
    Ok(())
}
