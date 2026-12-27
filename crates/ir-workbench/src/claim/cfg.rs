use super::parse::resolve_block;
use super::*;

#[derive(Debug)]
pub(super) enum ReturnSelectionError {
    NoExplicitReturn,
    IndirectExit,
    Ambiguous(Vec<BlockId>),
    Check(String),
}

impl std::fmt::Display for ReturnSelectionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoExplicitReturn => f.write_str(
                "no explicit or frame-proved machine return (a machine return may need --private-stack)",
            ),
            Self::IndirectExit => {
                f.write_str("unclassified indirect exit; select an explicit bbN")
            }
            Self::Ambiguous(exits) => {
                let list: Vec<_> = exits.iter().map(|b| format!("bb{}", b.0)).collect();
                write!(
                    f,
                    "ambiguous return target ({}); select the desired bbN",
                    list.join(", ")
                )
            }
            Self::Check(message) => f.write_str(message),
        }
    }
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
    let exits = return_blocks(scope, returns, inlined, literal).map_err(|e| e.to_string())?;
    if exits.len() != 1 {
        return Err(ReturnSelectionError::Ambiguous(exits).to_string());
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
) -> Result<Vec<BlockId>, ReturnSelectionError> {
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
        return literal
            .map(|b| vec![b])
            .ok_or(ReturnSelectionError::NoExplicitReturn);
    };
    if literal != Some(at) || exits.len() > 1 {
        for (n, b) in function.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            if matches!(b.term, Term::IndirectJump { .. })
                && !returns.is_some_and(|fr| fr.machine_returns.contains_key(&id))
                && (!inlined
                    || check::reach(scope, id).map_err(ReturnSelectionError::Check)?
                        != Verdict::Proved)
            {
                return Err(ReturnSelectionError::IndirectExit);
            }
        }
    }
    if literal.is_some_and(|label| label != at || exits.len() > 1) {
        return Err(ReturnSelectionError::Ambiguous(exits));
    }
    Ok(exits)
}

pub fn pc_site(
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
        .find(|&(at, _)| {
            matching
                .keys()
                .all(|other| facts.dominates(at.0 as usize, other.0 as usize))
        })
        .map(|(&at, &site)| (at, site))
        .ok_or_else(|| format!("PC {pc:#x} has multiple block sites; select a bbN"))
}

pub fn check_alignment(scope: &Scope<'_, '_>, blocks: impl IntoIterator<Item = BlockId>) -> Result<(), String> {
    check_alignment_at(scope, blocks.into_iter().map(Site::Term))
}

/// Check the pre-effect prefix at each site and full predecessor blocks,
/// including prior visits to the selected block through a backedge.
pub fn check_alignment_at(scope: &Scope<'_, '_>, sites: impl IntoIterator<Item = Site>) -> Result<(), String> {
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
