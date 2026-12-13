//! Index-only explanation. Never re-lift a second CFG to interpret a block ID.
use super::*;
use ir_analysis::codeptr::flow::Blocker;
use ir_index::{Completeness, FlowLoss};

fn premise(reason: Blocker) -> &'static str {
    match reason {
        Blocker::StackEscapeVeto => "Prove the stack bytes disjoint from the exposed call area.",
        Blocker::UnknownStackExtent => "Bound the accessible stack interval and prove it private at this point.",
        Blocker::UnknownAddressStore => "Establish the store address, width and non-overlap with the demanded bytes.",
        Blocker::PartialStackOverwrite => "Establish an intact pointer-width definition after the overlapping stack store.",
        Blocker::UnresolvedReceiver => "Establish the receiver or loaded pointer at the transfer.",
        Blocker::MissingCallerBinding => "Bind this entry register to an actual at a compatible call.",
        Blocker::IncompatibleBranchAlternatives => "Keep the receiver and its definition on one compatible branch.",
        Blocker::LoopCarriedSummary => "Relate the carried value to a witnessed iteration without assuming a unique instance.",
        Blocker::InterveningCallClobber => "Establish preservation or one exact replacement across the call.",
        Blocker::UnresolvedParentIdentity => "Identify the parent and a publication to this exact field.",
        Blocker::UnmatchedContainerPublication => "Match an insertion to this owner, field and element layout.",
        Blocker::MutableRegistrationLookup => "Link this lookup to a publication through the same registration cell.",
        Blocker::CallbackSlotOverwrite => "Establish the callback word after the overlapping store to the registered descriptor.",
        Blocker::UnvalidatedTablePrefix => "Validate every table word through the requested slot.",
        Blocker::ExternalBoundary => "Supply an admitted in-image definition or target at the boundary.",
        Blocker::BudgetExhausted => "Complete the bounded derivation without dropping alternatives.",
    }
}

pub(crate) fn report(session: &mut WorkspaceSession, target: Option<&str>, site: &str) -> Result<Value, String> {
    let entry = target.map(|t| session.select_entry(t, None)).transpose()?;
    let snapshot = session.report_snapshot()?;
    let block = block_selector(site);
    let pc = pc_selector(site);
    if entry.is_none() && block.is_some() { return Err("bbN needs a function selector".into()); }
    let mut matching = snapshot.functions.iter().filter(|f| entry.is_none_or(|e| f.entry == e))
        .flat_map(|f| f.indirect_sites.iter().flatten().map(move |row| (f, row)))
        .filter(|(_, row)| match block {
            Some(id) => row.block == Some(id.0),
            None => row.source.is_some_and(|p| Some(p.1) == pc),
        });
    let (function, row) = matching.next().ok_or_else(|| format!("no indexed indirect site at {site}"))?;
    if matching.next().is_some() { return Err(format!("ambiguous indirect site {site}; select a unique function and site")); }
    let loss = if row.completeness == Completeness::Open { FlowLoss::for_site(row, &function.diagnostics) } else { None };
    let missing = loss.as_ref().map(|l| premise(l.blocker));
    let contract = &snapshot.header.semantic_contract;
    Ok(json!({"schema":"custom-ir-why-v1", "kind":"indirect-site", "entry":function.entry,
        "function":function.name,"image_sha1":contract.sha1,
        "contract":{"isa":contract.isa,"abi":contract.abi,"assumptions":contract.assumptions},
        "observations":[{"block":row.block, "pc":row.source.map(|p| format!("{:#x}",p.1)),
            "site":row,"blocker":loss.as_ref().map(|l| l.blocker),"missing_premise":missing,"frontier":loss}],
        "note": if row.completeness == Completeness::Open && loss.is_none() {
            "This snapshot has no recorded value-flow derivation for the open site."
        } else { "Open and corroborated sites do not exclude other targets. The frontier is one conditional derivation, not a proof of reachability." }
    }))
}
