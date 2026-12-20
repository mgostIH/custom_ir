//! Phase 2 admission and diagnostics for rejected factory or constructor proofs.
use super::*;
use super::super::pipeline::ResolverResult;
use ir_analysis::codeptr::flow::fresh::Rejection;
use std::fmt::Write;

// An auxiliary Phase 1 scan cap leaves an Open site with no targets. An
// independent Phase 2 resolution can still run there, unlike after a hard
// cap or on a Corroborated row with any cap.
pub(super) fn flow_admission(row: &IndirectRecord) -> ResolverResult<(), BudgetKind> {
    if row.completeness == Completeness::Exhaustive {
        return ResolverResult::Inapplicable;
    }
    let enforce_limit = row.completeness != Completeness::Open
        || matches!(row.reason, Some(IndirectReason::JoinBudgetCapped | IndirectReason::TargetBudgetCapped))
        || row.evidence.target_set_incomplete
        || row.evidence.placement_witnesses_omitted != 0;
    if enforce_limit && let Some(reason) = admission_limit(row) {
        ResolverResult::Blocked(reason)
    } else {
        ResolverResult::Resolved(())
    }
}

pub(super) fn candidate(body: &Body) -> Option<At> {
    body.exits.iter().find_map(|&exit| {
        let path = body.conditional.get(&At::end(exit))?;
        let Base::Result(block, _) = path.base else { return None };
        Some(At::end(block))
    }).or_else(|| body.direct_tails.first().copied().map(At::end))
}

pub(super) fn helper_body(item: &JoinedEntry) -> Result<&Body, FactoryRejection> {
    let row = &item.analysis;
    let body = item.flow.as_ref().ok_or(FactoryRejection::Body(item.flow_rejection))?;
    if row.failure().is_some() { Err(FactoryRejection::LoadFailure) }
    else if row.local().unmodeled_here { Err(FactoryRejection::LoadUnmodeled) }
    else if row.machine().effects.host_observer { Err(FactoryRejection::LoadHostObserver) }
    else if row.local().direct_inputs_incomplete { Err(FactoryRejection::InputsIncomplete) }
    else if row.local().effects_mode.is_some() || row.transfers().returns_mode.is_some() { Err(FactoryRejection::ModeDependent) }
    else if row.local().proved_receipt { Err(FactoryRejection::ProvedReceipt) }
    else if row.joined().declared_here { Err(FactoryRejection::DeclaredBody) }
    else if body.exits.is_empty() { Err(FactoryRejection::NoExit) }
    else if body.blocks.len() > 512 { Err(FactoryRejection::Body(FlowRejection::BlocksLimit)) }
    else { Ok(body) }
}

fn observer(line: &mut String, item: &JoinedEntry, catalog: &[JoinedEntry], indices: &BTreeMap<Address, usize>) {
    let row = &item.analysis;
    if let Some(site) = row.local().unknown_sites.read.iter().chain(&row.local().unknown_sites.write)
        .filter(|s| matches!(s.cause, crate::UnknownCause::UnknownCall | crate::UnknownCause::UnresolvedTransfer | crate::UnknownCause::UnmodeledInstruction))
        .min_by_key(|s| (s.block, s.op, s.cause)) {
        let _ = write!(line, " observer={} bb{}", site.cause.as_str(), site.block);
        if let Some(pc) = site.source { let _ = write!(line, " pc={pc}"); }
        if let Some((_, target)) = item.direct.iter().find(|(b, _)| b.0 == site.block) {
            let _ = write!(line, " target={:#x}", target.pc);
        }
        return;
    }
    if let Some(&(block, target)) = item.direct.iter().find(|(_, a)| indices.get(a).is_some_and(|&i| catalog[i].analysis.machine().effects.host_observer)) {
        let _ = write!(line, " observer=callee bb{} target={:#x}", block.0, target.pc);
        return;
    }
    let flags = &row.machine().effects;
    let cause = if row.local().unmodeled { "unmodeled" } else if flags.unresolved_indirect { "unresolved_transfer" }
        else if flags.unknown_call { "unknown_call" } else if flags.barrier { "barrier" }
        else if flags.device_read || flags.device_write { "device_access" } else if flags.trap { "trap" }
        else if flags.arch_host_observer { "architectural" } else { "opaque_effect" };
    let _ = write!(line, " observer={cause}");
}

pub(super) fn describe(lane: &str, reject: Rejection, catalog: &[JoinedEntry], indices: &BTreeMap<Address, usize>) -> String {
    let Rejection { owner, at, reason, callee } = reject;
    let mut line = format!("{lane} {reason} owner={:#x} bb{}", owner.pc, at.block.0);
    if at.index != usize::MAX { let _ = write!(line, ":{}", at.index); }
    if let Some(block) = indices.get(&owner).and_then(|&i| catalog[i].flow.as_ref()).and_then(|b| b.blocks.get(at.block.0 as usize)) {
        let pc = if at.index == usize::MAX { block.call_source }
            else { block.stores.iter().find(|s| s.index == at.index).and_then(|s| s.source) };
        if let Some(pc) = pc { let _ = write!(line, " pc={:#x}", pc.pc); }
    }
    if let Some(callee) = callee { let _ = write!(line, " callee={:#x}", callee.pc); }
    if matches!(reason, FactoryRejection::LoadHostObserver | FactoryRejection::ConstructorHostObserver)
        && let Some(&i) = indices.get(&callee.unwrap_or(owner)) {
        observer(&mut line, &catalog[i], catalog, indices);
    }
    line
}
