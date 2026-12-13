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
    let linked: Vec<_> = row.evidence.linked_exports.iter().filter_map(|e| {
        let library = contract.linked_exports.iter().find(|lib| {
            let p = lib.placement;
            e.entry.1.checked_sub(p.window).is_some_and(|off| off < p.end - p.start)
        })?;
        let p = library.placement;
        let native = |pc: u64| pc.checked_sub(p.window).filter(|off| *off < p.end - p.start).map(|off| format!("{:#x}", p.start + off));
        Some(json!({"library":library.name,"image_sha1":library.sha1,"binding":e.binding,
            "export":native(e.entry.1),"writer":native(e.stamp.writer.1),"store":native(e.stamp.store.1),
            "vtable":native(e.stamp.table),"returned":e.stamp.returned,"register":e.stamp.register,"offset":e.stamp.offset}))
    }).collect();
    let mut layouts = Vec::new();
    if let Some(slot) = row.evidence.slot {
        for writer in &row.evidence.writers {
            let Some(owner) = snapshot.functions.iter().find(|f| f.entry == writer.function) else { continue };
            for stamp in &owner.receiver_stamps {
                if Some(stamp.store) != writer.source || slot.table(writer.base) != stamp.table { continue; }
                let Some(ty) = owner.input_types.get(&stamp.register) else { continue };
                let Some(id) = ty.rsplit_once(" -> S").and_then(|(_, n)| n.parse::<usize>().ok()) else { continue };
                let Some(shape) = owner.shapes.get(id) else { continue };
                layouts.push(json!({"installation":stamp,"input_type":ty,"shape":shape,"observed_stamps":owner.receiver_stamps}));
            }
        }
    }
    let registration = (row.reason.as_deref() == Some("singleton_global_assuming_no_external_runtime_registration_override"))
        .then_some("assuming no external runtime registration override");
    let bounded: Vec<_> = function.diagnostics.iter().filter(|s| s.starts_with("bounded-stack-access ")).collect();
    Ok(json!({"schema":"custom-ir-why-v1", "kind":"indirect-site", "entry":function.entry,
        "function":function.name,"image_sha1":contract.sha1,
        "contract":{"isa":contract.isa,"abi":contract.abi,"assumptions":contract.assumptions},
        "observations":[{"block":row.block, "pc":row.source.map(|p| format!("{:#x}",p.1)),
            "linked_exports":linked,"object_layouts":layouts,"registration_assumption":registration,"function_stack_extents":bounded,
            "site":row,"blocker":loss.as_ref().map(|l| l.blocker),"missing_premise":missing,"frontier":loss}],
        "note": if row.completeness == Completeness::Open && loss.is_none() {
            "This snapshot has no recorded value-flow derivation for the open site."
        } else { "Open and corroborated sites do not exclude other targets. The frontier is one conditional derivation, not a proof of reachability." }
    }))
}
