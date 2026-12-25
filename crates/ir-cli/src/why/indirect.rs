//! Index-only explanation. Never re-lift a second CFG to interpret a block ID.
use ir_index::IndirectReason;
use super::*;
use ir_analysis::codeptr::flow::Blocker;
use ir_index::{Completeness, FlowLoss, display::ReturnEncoding};

pub(crate) fn premise(reason: Blocker) -> &'static str {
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
        Blocker::Reentered => "The entry block has incoming control flow; entry values are not single definitions.",
        Blocker::UnsupportedWidth => "The value-flow analysis requires a 32-bit or 64-bit pointer width.",
        Blocker::NoBody => "No function body was available for value-flow analysis.",
    }
}

pub(crate) fn report(session: &mut WorkspaceSession, target: Option<&str>, site: &str,
    trace: Option<&ir_index::trace::Trace>, verify: bool) -> Result<Report, String> {
    if verify && trace.is_none_or(|t| t.trace_version != ir_index::trace::VERSION) {
        return Err("--verify requires an ir-trace v2 capture".into());
    }
    let entry = target.map(|t| session.select_entry(t, None)).transpose()?;
    let snapshot = session.report_snapshot()?;
    let block = block_selector(site);
    let pc = pc_selector(site).map(|selector| match snapshot.header.guest_abi() {
        Some(abi) if snapshot.header.semantic_contract.placement != ir_index::ImagePlacement::Unmapped =>
            Ok(GuestSite::resolve(abi, selector)?.selector()),
        _ => selector.instruction(&snapshot.header.semantic_contract.isa),
    }).transpose()?;
    if entry.is_none() && block.is_some() { return Err(format!("{site} needs a function selector; specify the owning function or use a unique site PC")); }
    let mut matching = snapshot.functions.iter().filter(|f| entry.is_none_or(|e| f.entry == e))
        .flat_map(|f| f.joined().indirect_sites.iter().flatten().map(move |row| (f, row)))
        .filter(|(_, row)| match block {
            Some(id) => row.block == Some(id.0),
            None => row.source.is_some_and(|p| pc.is_some_and(|code|
                code.pc == p.1 && code.context.is_none_or(|ctx| ctx == p.0))),
        });
    let (function, row) = matching.next().ok_or_else(|| format!("no indexed indirect site at {site}; check the recorded sites with custom-ir query INDEX --indirect-sites"))?;
    if matching.next().is_some() { return Err(format!("ambiguous indirect site {site}; specify the owning function and a unique bbN or 0xPC/ctxN")); }
    let loss = if row.completeness == Completeness::Open { FlowLoss::for_site(row, &function.joined().flow_losses) } else { None };
    let reasons = if row.completeness == Completeness::Open { function.site_rejections(row) } else { Vec::new() };
    let encoding = if row.completeness == Completeness::Open { function.site_return_encoding(row) } else { None };
    let missing = match encoding {
        Some(ReturnEncoding::Native { link_bit: Some(true) }) =>
            Some("Establish that the caller returns to Thumb mode (incoming link bit 1).".to_owned()),
        Some(ReturnEncoding::Native { link_bit: Some(false) }) =>
            Some("Establish that the caller returns to ARM mode (incoming link bit 0).".to_owned()),
        Some(ReturnEncoding::Native { link_bit: None }) =>
            Some("Prove the return frame is intact and the saved return address or link register is restored.".to_owned()),
        Some(ReturnEncoding::Machine) => None,
        None => loss.map(|l| {
            let base = premise(l.blocker);
            let is_n64 = snapshot.header.semantic_contract.isa == "mips"
                && snapshot.header.semantic_contract.placement == ir_index::ImagePlacement::Unmapped;
            if is_n64 && l.blocker == Blocker::UnvalidatedTablePrefix {
                format!(
                    "{base} N64 boot RDRAM is mutable by default; if this jump table resides in immutable rodata, re-index with --immutable-boot-rodata START..END or project.json \"immutable-boot-ranges\"."
                )
            } else {
                base.to_owned()
            }
        }),
    };
    let contract = &snapshot.header.semantic_contract;
    let library_for = |pc| contract.library_for(pc);
    let linked_table = row.evidence.linked_table.and_then(|table| {
        let library = library_for(table)?;
        let p = library.placement;
        Some(json!({"library":library.name,"image_sha1":library.sha1,"table":format!("{:#x}",p.start + (table - p.window))}))
    });
    let linked: Vec<_> = row.evidence.linked_exports.iter().filter_map(|e| {
        let library = library_for(e.entry.1)?;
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
            for stamp in &owner.joined().receiver_stamps {
                if Some(stamp.store) != writer.source || slot.vptr != Some(stamp.offset)
                    || stamp.table.checked_add_signed(slot.offset) != Some(writer.base) { continue; }
                let Some(ty) = owner.local().input_types.get(&stamp.register) else { continue };
                let Some(id) = ty.shape else { continue };
                let Some(shape) = owner.local().shapes.get(id.0 as usize) else { continue };
                layouts.push(json!({"installation":stamp,"input_type":ty.to_string(),"shape_id":id,"interior_offset":ty.offset.unwrap_or(0),
                    "shape":shape.display(id).to_string(),"observed_stamps":owner.joined().receiver_stamps}));
            }
        }
    }
    let registration = (row.reason == Some(IndirectReason::SingletonGlobalAssumingNoExternalRuntimeRegistrationOverride))
        .then_some("assuming no external runtime registration override");
    let bounded: Vec<_> = function.diagnostics().iter().filter(|s| s.starts_with("bounded-stack-access ")).collect();
    let freshness = row.evidence.fresh.as_ref().map(|proof| {
        let allocator = library_for(proof.allocator.1).map_or(proof.allocator.1, |library| {
            let p = library.placement;
            p.start + (proof.allocator.1 - p.window)
        });
        json!({"basis":"declared-contract","allocator":format!("{allocator:#x}"),"factory_depth":proof.depth,
            "fresh_unaliased":"only derived references can access this allocation; unrelated addresses and calls cannot read or write it before escape",
            "continuing_provenance":proof.fresh_except_escaped_to.as_ref().map(|_|
                "assumes only derived pointers, including publication reloads, can access the allocation through dispatch-table load; excludes independent numeric access"),
            "min_bytes":proof.min_bytes,"non_escape":if proof.fresh_except_escaped_to.is_some() {
                "confined to the listed publication cells through dispatch-table load"
            } else { "through dispatch-table load" }, "fresh_except_escaped_to":proof.fresh_except_escaped_to,
            "footprints":proof.fresh_except_escaped_to.iter().flat_map(|e| &e.calls).map(|step| {
                let fp = snapshot.functions.iter().find(|f| f.entry == step.callee).map(|f| &f.joined().transitive_globals);
                json!({"step":step,"transitive_globals":fp,"exported":library_for(step.callee.1).is_some()})
            }).collect::<Vec<_>>()})
    });
    let mut report = json!({"schema":"custom-ir-why-v1", "kind":"indirect-site", "entry":function.entry,
        "function":function.name,"image_sha1":contract.sha1,
        "contract":{"isa":contract.isa,"abi":contract.abi,"assumptions":contract.assumptions,
            "placement":contract.placement,"boot_rodata":contract.boot_rodata.iter()
                .map(|(start,end)| format!("[{start:#x},{end:#x})")).collect::<Vec<_>>()},
        "observations":[{"block":row.block, "pc":row.source.map(|p| format!("{:#x}",p.1)),
            "linked_exports":linked,"linked_table":linked_table,"object_layouts":layouts,
            "freshness":freshness,"registration_assumption":registration,"function_stack_extents":bounded,
            "installed_load":row.evidence.installed,
            "installed_return":row.evidence.installed.as_ref().and_then(|load| load.producer(snapshot)),
            "stability_premise":row.evidence.conditions.observed_vptr_stability.then_some(ir_index::InstalledLoad::PREMISE),
            "captured_premise":row.evidence.installed.as_deref().filter(|l| l.is_captured()).map(|_| ir_index::InstalledLoad::CAPTURED_PREMISE),
            "writer_accounting":row.evidence.writer_accounting.map(|accounting|json!({
                "accounting":accounting, "writers":row.evidence.writers,
                "scope":"observed code-pointer stores only; opaque or external writers may add targets"
            })),
            "evidence_completeness":{
                "installation_witnesses_coalesced":row.evidence.installation_witnesses_coalesced,
                "placement_witnesses_omitted":row.evidence.placement_witnesses_omitted,
                "scan_incomplete":row.evidence.scan_incomplete,
                "target_set_incomplete":row.evidence.target_set_incomplete
            },
            "fat_pointer":row.evidence.fat_pointer,
            "site":row,"blocker":loss.map(|l| l.blocker),"missing_premise":missing,"frontier":loss}],
        "note": if row.completeness == Completeness::Open && loss.is_none() {
            "This snapshot has no recorded value-flow derivation for the open site."
        } else { "Open and corroborated sites do not exclude other targets. The frontier is one conditional derivation, not a proof of reachability." }
    });
    if !reasons.is_empty() { report["observations"][0]["first_rejections"] = json!(reasons); }
    if let Some(trace) = trace {
        let observation = &mut report["observations"][0];
        crate::trace_audit::explain(snapshot, trace, function.entry, row, observation, verify, loss)?;
        if row.completeness == Completeness::Open && encoding.is_none() && missing.is_none() && observation["trace_consistency"] == "open" {
            observation["missing_premise"] = "Establish a static reaching definition for the observed transfer; no narrower derivation was recorded.".into();
        }
    }
    let linked_targets = ir_index::display::linked_targets(row, &function.joined().calls, &snapshot.linked_dispatch).collect();
    Ok(Report { body: report, encoding, linked_targets, shape_offsets: row.writer_uses_shape_offset(), tactics: None })
}
