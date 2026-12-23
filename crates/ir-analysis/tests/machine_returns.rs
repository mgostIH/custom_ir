use std::collections::BTreeMap;

use arch_common::{Abi, Lifter, ReturnAddress, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use arch_common::registers::mips::{MIPS, MIPS_FR1};
use arch_common::abi::O32;
use arch_common::registers::x86::LONG;
use arch_common::abi::SYSV;
use arch_x86::X86;
use ir_analysis::{
    analyze,
    discover::{DiagnosticKind, EdgeEvidence, IndirectRequest, IndirectTargets, Limits, ObservedTargetKind, ObservedTargets, discover_with_observed},
    effects::summarize,
    frame::{FrameContract, recover, recover_with_contract},
};
use ir_core::{ast::{BlockId, RegId, Term}, provenance::Address, text::parse};

#[test]
fn return_witnesses_survive_without_solver_queries_or_guards() -> Result<(), String> {
    let source = Address { context: THUMB, pc: 0x0800_0100 };
    let thumb_target = Address { context: THUMB, pc: 0x0800_0024 };
    let arm_target = Address { context: ARM, pc: 0x0800_0040 };
    let mut observed = ObservedTargets::default();
    observed.insert_witness(source, arm_target);
    observed.insert(source, thumb_target, ObservedTargetKind::ExternalEntry);
    let mut resolver = |request: IndirectRequest<'_>| -> Result<IndirectTargets, String> {
        panic!("solver queried for the known return at {:?}", request.source)
    };
    let found = discover_with_observed(&[source], &AAPCS, &[], Limits::default(), |address| {
        assert_eq!(address, source, "return witnesses are not independent roots");
        Gba.lift(Window { address, bytes: &[0x70, 0x47] }).map(Some) // bx lr
    }, Some(&mut resolver), &observed)?;
    assert_eq!(found.bodies.len(), 1);
    assert!(matches!(found.bodies[&source].function().blocks[0].term, Term::IndirectJump { .. }));
    let [diag] = found.graph.diagnostics.as_slice() else { panic!("{:?}", found.graph.diagnostics) };
    assert_eq!((diag.source, diag.target, &diag.kind), (source, None, &DiagnosticKind::MachineReturn));
    assert_eq!(found.edges().len(), 2);
    for edge in found.edges() {
        assert!(edge.evidence.is_observed());
        assert_eq!(edge.evidence, EdgeEvidence::ObservedReturn);
        assert!([arm_target, thumb_target].contains(&edge.target));
        let site = edge.analysis_site.expect("the original indirect jump survives");
        assert_eq!(found.bodies[&source].provenance()[&site][0].address, source);
    }
    let analysis = analyze(&found, &AAPCS)?;
    let effects = summarize(&found, &analysis, &AAPCS)?;
    assert!(!effects[&source].unresolved_indirect);
    assert!(effects[&source].direct_callees.is_empty());
    Ok(())
}

#[test]
fn linked_bx_from_modified_lr_still_reaches_the_resolver() -> Result<(), String> {
    let entry = Address { context: THUMB, pc: 0x0800_0100 };
    let bx = Address { pc: entry.pc + 2, ..entry };
    let mut queries = Vec::new();
    let mut resolver = |request: IndirectRequest<'_>| -> Result<IndirectTargets, String> {
        queries.push(request.source);
        Ok(IndirectTargets::default())
    };
    let found = discover_with_observed(&[entry], &AAPCS, &[], Limits::default(), |address| {
        let halfword: u16 = match address {
            a if a == entry => 0x4686, // mov lr, r0
            a if a == bx => 0x4770,    // bx lr
            _ => panic!("unexpected decode: {address:?}"),
        };
        Gba.lift(Window { address, bytes: &halfword.to_le_bytes() }).map(Some)
    }, Some(&mut resolver), &ObservedTargets::default())?;
    assert_eq!(queries, [bx]);
    assert!(found.graph.diagnostics.iter().any(|d| d.source == bx && d.kind == DiagnosticKind::ResidualIndirect));
    assert!(!found.graph.diagnostics.iter().any(|d| d.kind == DiagnosticKind::MachineReturn));
    Ok(())
}

fn gba_return(save: &str, load_opcode: &str, mode: &str, masks: &str) -> String {
    format!("fn @gba(%other: bv32) -> () {{
        entry:
          %sp: bv32 = read_reg[13, bv32]
          %lr: bv32 = read_reg[14, bv32]
          %slot: bv32 = sub %sp, 4:bv32
          {save}
          {load_opcode}
          write_reg[1, bv32] %raw
          %bit: bv1 = extract[0, bv1] %raw
          %ctx: bv32 = zext[bv32] %bit
          %mask: bv32 = select {masks}
          %target: bv32 = and %raw, %mask
          indirect_jump {mode}, %target
    }}")
}

#[test]
fn interwork_requires_preserved_link_payload_and_the_matching_mode_mask() -> Result<(), String> {
    const SAVE: &str = "write_mem[bv32, le, align=4] %slot, %lr";
    const LOAD: &str = "%raw: bv32 = read_mem[bv32, le, align=4] %slot";
    const MASKS: &str = "%bit, 0xfffffffe:bv32, 0xfffffffc:bv32";
    let f = parse(&gba_return(SAVE, LOAD, "%ctx", MASKS))?;
    assert_eq!(recover(&f, &AAPCS)?.machine_returns[&BlockId(0)].scratch, Some(RegId(1)));
    let leaf = Address { context: THUMB, pc: 0x1000 };
    let parent = Address { context: THUMB, pc: 0x2000 };
    let caller = parse("fn @parent() -> () { entry: call 1:bv32, 4096:bv32, next
        next: %after: bv32 = read_reg[1, bv32]
        ret }")?;
    let analysis = analyze(&BTreeMap::from([(leaf,f.clone()), (parent,caller)]), &AAPCS)?;
    assert!(!analysis.signatures[&leaf].outputs.contains_key(&RegId(1)));
    assert!(!analysis.signatures[&parent].inputs.contains_key(&RegId(1)));
    assert!(recover(&f, &Abi { return_address: ReturnAddress::None, ..AAPCS })?.machine_returns.is_empty());
    for (save, load, mode, masks) in [
        ("", LOAD, "%ctx", MASKS), // The local slot is not initialized with the entry value.
        ("write_mem[bv32, le, align=4] %slot, %other", LOAD, "%ctx", MASKS),
        ("write_mem[bv32, le, align=4] %slot, %lr\nwrite_mem[bv8, le, align=1] %slot, 1:bv8", LOAD, "%ctx", MASKS),
        ("write_mem[bv32, le, align=4] %slot, %lr\nwrite_mem[bv32, le, align=4] %other, %slot\nwrite_mem[bv32, le, align=4] %other, 0:bv32", LOAD, "%ctx", MASKS),
        (SAVE, "%raw: bv32 = read_mem[bv32, be, align=4] %slot", "%ctx", MASKS),
        (SAVE, LOAD, "1:bv32", MASKS),
        (SAVE, LOAD, "%ctx", "%bit, 0xfffffffc:bv32, 0xfffffffe:bv32"),
        ("write_reg[14, bv32] %other", "%raw: bv32 = read_reg[14, bv32]", "%ctx", MASKS),
        ("barrier[fence]", "%raw: bv32 = read_reg[14, bv32]", "%ctx", MASKS),
        ("", "%raw: bv32 = read_reg[0, bv32]", "%ctx", MASKS),
    ] {
        let f = parse(&gba_return(save, load, mode, masks))?;
        assert!(recover(&f, &AAPCS)?.machine_returns.is_empty(), "{f}");
    }
    let published = parse(&gba_return(&format!("{SAVE}\nwrite_mem[bv32, le, align=4] %other, %slot"), LOAD, "%ctx", MASKS))?;
    assert_eq!(recover(&published, &AAPCS)?.machine_returns.len(), 1);
    assert!(recover_with_contract(&published, &AAPCS, FrameContract::StrictFlatMemory)?.machine_returns.is_empty());
    let f = parse(&gba_return(&format!("{SAVE}\nwrite_mem[bv32, le, align=4] %other, 6:bv32"), LOAD, "%ctx", MASKS))?;
    assert!(recover_with_contract(&f, &AAPCS, FrameContract::StrictFlatMemory)?.machine_returns.is_empty());
    Ok(())
}

#[test]
fn stack_return_requires_entry_slot_and_stack_pop() -> Result<(), String> {
    let address = Address { context: LONG, pc: 0x1000 };
    let lifted = X86.lift(Window { address, bytes: &[0xc3] })?;
    assert_eq!(recover(&lifted.function, &SYSV)?.machine_returns.len(), 1);
    let body = |delta, written: &str, advance, context| parse(&format!("fn @not_ret(%unknown: bv64) -> () {{
            entry:
              %sp: bv64 = read_reg[4, bv64]
              %slot: bv64 = add %sp, {delta}:bv64
              {written}
              %target: bv64 = read_mem[bv64, le, align=8] %slot
              %next: bv64 = add %sp, {advance}:bv64
              write_reg[4, bv64] %next
              indirect_jump {context}:bv32, %target
        }}"));
    for (delta, written, advance, context, reason) in [
        (8, "", 8, 0, "no_web"),
        (0, "write_mem[bv64, le, align=8] %slot, 1:bv64", 8, 0, "no_web"),
        (0, "write_mem[bv8, le, align=1] %slot, 1:bv8", 8, 0, "overlap"),
        (0, "", 0, 0, "wrong_exit_sp"),
        (0, "", 8, 1, "wrong_context"),
    ] {
        let f = body(delta, written, advance, context)?;
        let frame = recover(&f, &SYSV)?;
        assert!(frame.machine_returns.is_empty(), "{f}");
        assert_eq!(frame.return_rejections[&BlockId(0)].as_str(), reason, "{f}");
    }
    // The slot the call pushed is private under the frame contract: a store
    // through an unrelated pointer leaves it. Without that contract it may not.
    let f = body(0, "write_mem[bv64, le, align=8] %unknown, 1:bv64", 8, 0)?;
    assert_eq!(recover(&f, &SYSV)?.machine_returns.len(), 1, "{f}");
    assert!(recover_with_contract(&f, &SYSV, FrameContract::StrictFlatMemory)?.machine_returns.is_empty(), "{f}");
    // A call made with SP above entry SP: the callee's frame covers the slot.
    let around_call = |before: &str, after: &str| parse(&format!("fn @around() -> () {{
            entry:
              %sp: bv64 = read_reg[4, bv64]
              %moved: bv64 = {before}
              write_reg[4, bv64] %moved
              call 0:bv32, 8192:bv64, back
            back:
              %sp2: bv64 = read_reg[4, bv64]
              %restored: bv64 = {after}
              write_reg[4, bv64] %restored
              %sp3: bv64 = read_reg[4, bv64]
              %target: bv64 = read_mem[bv64, le, align=8] %sp3
              %next: bv64 = add %sp3, 8:bv64
              write_reg[4, bv64] %next
              indirect_jump 0:bv32, %target
        }}"));
    let below = around_call("sub %sp, 40:bv64", "add %sp2, 32:bv64")?;
    assert_eq!(recover(&below, &SYSV)?.machine_returns.len(), 1, "{below}");
    let above = around_call("add %sp, 16:bv64", "sub %sp2, 24:bv64")?;
    assert!(recover(&above, &SYSV)?.machine_returns.is_empty(), "{above}");
    assert_eq!(recover(&above, &SYSV)?.return_rejections[&BlockId(1)], ir_analysis::frame::ReturnRejection::FloorAboveSlot);
    let conflict = around_call("sub %sp, 40:bv64\nwrite_reg[7, bv64] %sp", "add %sp2, 32:bv64")?;
    let frame = recover(&conflict, &SYSV)?;
    assert_eq!(frame.return_rejections[&BlockId(1)], ir_analysis::frame::ReturnRejection::ArgumentConflict);
    assert_eq!(frame.return_escape, Some((ir_analysis::frame::ReturnRejection::CallArgument, ir_core::provenance::Site::Term(BlockId(0)))));
    Ok(())
}

#[test]
fn fixed_link_return_requires_entry_value_and_current_mode() -> Result<(), String> {
    for (context, reg, altered, expected) in [(MIPS, 31, false, true), (MIPS, 25, false, false),
        (MIPS_FR1, 31, false, false), (MIPS, 31, true, false)] {
        let update = if altered { "write_reg[31, bv64] %other" } else { "" };
        let f = parse(&format!("fn @link(%other: bv64) -> () {{
          entry:
            {update}
            %target: bv64 = read_reg[{reg}, bv64]
            indirect_jump {}:bv32, %target
        }}", context.0))?;
        let addr = Address { context: MIPS, pc: 0x1000 };
        let analysis = analyze(&BTreeMap::from([(addr, f)]), &O32)?;
        assert_eq!(analysis.frames[&addr].machine_returns.contains_key(&BlockId(0)), expected);
    }
    Ok(())
}

#[test]
fn preserved_register_reporting_keeps_real_reads_and_nonrestoring_writes() -> Result<(), String> {
    let addr = Address { context: ARM, pc: 0x1000 };
    for (body, read, write, preserved) in [
        ("", false, false, true),
        ("write_reg[4, bv32] 55:bv32", false, true, true),
        ("write_mem[bv32, le, align=4] 100:bv32, %entry", true, false, true),
        ("write_mem[bv32, le, align=4] %slot, 55:bv32", true, true, false),
    ] {
        let f = parse(&format!("fn @save() -> () {{
          entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 4:bv32
            %entry: bv32 = read_reg[4, bv32]
            write_mem[bv32, le, align=4] %slot, %entry
            {body}
            %value: bv32 = read_mem[bv32, le, align=4] %slot
            write_reg[4, bv32] %value
            ret
        }}"))?;
        let fs = BTreeMap::from([(addr, f)]);
        let analysis = analyze(&fs, &AAPCS)?;
        let summary = summarize(&fs, &analysis, &AAPCS)?;
        let effect = &summary[&addr];
        assert_eq!(effect.preserved_registers.contains(&RegId(4)), preserved, "{body}");
        assert_eq!(effect.register_inputs.contains(&RegId(4)), read, "{body}");
        assert_eq!(effect.register_outputs.contains(&RegId(4)), write, "{body}");
    }
    Ok(())
}

#[test]
fn return_scratch_filter_is_specific_to_the_proved_exit() -> Result<(), String> {
    let body = "fn @two_results(%cond: bv1) -> () {
        entry:
          br_if %cond, saved, normal
        saved:
          %sp: bv32 = read_reg[13, bv32]
          %lr: bv32 = read_reg[14, bv32]
          %slot: bv32 = sub %sp, 4:bv32
          write_mem[bv32, le, align=4] %slot, %lr
          %raw: bv32 = read_mem[bv32, le, align=4] %slot
          write_reg[1, bv32] %raw
          %bit: bv1 = extract[0, bv1] %raw
          %ctx: bv32 = zext[bv32] %bit
          %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
          %target: bv32 = and %raw, %mask
          indirect_jump %ctx, %target
        normal:
          write_reg[1, bv32] 55:bv32
          ret
    }";
    let addr = Address { context: THUMB, pc: 0x1000 };
    let caller = Address { context: THUMB, pc: 0x2000 };
    let result = analyze(&BTreeMap::from([(addr, parse(body)?)]), &AAPCS)?;
    assert_eq!(result.frames[&addr].machine_returns[&BlockId(1)].scratch, Some(RegId(1)));
    assert!(result.signatures[&addr].outputs.contains_key(&RegId(1)));

    // On the other return the scratch register is untouched. Its possible
    // clobber remains hidden as a data port, but not as a value-flow fact.
    let functions = BTreeMap::from([
        (addr, parse(&body.replace("write_reg[1, bv32] 55:bv32", ""))?),
        (caller, parse("fn @outer() -> () {
            entry:
                %pointer: bv32 = read_mem[bv32, le, align=4] 8192:bv32
                write_reg[1, bv32] %pointer
                call 1:bv32, 4096:bv32, next
            next:
                %r1: bv32 = read_reg[1, bv32]
                %field: bv32 = add %r1, 8:bv32
                %byte: bv8 = read_mem[bv8, le, align=1] %field
                ret
        }")?),
    ]);
    let result = analyze(&functions, &AAPCS)?;
    assert!(!result.signatures[&addr].outputs.contains_key(&RegId(1)));
    assert!(result.closed_writes[&addr].contains(&RegId(1)));
    let effects = summarize(&functions, &result, &AAPCS)?;
    assert!(effects[&caller].unknown_memory_read);
    assert!(ir_analysis::globals::aggregate(&result, &functions, &effects).pointer_cells.is_empty());
    Ok(())
}

#[test]
fn fixed_mode_return_requires_the_actual_link_token_and_unaliased_save() -> Result<(), String> {
    let thumb = |pc| Address { context: THUMB, pc };
    let (leaf, wrapper, caller) = (thumb(0x1000), thumb(0x2000), thumb(0x3000));
    let outer = parse("fn @caller() -> () {
        entry:
            %ptr: bv32 = read_mem[bv32, le, align=4] 16384:bv32
            write_reg[4, bv32] %ptr
            call 1:bv32, 8192:bv32, next
        next:
            %r4: bv32 = read_reg[4, bv32]
            %field: bv32 = add %r4, 8:bv32
            %value: bv8 = read_mem[bv8, le, align=1] %field
            ret
    }")?;
    for (token_write, slot_store, normalization, kept) in [
        ("write_reg[14, bv32] 0x2005:bv32", "", "0xfffffffe", true),
        ("", "", "0xfffffffe", false),
        ("write_reg[4, bv32] 0x2005:bv32", "", "0xfffffffe", false),
        ("write_reg[14, bv32] 0x2004:bv32", "", "0xfffffffe", false),
        ("write_reg[14, bv32] 0x2005:bv32", "", "0xfffffffc", false),
        ("write_reg[14, bv32] 0x2005:bv32", "write_mem[bv8, le, align=1] %slot, 7:bv8", "0xfffffffe", false),
    ] {
        let leaf_body = parse(&format!("fn @leaf() -> () {{
            entry:
                %sp: bv32 = read_reg[13, bv32]
                %lr: bv32 = read_reg[14, bv32]
                %slot: bv32 = sub %sp, 4:bv32
                write_mem[bv32, le, align=4] %slot, %lr
                {slot_store}
                %entry4: bv32 = read_reg[4, bv32]
                write_reg[4, bv32] 7:bv32
                %saved: bv32 = read_mem[bv32, le, align=4] %slot
                write_reg[4, bv32] %entry4
                %target: bv32 = and %saved, {normalization}:bv32
                indirect_jump 1:bv32, %target
        }}"))?;
        let middle = parse(&format!("fn @wrapper() -> () {{
            entry:
                {token_write}
                call 1:bv32, 4096:bv32, done
            done:
                ret
        }}"))?;
        let functions = BTreeMap::from([(leaf, leaf_body), (wrapper, middle), (caller, outer.clone())]);
        let analysis = analyze(&functions, &AAPCS)?;
        assert!(analysis.frames[&leaf].machine_returns.is_empty());
        assert!(!analysis.preserves_at_call(leaf, RegId(4)), "unchecked head");
        assert_eq!(analysis.preserves_at_call(wrapper, RegId(4)), kept, "{token_write}, {slot_store}");
        let effects = summarize(&functions, &analysis, &AAPCS)?;
        assert!(effects[&leaf].unresolved_indirect && effects[&leaf].unknown_memory_write);
        assert_eq!(effects[&wrapper].unresolved_indirect, !kept);
        let globals = ir_analysis::globals::aggregate(&analysis, &functions, &effects);
        let cell = ir_analysis::globals::CellKey { address: 16384, width: ir_core::ast::Width::B32 };
        assert_eq!(globals.pointer_cells.get(&cell)
            .is_some_and(|p| p.fields.contains_key(&(8, ir_core::ast::Width::B8))), kept);
    }
    Ok(())
}
