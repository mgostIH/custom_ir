use std::{collections::BTreeMap, sync::Arc};

use arch_common::abi::AAPCS;
use ir_analysis::{view::IrView, frame::FrameContract, mem2reg::promote, view};
use ir_core::{ast::*, provenance::{Address, Provenance, Site, SourceInst}, text::parse};
use ir_eval::{Executable, Exit, memory::Ram};

fn word(value: u64) -> Bits {
    Bits::from_u64(Width::B32, value)
}

fn ram() -> Ram {
    Ram { base: 0x1000, bytes: vec![0x5a; 0x200], regs: BTreeMap::from([(RegId(13), word(0x1100))]) }
}

fn memory_count(f: &Function) -> usize {
    f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i.op, Op::ReadMem(_) | Op::WriteMem(_))).count()
}

fn run(f: &Function, args: &[Bits]) -> Result<Exit, String> {
    // Machine fuel counts instructions and terminators, not block entries.
    Executable::new(f)?.start(args)?.run(&mut ram(), 128)
}

fn sources(f: &Function) -> Provenance {
    f.blocks.iter().enumerate().flat_map(|(id, block)| {
        let block_id = BlockId(id as u32);
        (0..block.insts.len()).map(move |i| Site::Inst(block_id, i)).chain([Site::Term(block_id)])
    }).enumerate().map(|(i, site)| {
        (site, Arc::from([SourceInst {
            address: Address { context: ContextId(0), pc: 0x800_0000 + 2 * i as u64 },
            bytes: Box::new([1, 2]),
        }]))
    }).collect()
}

#[test]
fn diamond_phi_preserves_surviving_source_identity() -> Result<(), String> {
    let before = parse("fn @diamond(%choose: bv1, %left: bv32, %right: bv32) -> bv32 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            br_if %choose, lhs, rhs
        lhs:
            write_mem[bv32, le, align=4] %slot, %left
            jump join(1:bv32)
        rhs:
            write_mem[bv32, le, align=4] %slot, %right
            jump join(2:bv32)
        join(%tag: bv32):
            %reload: bv32 = read_mem[bv32, le, align=4] %slot
            write_mem[bv32, le, align=4] 0x1000:bv32, %reload
            %result: bv32 = add %reload, %tag
            ret %result
    }")?;
    let map = sources(&before);
    let after = before.clone();
    let product = promote(ir_passes::VerifiedBody::canonical(after, map.clone())?, &AAPCS)?;
    use ir_passes::SiteStatus::{Elided, Preserved, Rewritten};
    let slot = Site::Inst(BlockId(0), 1);
    assert_eq!(product.sites.get(slot), Some(Preserved(slot)));
    assert_eq!(product.sites.get(Site::Inst(BlockId(3), 0)), Some(Elided));
    let result = Site::Inst(BlockId(3), 2);
    let Some(Rewritten(Site::Inst(block, i))) = product.sites.get(result) else {
        return Err("lost aliased pure result during cleanup".into());
    };
    assert_eq!(product.body.function().blocks[block.0 as usize].insts[i].op, Op::Binary(Binary::Add));
    let (after, promoted) = product.body.into_parts();
    assert_eq!(memory_count(&after), 1);
    assert!(after.blocks.iter().any(|b| b.params.len() == 2 && b.params[0] == before.blocks[3].params[0]));
    let edges: Vec<_> = after.blocks.iter().flat_map(|b| b.term.edges()).map(|e| &e.args).collect();
    assert!(edges.iter().any(|args| args.as_slice() == [Operand::Imm(word(1)), Operand::Value(before.params[1].id)]));
    assert!(edges.iter().any(|args| args.as_slice() == [Operand::Imm(word(2)), Operand::Value(before.params[2].id)]));
    let store = promoted.iter().find(|&(&site, _)| match site {
        Site::Inst(b, i) => matches!(after.blocks[b.0 as usize].insts[i].op, Op::WriteMem(_)),
        Site::Term(_) => false,
    }).ok_or("lost surviving store witness")?.1;
    assert!(Arc::ptr_eq(&map[&Site::Inst(BlockId(3), 1)], store));
    let exit = BlockId(after.blocks.iter().position(|b| matches!(b.term, Term::Return(_))).ok_or("lost return")? as u32);
    assert!(Arc::ptr_eq(&map[&Site::Term(BlockId(3))], &promoted[&Site::Term(exit)]));
    for (choose, want) in [(0, 29), (1, 12)] {
        let args = [Bits::from_u64(Width::B1, choose), word(11), word(27)];
        assert_eq!(run(&after, &args)?, Exit::Return(vec![word(want)]));
        assert_eq!(run(&after, &args)?, run(&before, &args)?);
    }
    Ok(())
}

#[test]
fn loop_phis_and_existing_arguments_advance_in_parallel() -> Result<(), String> {
    let before = parse("fn @cycle(%n: bv32) -> (bv32, bv32, bv32, bv32) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %a: bv32 = sub %sp, 16:bv32
            %b: bv32 = add %a, 4:bv32
            write_reg[13, bv32] %a
            write_mem[bv32, le, align=4] %a, 3:bv32
            write_mem[bv32, le, align=4] %b, 7:bv32
            jump spin(%n, 11:bv32, 13:bv32)
        spin(%remaining: bv32, %left: bv32, %right: bv32):
            %x: bv32 = read_mem[bv32, le, align=4] %a
            %y: bv32 = read_mem[bv32, le, align=4] %b
            %zero: bv1 = eq %remaining, 0:bv32
            br_if %zero, exit, latch
        latch:
            %next: bv32 = sub %remaining, 1:bv32
            write_mem[bv32, le, align=4] %a, %y
            write_mem[bv32, le, align=4] %b, %x
            %route: bv1 = eq %x, 3:bv32
            br_if %route, spin(%next, %right, %left), spin(%next, %left, %right)
        exit:
            ret %x, %y, %left, %right
    }")?;
    let after = before.clone();
    let (after, sources) = promote(ir_passes::VerifiedBody::canonical(after, Provenance::new())?, &AAPCS)?.body.into_parts();
    assert!(sources.is_empty());
    assert_eq!(memory_count(&after), 0);
    let header = BlockId(after.blocks.iter().position(|b| b.params.len() == 5).ok_or("missing promoted loop phis")? as u32);
    let carried: Vec<_> = after.blocks.iter().find_map(|block| {
        let Term::BranchIf { yes, no, .. } = &block.term else { return None };
        (yes.block == header && no.block == header).then(|| [&yes.args[3..], &no.args[3..]])
    }).ok_or("missing parallel backedges")?.into_iter().collect();
    assert_eq!(carried[0], carried[1], "each parallel edge must carry the new values");
    for n in 0..8 {
        assert_eq!(run(&after, &[word(n)])?, run(&before, &[word(n)])?);
    }
    Ok(())
}

#[test]
fn calls_capture_private_phi_arguments_before_resumption() -> Result<(), String> {
    let before = parse("fn @call_phi(%cond: bv1) -> bv32 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            br_if %cond, do_call, direct
        do_call:
            write_mem[bv32, le, align=4] %slot, 23:bv32
            call 0:bv32, 0x2000:bv32, join(5:bv32)
        direct:
            write_mem[bv32, le, align=4] %slot, 29:bv32
            jump join(7:bv32)
        join(%arg: bv32):
            %reload: bv32 = read_mem[bv32, le, align=4] %slot
            %result: bv32 = add %reload, %arg
            ret %result
    }")?;
    let mut after = before.clone();
    after = promote(ir_passes::VerifiedBody::canonical(after, Provenance::new())?, &AAPCS)?.body.into_parts().0;
    assert_eq!(memory_count(&after), 0);
    let call = Exit::Call(Address { context: ContextId(0), pc: 0x2000 });
    for f in [&before, &after] {
        let executable = Executable::new(f)?;
        let mut machine = executable.start(&[Bits::from_u64(Width::B1, 1)])?;
        let mut env = ram();
        assert_eq!(machine.run(&mut env, 64)?, call);
        env.regs.insert(RegId(0), word(999)); // Caller-saved state is not the SSA spill.
        assert_eq!(machine.run(&mut env, 64)?, Exit::Return(vec![word(28)]));
        assert_eq!(run(f, &[Bits::from_u64(Width::B1, 0)])?, Exit::Return(vec![word(36)]));
    }
    Ok(())
}

#[test]
fn retains_real_entry_read_but_promotes_a_disjoint_later_web() -> Result<(), String> {
    let before = parse("fn @entry_version(%new: bv32) -> (bv32, bv32) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            %incoming: bv32 = read_mem[bv32, le, align=4] %slot
            write_mem[bv32, le, align=4] %slot, %new
            %after: bv32 = read_mem[bv32, le, align=4] %slot
            ret %incoming, %after
    }")?;
    let map = sources(&before);
    let after = before.clone();
    let (after, renumbered) = promote(ir_passes::VerifiedBody::canonical(after, map.clone())?, &AAPCS)?.body.into_parts();
    assert_eq!(memory_count(&after), 1);
    let observed = renumbered.iter().find(|&(&site, _)| match site {
        Site::Inst(b, i) => matches!(after.blocks[b.0 as usize].insts[i].op, Op::ReadMem(_)),
        Site::Term(_) => false,
    }).ok_or("lost incoming memory witness")?.1;
    assert!(Arc::ptr_eq(observed, &map[&Site::Inst(BlockId(0), 3)]));
    assert_eq!(run(&after, &[word(19)])?, Exit::Return(vec![word(0x5a5a_5a5a), word(19)]));
    Ok(())
}

#[test]
fn refuses_ineligible_memory_webs() -> Result<(), String> {
    for (offset, intermediate, read, last) in [
        ("0", "", "read_mem[bv32, le, align=4]", "ret %reload"), // incoming storage
        ("6", "", "read_mem[bv32, le, align=4]", "ret %reload"), // offset alignment
        ("16", "", "read_mem[bv32, le, align=16]", "ret %reload"), // ABI alignment
        ("16", "", "read_mem[bv32, be, align=4]", "ret %reload"), // endian mismatch
        ("16", "write_mem[bv16, le, align=2] %slot, 2:bv16", "read_mem[bv32, le, align=4]", "ret %reload"),
        ("16", "write_mem[bv32, le, align=4] 0x1000:bv32, %slot", "read_mem[bv32, le, align=4]", "ret %reload"),
        ("16", "", "read_mem[bv32, le, align=4]", "trap[unimplemented]\n trap_exit[unimplemented]"),
    ] {
        let f = parse(&format!("fn @untouched(%value: bv32) -> bv32 {{
            entry:
                %sp: bv32 = read_reg[13, bv32]
                %slot: bv32 = sub %sp, {offset}:bv32
                write_reg[13, bv32] %slot
                write_mem[bv32, le, align=4] %slot, %value
                {intermediate}
                %reload: bv32 = {read} %slot
                {last}
        }}"))?;
        let original = f.clone();
        let map = sources(&f);
        let (f, result) = promote(ir_passes::VerifiedBody::canonical(f, map.clone())?, &AAPCS)?.body.into_parts();
        assert_eq!(result, map);
        assert_eq!(f, original);
    }
    let mut f = parse("fn @partial(%set: bv1) -> bv32 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            br_if %set, store, join
        store:
            write_mem[bv32, le, align=4] %slot, 5:bv32
            jump join
        join:
            %reload: bv32 = read_mem[bv32, le, align=4] %slot
            ret %reload
    }")?;
    let original = f.clone();
    f = promote(ir_passes::VerifiedBody::canonical(f, Provenance::new())?, &AAPCS)?.body.into_parts().0;
    assert_eq!(f, original, "do not invent an entry value along an uninitialized edge");
    Ok(())
}

#[test]
fn strict_flat_view_cannot_drop_a_store_observed_by_an_unrelated_read() -> Result<(), String> {
    let f = parse("fn @alias(%other: bv32) -> (bv32, bv32) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, 41:bv32
            %observed: bv32 = read_mem[bv32, le, align=4] %other
            %own: bv32 = read_mem[bv32, le, align=4] %slot
            ret %observed, %own
    }")?;
    let private = IrView::Clean { packs: Default::default(), private_stack: true };
    assert!(view::prepare(&f, &Provenance::new(), &AAPCS, FrameContract::StrictFlatMemory, private).is_err());
    let mut promoted = f.clone();
    promoted = promote(ir_passes::VerifiedBody::canonical(promoted, Provenance::new())?, &AAPCS)?.body.into_parts().0;
    assert_eq!(memory_count(&promoted), 1);
    assert_eq!(run(&f, &[word(0x1000)])?, run(&promoted, &[word(0x1000)])?);
    // The strict-flat execution observes the spill through a function input, which is
    // exactly why the opt-in private frame disjointness contract is required for reads.
    let alias = [word(0x10f0)];
    assert_eq!(run(&f, &alias)?, Exit::Return(vec![word(41), word(41)]));
    assert_ne!(run(&f, &alias)?, run(&promoted, &alias)?);
    Ok(())
}

#[test]
fn rejects_stale_source_indices_without_mutating_the_function() -> Result<(), String> {
    let f = parse("fn @source() -> () { entry: ret }")?;
    let original = f.clone();
    let mut map = sources(&f);
    let bundle = map[&Site::Term(BlockId(0))].clone();
    map.insert(Site::Inst(BlockId(0), 0), bundle);
    assert!(ir_passes::VerifiedBody::canonical(f.clone(), map).expect_err("invalid provenance site").contains("out of bounds"));
    assert_eq!(f, original);
    Ok(())
}
