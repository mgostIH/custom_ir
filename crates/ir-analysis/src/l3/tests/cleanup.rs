use super::*;

fn run_calls(
    f: &Function, args: &[Bits], env: &mut Probe, callees: &BTreeMap<Address, Function>,
) -> Result<(Exit, Vec<Address>), String> {
    let executable = Executable::new(f)?;
    let mut machine = executable.start(args)?;
    let mut calls = Vec::new();
    for _ in 0..=callees.len() {
        let exit = machine.run(env, 256)?;
        let Exit::Call(target) = exit else { return Ok((exit, calls)); };
        let lr = env.regs.get(&arch_gba::LR).map(Bits::low_u64);
        match run(&callees[&target], env)? {
            Exit::Return(values) if values.is_empty() => {}
            Exit::IndirectJump(to) => {
                let lr = lr.ok_or("machine callee entered without a link")?;
                let mode = (lr & 1) as u32;
                assert_eq!(to, Address { context: ContextId(mode), pc: lr & if mode == 1 { !1 } else { !3 } });
            }
            exit @ (Exit::Return(_) | Exit::Call(_) | Exit::Trap(_)) => {
                return Err(format!("unexpected callee exit {exit:?}"));
            }
        }
        calls.push(target);
    }
    Err("fixture executed too many calls".into())
}

fn has_write(f: &Function, reg: RegId) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::WriteReg(r, _) if r == reg))
}

#[test]
fn abi_private_cleanup_compares_native_call_returns_and_ordered_stores() -> Result<(), String> {
    use arch_gba::{AAPCS, C, LR, N, PC, SP, T, V, Z};
    let mut contract = contract(&AAPCS, 2, 2);
    contract.clobbers.extend([2, PC.0, N.0, Z.0, T.0]);
    let summaries = bound_with_footprint(&AAPCS, GBA_HELPER, THUMB_SWAP,
        "fn @swap(%a: bv32, %b: bv32) -> (bv32, bv32) { entry: ret %b, %a }", contract,
        SummaryFootprint { register_reads: vec![LR.0], register_writes: vec![2, PC.0, N.0, Z.0, T.0], ..SummaryFootprint::default() })?;
    let units = THUMB_SWAP.as_chunks::<2>().0.iter().enumerate().map(|(n, bytes)| {
        let address = Address { pc: GBA_HELPER.pc + 2 * n as u64, ..GBA_HELPER };
        Ok((address, arch_gba::Gba.lift(Window { address, bytes })?))
    }).collect::<Result<_, String>>()?;
    let external = Address { pc: 0x0800_0140, ..GBA_HELPER };
    let callee = parse("fn @external() -> () {
        entry:
            %arg: bv32 = read_reg[2, bv32]
            write_mem[bv32, le, align=4] 0x02000004:bv32, %arg
            write_reg[0, bv32] %arg
            %link: bv32 = read_reg[14, bv32]
            %thumb: bv1 = extract[0, bv1] %link
            %mode: bv32 = zext[bv32] %thumb
            %mask: bv32 = select %thumb, 0xfffffffe:bv32, 0xfffffffc:bv32
            %target: bv32 = and %link, %mask
            indirect_jump %mode, %target
    }")?;
    let mut support = crate::discover::Discovery::default();
    support.functions.insert(external, callee.clone());
    let inputs = CalleeInputs::recover(&support, &AAPCS)?;
    let callees = BTreeMap::from([
        (GBA_HELPER, crate::view::link_calls(GBA_HELPER, units, &AAPCS)?), (external, callee),
    ]);
    let before = parse("fn @machine(%a: bv32, %b: bv32) -> () {
        entry:
            %saved: bv32 = read_reg[14, bv32]
            %copy: bv32 = add 0:bv32, %a
            %data: bv32, %carry: bv1, %overflow: bv1 = adc %copy, %b, 0:bv1
            write_reg[0, bv32] %data
            write_reg[1, bv32] %b
            write_reg[18, bv1] %carry
            write_reg[19, bv1] %overflow
            write_reg[14, bv32] 0x08000105:bv32
            call 1:bv32, 0x08000120:bv32, after
        after:
            %left: bv32 = read_reg[0, bv32]
            %right: bv32 = read_reg[1, bv32]
            %diff: bv32, %borrow: bv1, %signed: bv1 = sbb %left, %right, 0:bv1
            write_reg[12, bv32] %diff
            write_reg[16, bv1] %borrow
            write_reg[19, bv1] %signed
            write_reg[2, bv32] %right
            write_reg[3, bv32] %left
            write_reg[14, bv32] 0x08000109:bv32
            write_mem[bv32, le, align=4] 0x02000000:bv32, %left
            call 1:bv32, 0x08000140:bv32, done
        done:
            %thumb: bv1 = extract[0, bv1] %saved
            %mode: bv32 = zext[bv32] %thumb
            %mask: bv32 = select %thumb, 0xfffffffe:bv32, 0xfffffffc:bv32
            %target: bv32 = and %saved, %mask
            write_reg[15, bv32] %target
            write_reg[20, bv1] %thumb
            indirect_jump %mode, %target
    }")?;
    let at = |offset| Address { pc: GBA_CALLER.pc + offset, ..GBA_CALLER };
    let mut source = provenance(Site::Term(BlockId(0)), at(0));
    source.extend(provenance(Site::Term(BlockId(1)), at(4)));
    source.extend(provenance(Site::Inst(BlockId(1), 9), at(8)));
    source.extend(provenance(Site::Term(BlockId(2)), at(12)));
    let mut after = before.clone();
    let report = substitute_with_inputs(&mut after, &source, &AAPCS, &summaries, Projection::AbiPrivate, &inputs)?;
    assert_eq!(report.applied.len(), 1);
    assert_eq!(report.applied[0].site, Site::Term(BlockId(0)));
    assert_eq!(report.applied[0].pc, Some(at(0)));
    assert_eq!(report.retained.len(), 1);
    assert_eq!(report.retained[0].site, Site::Term(BlockId(1)));
    assert_eq!(report.retained[0].pc, Some(at(4)));
    assert!(report.provenance.iter().any(|(site, bundle)| {
        matches!(*site, Site::Inst(b, i) if matches!(after.blocks[b.0 as usize].insts[i].op, Op::WriteMem(_)))
            && bundle[0].address == at(8)
    }));
    assert!(report.provenance.iter().any(|(site, bundle)| {
        matches!(*site, Site::Term(b) if destination(&after.blocks[b.0 as usize].term) == Some(external))
            && bundle[0].address == at(4)
    }));
    assert!(report.provenance.iter().any(|(site, bundle)| {
        matches!(*site, Site::Term(b) if matches!(after.blocks[b.0 as usize].term, Term::IndirectJump { .. }))
            && bundle[0].address == at(12)
    }));
    for r in [C, N, V, RegId(3), RegId(12)] { assert!(!has_write(&after, r), "{r:?}: {after}"); }
    let ops = || after.blocks.iter().flat_map(|b| &b.insts);
    assert_eq!(ops().filter(|i| i.op == Op::WriteReg(LR, Width::B32)).count(), 1);
    assert_eq!(ops().filter(|i| i.op == Op::Binary(Binary::Add)).count(), 1);
    assert!(!ops().any(|i| matches!(i.op, Op::Adc | Op::Sbb)), "{after}");
    let mut swept = after.clone();
    let fixed = substitute_with_inputs(
        &mut swept, &report.provenance, &AAPCS, &summaries, Projection::AbiPrivate, &inputs,
    )?;
    assert_eq!(swept, after, "a second sweep must not find any remaining dead write");
    assert_eq!(fixed.provenance, report.provenance);
    for (a, b, lr) in [(0u32, 0u32, 0x08000201), (u32::MAX, 13, 0x08000200), (0x7fff_ffff, 1, 0x08000201)] {
        let args = [Bits::from_u64(Width::B32, a.into()), Bits::from_u64(Width::B32, b.into())];
        let replay = |f| -> Result<_, String> {
            let mut env = Probe::default();
            for &reg in AAPCS.callee_saved {
                let value = if reg == SP { 0x03007ff8 } else { u64::from(reg.0) + 32 };
                env.regs.insert(reg, Bits::from_u64(Width::B32, value));
            }
            env.regs.insert(LR, Bits::from_u64(Width::B32, lr));
            let (exit, calls) = run_calls(f, &args, &mut env, &callees)?;
            let outputs = AAPCS.results.iter().chain(AAPCS.callee_saved).map(|r| env.regs[r].clone()).collect::<Vec<_>>();
            Ok(((exit, outputs, env.stores), calls))
        };
        let (original, calls) = replay(&before)?;
        assert_eq!(calls, [GBA_HELPER, external]);
        let (projected, calls) = replay(&after)?;
        assert_eq!(calls, [external]);
        assert_eq!(original, projected);
        assert_eq!(projected.2, [
            (0x02000000, Bits::from_u64(Width::B32, b.into())),
            (0x02000004, Bits::from_u64(Width::B32, a.wrapping_add(b).into())),
        ]);
    }
    Ok(())
}

#[test]
fn live_flag_and_scratch_writes_survive_a_branch_and_memory_use() -> Result<(), String> {
    let original = parse("fn @live(%x: bv32, %choose: bv1) -> bv32 {
        entry:
            %sum: bv32, %carry: bv1, %overflow: bv1 = adc %x, 1:bv32, 0:bv1
            write_reg[18, bv1] %carry
            write_reg[19, bv1] %overflow
            write_reg[12, bv32] %sum
            br_if %choose, replace, done
        replace:
            write_reg[18, bv1] 0:bv1
            write_reg[12, bv32] 42:bv32
            jump done
        done:
            %flag: bv1 = read_reg[18, bv1]
            %scratch: bv32 = read_reg[12, bv32]
            %value: bv32 = select %flag, 77:bv32, %scratch
            write_mem[bv32, le, align=4] 0x02000000:bv32, %value
            ret %value
    }")?;
    let mut projected = original.clone();
    let summaries = BoundSummaries::default();
    let source = Provenance::new();
    substitute(&mut projected, &source, &arch_gba::AAPCS, &summaries)?;
    assert_eq!(original, projected, "the default does not project register writes");
    substitute_with_projection(&mut projected, &source, &arch_gba::AAPCS, &summaries, Projection::AbiPrivate)?;
    assert!(has_write(&projected, arch_gba::C));
    assert!(has_write(&projected, RegId(12)));
    assert!(!has_write(&projected, arch_gba::V));
    assert!(projected.blocks.iter().flat_map(|b| &b.insts).any(|i| i.op == Op::Adc));
    for (x, choose, result) in [(0xffff_ffff, 0, 77), (4, 0, 5), (0xffff_ffff, 1, 42)] {
        let args = [Bits::from_u64(Width::B32, x), Bits::from_u64(Width::B1, choose)];
        for f in [&original, &projected] {
            let mut env = Probe::default();
            let value = Bits::from_u64(Width::B32, result);
            assert_eq!(Executable::new(f)?.start(&args)?.run(&mut env, 256)?, Exit::Return(vec![value.clone()]));
            assert_eq!(env.stores, [(0x02000000, value)]);
        }
    }
    Ok(())
}

#[test]
fn opaque_hosts_traps_and_unresolved_transfers_observe_live_state() -> Result<(), String> {
    for tail in [
        "trap[7]\n trap_exit[7]",
        "trap_exit[7]",
        "barrier[fence]\n ret",
        "indirect_jump 1:bv32, %target",
        "call 1:bv32, %target, done\n done:\n ret",
    ] {
        let original = parse(&format!("fn @opaque(%target: bv32) -> () {{
            entry:
                write_reg[12, bv32] 4:bv32
                write_reg[12, bv32] 17:bv32
                write_reg[16, bv1] 1:bv1
                {tail}
        }}"))?;
        let mut projected = original.clone();
        substitute_with_projection(&mut projected, &Provenance::new(), &arch_gba::AAPCS,
            &BoundSummaries::default(), Projection::AbiPrivate)?;
        assert_eq!(projected.blocks.iter().flat_map(|b| &b.insts)
            .filter(|i| i.op == Op::WriteReg(RegId(12), Width::B32)).count(), 1);
        let replay = |f| -> Result<_, String> {
            let mut env = Probe::default();
            let exit = Executable::new(f)?.start(&[Bits::from_u64(Width::B32, 0x08000200)])?.run(&mut env, 256)?;
            assert_eq!(env.regs[&RegId(12)].low_u64(), 17);
            assert_eq!(env.regs[&arch_gba::N].low_u64(), 1);
            Ok((exit, env.regs, env.snapshots))
        };
        assert_eq!(replay(&original)?, replay(&projected)?, "{tail}");
    }
    Ok(())
}

#[test]
fn retained_call_may_write_does_not_kill_and_footprint_reads_are_observed() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let mut c = contract(abi, 1, 1);
    c.clobbers.push(16);
    let summaries = bound_with_footprint(abi, GBA_HELPER, THUMB_ZERO,
        "fn @identity(%x: bv32) -> bv32 { entry: ret %x }", c, SummaryFootprint {
            register_reads: vec![12], register_writes: vec![16], ..SummaryFootprint::default()
        })?;
    let original = parse("fn @passthrough() -> bv1 {
        entry:
            write_reg[12, bv32] 2:bv32
            write_reg[16, bv1] 1:bv1
            write_reg[3, bv32] 17:bv32
            call 1:bv32, 0x08000120:bv32, done
        done:
            %n: bv1 = read_reg[16, bv1]
            ret %n
    }")?;
    let callees = BTreeMap::from([(GBA_HELPER, parse("fn @conditional_clobber() -> () {
        entry:
            %x: bv32 = read_reg[0, bv32]
            %scratch: bv32 = read_reg[12, bv32]
            write_reg[0, bv32] %x
            %write: bv1 = ne %x, 0:bv32
            br_if %write, clobber, done
        clobber:
            %bit: bv1 = extract[0, bv1] %scratch
            write_reg[16, bv1] %bit
            jump done
        done:
            ret
    }")?)]);
    let mut projected = original.clone();
    let report = substitute_with_projection(&mut projected, &Provenance::new(), abi, &summaries, Projection::AbiPrivate)?;
    assert!(report.applied.is_empty());
    assert_eq!(report.retained[0].site, Site::Term(BlockId(0)));
    assert!(report.retained[0].reason.contains("r16"));
    assert!(has_write(&projected, RegId(12)));
    assert!(has_write(&projected, arch_gba::N));
    assert!(!has_write(&projected, RegId(3)));
    for (x, result) in [(0, 1), (12, 0)] {
        for f in [&original, &projected] {
            let mut env = Probe::default();
            env.regs.insert(RegId(0), Bits::from_u64(Width::B32, x));
            env.regs.insert(RegId(12), Bits::from_u64(Width::B32, 1));
            let (exit, called) = run_calls(f, &[], &mut env, &callees)?;
            assert_eq!(called, [GBA_HELPER]);
            assert_eq!(exit, Exit::Return(vec![Bits::from_u64(Width::B1, result)]));
        }
    }
    Ok(())
}

#[test]
fn residual_call_only_removes_writes_when_the_canonical_body_proves_a_kill() -> Result<(), String> {
    let abi = &arch_gba::AAPCS;
    let target = Address { pc: 0x0800_0140, ..GBA_HELPER };
    let original = parse("fn @caller() -> bv32 {
        entry: write_reg[12, bv32] 42:bv32
            call 1:bv32, 0x08000140:bv32, next
        next: %value: bv32 = read_reg[12, bv32]
            ret %value
    }")?;
    for (body, killed) in [
        ("write_reg[12, bv32] 7:bv32\nret", true),
        ("%value: bv32 = read_reg[12, bv32]\nwrite_reg[12, bv32] %value\nret", false),
        ("write_reg[12, bv32] 7:bv32\nbarrier[fence]\nret", false),
    ] {
        let body = parse(&format!("fn @callee() -> () {{ entry: {body} }}"))?;
        let mut support = crate::discover::Discovery::default();
        support.functions.insert(target, body);
        let inputs = CalleeInputs::recover(&support, abi)?;
        let mut projected = original.clone();
        let result = substitute_with_inputs(&mut projected, &Provenance::new(), abi,
            &BoundSummaries::default(), Projection::AbiPrivate, &inputs)?;
        assert_eq!(result.retained.len(), 1);
        assert_eq!(has_write(&projected, RegId(12)), !killed);
    }
    Ok(())
}

#[test]
fn private_cleanup_removes_unused_reads_but_keeps_live_and_observable_reads() -> Result<(), String> {
    let mut f = parse("fn @reads() -> bv32 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %dead: bv32 = add %sp, 0:bv32
            %ptr: bv32 = read_reg[0, bv32]
            %unused: bv8 = read_mem[bv8, le, align=1] %ptr
            %device: bv32 = device_read[7, bv32]
            ret %ptr
    }")?;
    let source = provenance(Site::Inst(BlockId(0), 3), GBA_CALLER);
    let projected = substitute_with_projection(&mut f, &source, &arch_gba::AAPCS,
        &BoundSummaries::default(), Projection::AbiPrivate)?;
    let ops: Vec<_> = f.blocks[0].insts.iter().map(|inst| &inst.op).collect();
    assert!(matches!(ops.as_slice(), [Op::ReadReg(RegId(0), _), Op::ReadMem(_), Op::DeviceRead(..)]));
    assert_eq!(projected.provenance[&Site::Inst(BlockId(0), 1)], source[&Site::Inst(BlockId(0), 3)]);
    Ok(())
}
