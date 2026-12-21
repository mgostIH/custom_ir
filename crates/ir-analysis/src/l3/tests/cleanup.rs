use super::*;

fn has_write(f: &Function, reg: RegId) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::WriteReg(r, _) if r == reg))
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
    cleanup_private(&mut projected, &mut Provenance::new(), &arch_common::abi::AAPCS, &CalleeInputs::default())?;
    assert!(has_write(&projected, arch_common::registers::gba::C));
    assert!(has_write(&projected, RegId(12)));
    assert!(!has_write(&projected, arch_common::registers::gba::V));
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
        cleanup_private(&mut projected, &mut Provenance::new(), &arch_common::abi::AAPCS, &CalleeInputs::default())?;
        assert_eq!(projected.blocks.iter().flat_map(|b| &b.insts)
            .filter(|i| i.op == Op::WriteReg(RegId(12), Width::B32)).count(), 1);
        let replay = |f| -> Result<_, String> {
            let mut env = Probe::default();
            let exit = Executable::new(f)?.start(&[Bits::from_u64(Width::B32, 0x08000200)])?.run(&mut env, 256)?;
            assert_eq!(env.regs[&RegId(12)].low_u64(), 17);
            assert_eq!(env.regs[&arch_common::registers::gba::N].low_u64(), 1);
            Ok((exit, env.regs, env.snapshots))
        };
        assert_eq!(replay(&original)?, replay(&projected)?, "{tail}");
    }
    Ok(())
}

#[test]
fn residual_call_only_removes_writes_when_the_canonical_body_proves_a_kill() -> Result<(), String> {
    let abi = &arch_common::abi::AAPCS;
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
        support.insert_standalone(target, body, Default::default()).expect("verified fixture");
        let inputs = CalleeInputs::recover(&support, abi)?;
        let mut projected = original.clone();
        cleanup_private(&mut projected, &mut Provenance::new(), abi, &inputs)?;
        assert!(matches!(projected.blocks[0].term, Term::Call { .. }));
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
    let mut projected = source.clone();
    cleanup_private(&mut f, &mut projected, &arch_common::abi::AAPCS, &CalleeInputs::default())?;
    let ops: Vec<_> = f.blocks[0].insts.iter().map(|inst| &inst.op).collect();
    assert!(matches!(ops.as_slice(), [Op::ReadReg(RegId(0), _), Op::ReadMem(_), Op::DeviceRead(..)]));
    assert_eq!(projected[&Site::Inst(BlockId(0), 1)], source[&Site::Inst(BlockId(0), 3)]);
    Ok(())
}