use std::sync::Arc;

use ir_core::{provenance::{Address, SourceInst}, text::parse};
use ir_eval::{Event, Executable, Exit, MachineEnv};

use super::*;

fn u64_bits(n: u64) -> Bits { Bits::from_u64(Width::B64, n) }

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Host {
    regs: BTreeMap<RegId, Bits>,
    ram: BTreeMap<u64, u8>,
    writes: Vec<(RegId, Bits)>,
    reads: Vec<u64>,
}

impl MachineEnv for Host {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        Ok(match event {
            Event::ReadReg(reg, width) => Some(self.regs.get(&reg).cloned().unwrap_or_else(|| Bits::from_u64(width, 0))),
            Event::WriteReg(reg, val) => {
                self.writes.push((reg, val.clone()));
                self.regs.insert(reg, val.clone());
                None
            }
            Event::ReadMem(addr, access) => {
                self.reads.push(addr);
                if !addr.is_multiple_of(u64::from(access.align)) { return Err("alignment fault".into()); }
                let bytes: Vec<_> = (0..u64::from(access.width.bits() / 8)).map(|n| self.ram.get(&(addr + n)).copied().unwrap_or(0)).collect();
                Some(match access.endian {
                    Endian::Little => Bits::from_le_bytes(access.width, &bytes),
                    Endian::Big => Bits::from_be_bytes(access.width, &bytes),
                })
            }
            Event::WriteMem(addr, access, val) => {
                let width = u64::from(access.width.bits() / 8);
                let addr = addr - addr % width;
                let mut bytes = val.to_le_bytes();
                if access.endian == Endian::Big { bytes.reverse(); }
                for (i, byte) in bytes.into_iter().enumerate() { self.ram.insert(addr + i as u64, byte); }
                None
            }
            Event::DeviceWrite(_, _) => {
                self.regs.insert(RegId(1), u64_bits(123));
                self.ram.insert(0x1000, 0x78);
                None
            }
            Event::ReadInput(..) | Event::Trap(_) | Event::Barrier(_) | Event::DeviceRead(..) => return Err(format!("unexpected {event:?}")),
        })
    }
}

fn replay(f: &Function, mut host: Host, args: &[Bits]) -> Result<(Exit, Host), String> {
    let mut machine = Executable::new(f)?.start(args)?;
    loop {
        match machine.run(&mut host, 1000)? {
            Exit::Call(_) => {
                host.regs.insert(RegId(1), u64_bits(88));
                host.ram.insert(0x1000, 0x56);
            }
            result @ (Exit::Return(_) | Exit::IndirectJump(_) | Exit::Trap(_)) => return Ok((result, host)),
        }
    }
}

#[test]
fn unroll_and_fallback_carry_dominating_ssa_and_register_state() -> Result<(), String> {
    let f = parse("fn @loop(%arg:bv64) -> bv64 {
        bb0:
          %n:bv64 = read_reg[1, bv64]
          %base:bv64 = xor %arg, 42:bv64
          jump bb1(%n)
        bb1(%i:bv64):
          %more:bv1 = ne %i, 0:bv64
          br_if %more, bb2, bb3
        bb2:
          %next:bv64 = sub %i, 1:bv64
          %r:bv64 = read_reg[2, bv64]
          %sum:bv64 = add %r, %base
          write_reg[2, bv64] %sum
          jump bb1(%next)
        bb3:
          %final:bv64 = read_reg[2, bv64]
          %ret:bv64 = add %final, %base
          ret %ret
    }")?;
    let bindings = BTreeMap::from([(RegId(1), u64_bits(4)), (RegId(2), u64_bits(3))]);
    let arc = Arc::from([SourceInst { address: Address { context: ContextId(0), pc: 0x1000 }, bytes: Box::new([0xab]) }]);
    let source = Provenance::from([(Site::Inst(BlockId(2), 3), arc)]);
    let image = ReadOnlyImage::new(&[])?;
    for (budget, hit) in [(Budget::default(), false), (Budget { max_visits_per_block: 2, ..Budget::default() }, true),
        (Budget { max_ops: 0, ..Budget::default() }, true), (Budget { max_steps: 1, ..Budget::default() }, true)]
    {
        let residual = crate::specialize(crate::SpecializationInput { function: &f, source: &source, bindings: &bindings, image: &image, budget, calls: None }, &crate::ObservationContract::canonical(MemoryContract::Normal, crate::HostBus::GenericBus))?;
        assert_eq!(residual.stats.budget_hit, hit);
        assert_eq!(residual.stats.general_blocks > 0, hit);
        if !hit {
            assert_eq!(residual.stats.folded_branches, 5);
            assert_eq!(residual.blocks.iter().filter(|&&b| b == BlockId(2)).count(), 4);
            assert_eq!(residual.provenance.len(), 4);
            for site in residual.provenance.keys() {
                let Site::Inst(b, i) = *site else { panic!("expected a cloned write") };
                assert_eq!(residual.function.blocks[b.0 as usize].insts[i].op, Op::WriteReg(RegId(2), Width::B64));
            }
        }
        for arg in [0, 1, u64::MAX, 0x1234_5678] {
            let host = Host { regs: bindings.clone(), ..Host::default() };
            let args = [u64_bits(arg)];
            let original = replay(&f, host.clone(), &args)?;
            assert_eq!(original.0, Exit::Return(vec![u64_bits((arg ^ 42).wrapping_mul(5).wrapping_add(3))]));
            assert_eq!(replay(&residual.function, host, &args)?, original);
        }
    }
    Ok(())
}

#[test]
fn only_admitted_naturally_aligned_bytes_fold_and_the_load_stays() -> Result<(), String> {
    for (address, align, folded) in [(0x1000, 4, true), (0x1001, 1, false), (0x1001, 4, false),
        (0x1004, 4, false), (0x2000, 4, false)]
    {
        let f = parse(&format!("fn @load() -> bv32 {{
            bb0:
              %v:bv32 = read_mem[bv32, le, align={align}] {address}:bv64
              ret %v
        }}"))?;
        let spans = [(0x1000, &[1, 2, 3, 4, 5, 6][..])];
        let image = ReadOnlyImage::new(&spans)?;
        let residual = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &image, budget: Budget::default(), calls: None }, &crate::ObservationContract::canonical(MemoryContract::Normal, crate::HostBus::GenericBus))?;
        assert_eq!(residual.stats.folded_reads, usize::from(folded));
        assert!(matches!(&residual.function.blocks[0].term, Term::Return(ret) if imm(&ret[0]).is_some() == folded));
        assert!(matches!(residual.function.blocks[0].insts[0].op, Op::ReadMem(_)));
        let host = Host { ram: spans[0].1.iter().enumerate().map(|(i, b)| (0x1000 + i as u64, *b)).collect(), ..Host::default() };
        assert_eq!(replay(&residual.function, host.clone(), &[]), replay(&f, host, &[]));
    }
    Ok(())
}

#[test]
fn writes_preserve_only_disjoint_facts_and_opaque_effects_kill_facts() -> Result<(), String> {
    for (effect, fold_reads, reg_known) in [
        ("write_mem[bv8, le, align=1] %address, 170:bv8\njump bb1", 0, true),
        ("write_mem[bv8, le, align=1] 0x1003:bv64, 170:bv8\njump bb1", 0, true),
        ("write_mem[bv8, le, align=1] 0x1004:bv64, 170:bv8\njump bb1", 1, true),
        ("device_write[1, bv8] 0:bv8\njump bb1", 0, false),
        ("call 0:bv32, 0x4040:bv64, bb1", 0, false),
    ] {
        let f = parse(&format!("fn @effects(%address:bv64) -> (bv64, bv32) {{
            bb0:
              {effect}
            bb1:
              %r:bv64 = read_reg[1, bv64]
              %v:bv32 = read_mem[bv32, le, align=4] 0x1000:bv64
              ret %r, %v
        }}"))?;
        let spans = [(0x1000, &[1, 2, 3, 4][..])];
        let image = ReadOnlyImage::new(&spans)?;
        let bindings = BTreeMap::from([(RegId(1), u64_bits(9))]);
        let residual = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &bindings, image: &image, budget: Budget::default(), calls: None }, &crate::ObservationContract::canonical(MemoryContract::Normal, crate::HostBus::GenericBus))?;
        assert_eq!(residual.stats.folded_reads, fold_reads, "{effect}");
        assert!(matches!(&residual.function.blocks[1].term, Term::Return(ret) if imm(&ret[0]).is_some() == reg_known));
        let host = Host { regs: bindings, ram: spans[0].1.iter().enumerate().map(|(i, b)| (0x1000 + i as u64, *b)).collect(), ..Host::default() };
        for addr in [0x1000, 0x2000] {
            assert_eq!(replay(&residual.function, host.clone(), &[u64_bits(addr)])?, replay(&f, host.clone(), &[u64_bits(addr)])?, "{effect}");
        }
    }
    Ok(())
}

#[test]
fn unaligned_bus_store_can_overwrite_bytes_below_its_nominal_address() -> Result<(), String> {
    let f = parse("fn @rounded() -> bv8 {
        bb0:
          write_mem[bv32, le, align=1] 0x02000001:bv32, 0x78:bv32
          %v:bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
          ret %v
    }")?;
    let spans = [(0x02000000, &[1][..])];
    let image = ReadOnlyImage::new(&spans)?;
    let residual = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &image, budget: Budget::default(), calls: None }, &crate::ObservationContract::canonical(MemoryContract::Normal, crate::HostBus::GenericBus))?;
    let host = Host { ram: BTreeMap::from([(0x02000000, 1)]), ..Default::default() };
    assert_eq!(residual.stats.folded_reads, 0);
    let expected = replay(&f, host.clone(), &[])?;
    assert_eq!(expected.0, Exit::Return(vec![Bits::from_u64(Width::B8, 0x78)]));
    assert_eq!(replay(&residual.function, host, &[])?, expected);
    Ok(())
}

#[test]
fn dynamic_loop_reuses_a_static_table_key_and_widens_only_the_counter() -> Result<(), String> {
    let f = parse("fn @table(%n:bv64) -> bv64 {
        entry:
          jump header(4096:bv64, 0:bv64, %n)
        header(%key:bv64, %i:bv64, %left:bv64):
          %byte:bv8 = read_mem[bv8, le, align=1] %key
          %ok:bv1 = eq %byte, 17:bv8
          br_if %ok, test, bad
        test:
          %done:bv1 = eq %left, 0:bv64
          br_if %done, end, next
        next:
          %j:bv64 = add %i, 1:bv64
          %k:bv64 = sub %left, 1:bv64
          jump header(%key, %j, %k)
        bad:
          ret 99:bv64
        end:
          ret %i
    }")?;
    let spans = [(4096, &[17][..])];
    let image = ReadOnlyImage::new(&spans)?;
    let build = || crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &image, budget: Budget::default(), calls: None }, &crate::ObservationContract::canonical(MemoryContract::PreciseFaults, crate::HostBus::GenericBus));
    let residual = build()?;
    assert_eq!(residual.function, build()?.function);
    assert!(!residual.stats.budget_hit && residual.stats.memo_hits > 0 && residual.stats.widened > 0);
    assert_eq!(residual.stats.folded_reads, 2);
    assert!(!residual.blocks.contains(&BlockId(4)));
    for n in [0, 1, 7, 37] {
        let host = Host { ram: BTreeMap::from([(4096, 17)]), ..Default::default() };
        let expected = replay(&f, host.clone(), &[u64_bits(n)])?;
        assert_eq!(expected.0, Exit::Return(vec![u64_bits(n)]));
        assert_eq!(replay(&residual.function, host, &[u64_bits(n)])?, expected);
    }
    Ok(())
}

#[test]
fn induction_in_a_dynamic_test_is_not_a_static_dispatch_key() -> Result<(), String> {
    let f = parse("fn @count(%limit:bv64) -> bv64 {
        entry:
          jump next(0:bv64, 4096:bv64)
        next(%i:bv64, %table:bv64):
          %byte:bv8 = read_mem[bv8, le, align=1] %table
          %j:bv64 = add %i, 1:bv64
          %done:bv1 = eq %i, %limit
          br_if %done, end, next(%j, %table)
        end:
          ret %i
    }")?;
    let spans = [(4096, &[17][..])];
    let budget = Budget { max_visits_per_block: 2, ..Default::default() };
    let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&spans)?, budget, calls: None }, &crate::ObservationContract::canonical(MemoryContract::Normal, crate::HostBus::GenericBus))?;
    assert!(!r.stats.budget_hit && r.stats.memo_hits > 0);
    assert_eq!(r.stats.folded_reads, 2);
    for n in [0, 1, 23] {
        let host = Host { ram: BTreeMap::from([(4096, 17)]), ..Default::default() };
        assert_eq!(replay(&r.function, host.clone(), &[u64_bits(n)])?, replay(&f, host, &[u64_bits(n)])?);
    }
    Ok(())
}

#[test]
fn masked_state_transition_becomes_one_dynamic_choice() -> Result<(), String> {
    let f = parse("fn @dispatch(%x:bv64) -> bv64 {
        entry:
          %bit:bv64 = and %x, 4:bv64
          %state:bv64 = sub 7:bv64, %bit
          jump switch(%state)
        switch(%s:bv64):
          %a:bv1 = eq %s, 7:bv64
          br_if %a, even, more
        more:
          %b:bv1 = eq %s, 3:bv64
          br_if %b, odd, bad
        even:
          ret 2:bv64
        odd:
          ret 3:bv64
        bad:
          ret 99:bv64
    }")?;
    let mut r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Budget::default(), calls: None }, &crate::ObservationContract::canonical(MemoryContract::Normal, crate::HostBus::GenericBus))?;
    assert_eq!(r.stats.split_edges, 1);
    assert_eq!(r.stats.folded_branches, 3);
    crate::simplify::simplify(&mut r.function)?;
    ir_core::verify::verify(&r.function)?;
    assert_eq!(r.function.blocks.iter().filter(|b| matches!(b.term, Term::BranchIf { .. })).count(), 1);
    for x in [0, 1, 4, u64::MAX] {
        let args = [u64_bits(x)];
        assert_eq!(replay(&r.function, Host::default(), &args)?, replay(&f, Host::default(), &args)?);
    }
    Ok(())
}

#[test]
fn rolling_bytecode_is_static_but_accumulator_and_fallback_are_executable() -> Result<(), String> {
    let f = parse("fn @run(%x:bv8) -> bv8 {
        entry:
          jump fetch(4096:bv64, 31:bv8, %x)
        fetch(%pc:bv64, %key:bv8, %acc:bv8):
          %byte:bv8 = read_mem[bv8, le, align=1] %pc
          %op:bv8 = xor %byte, %key
          %stop:bv1 = eq %op, 0:bv8
          br_if %stop, done, step
        step:
          %next:bv64 = add %pc, 1:bv64
          %mask:bv8 = add %key, 1:bv8
          %mul:bv1 = eq %op, 2:bv8
          br_if %mul, scale, inc
        inc:
          %plus:bv8 = add %acc, 1:bv8
          jump fetch(%next, %mask, %plus)
        scale:
          %twice:bv8 = mul %acc, 2:bv8
          jump fetch(%next, %mask, %twice)
        done:
          ret %acc
    }")?;
    let spans = [(4096, &[30, 34, 32, 34][..])];
    let image = ReadOnlyImage::new(&spans)?;
    for budget in [Budget::default(), Budget { max_blocks: 4, ..Default::default() },
        Budget { max_ops: 8, ..Default::default() }, Budget { max_visits_per_block: 1, ..Default::default() },
        Budget { max_steps: 1, ..Default::default() }]
    {
        let mut r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &image, budget, calls: None }, &crate::ObservationContract::canonical(MemoryContract::Normal, crate::HostBus::GenericBus))?;
        let input = crate::VerifiedBody::new(r.function, r.provenance, &r.observation)?;
        (r.function, r.provenance) = crate::cleanup_with_sources(input)?.transformed.body.into_parts();
        if budget.max_blocks == Budget::default().max_blocks && budget.max_ops == Budget::default().max_ops
            && budget.max_visits_per_block > 1 && budget.max_steps > 1
        {
            assert!(!r.stats.budget_hit);
            assert_eq!(r.stats.folded_reads, 4);
            assert_eq!(r.function.blocks.len(), 1);
        } else { assert!(r.stats.budget_hit && r.stats.general_blocks > 0); }
        for x in [0u8, 41, 126, 255] {
            let host = Host { ram: spans[0].1.iter().enumerate().map(|(i, b)| (4096 + i as u64, *b)).collect(), ..Default::default() };
            let args = [Bits::from_u64(Width::B8, x.into())];
            let expected = replay(&f, host.clone(), &args)?;
            assert_eq!(expected.0, Exit::Return(vec![Bits::from_u64(Width::B8, (u64::from(x) + 1) * 2 + 1)]));
            assert_eq!(replay(&r.function, host, &args)?, expected);
        }
    }
    Ok(())
}

#[test]
fn concrete_ram_tracks_endian_subranges_and_invalidates_unknown_aliases() -> Result<(), String> {
    for (store, folded) in [
        ("write_mem[bv8, le, align=1] 4097:bv64, 170:bv8", true),
        ("write_mem[bv8, le, align=1] 4097:bv64, %x", false),
        ("write_mem[bv8, le, align=1] %addr, 42:bv8", false),
    ] {
        let f = parse(&format!("fn @slots(%x:bv8, %addr:bv64) -> bv16 {{
            entry:
              write_mem[bv32, be, align=4] 4096:bv64, 0x11223344:bv32
              {store}
              jump read
            read:
              %v:bv16 = read_mem[bv16, le, align=2] 4096:bv64
              ret %v
        }}"))?;
        let image = ReadOnlyImage::new(&[])?;
        let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &image, budget: Budget::default(), calls: Some((Closed::default(), &mut |_, _| None)) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
        assert_eq!(r.stats.folded_reads, usize::from(folded));
        let open = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &image, budget: Budget::default(), calls: None }, &crate::ObservationContract::canonical(MemoryContract::Normal, crate::HostBus::GenericBus))?;
        assert_eq!(open.stats.folded_reads, 0);
        for addr in [4096, 4097, 4104] {
            let args = [Bits::from_u64(Width::B8, 37), u64_bits(addr)];
            let original = replay(&f, Host::default(), &args)?;
            assert_eq!(replay(&r.function, Host::default(), &args)?, original);
            if folded { assert_eq!(original.0, Exit::Return(vec![Bits::from_u64(Width::B16, 0xaa11)])); }
        }
    }
    Ok(())
}

#[test]
fn different_memory_histories_cannot_share_a_specialized_join() -> Result<(), String> {
    let f = parse("fn @join(%take:bv1) -> bv8 {
        entry:
          br_if %take, a, b
        a:
          write_mem[bv8, le, align=1] 4096:bv64, 8:bv8
          jump read
        b:
          write_mem[bv8, le, align=1] 4096:bv64, 9:bv8
          jump read
        read:
          %v:bv8 = read_mem[bv8, le, align=1] 4096:bv64
          ret %v
    }")?;
    let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Budget::default(), calls: Some((Closed::default(), &mut |_, _| None)) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
    assert_eq!(r.stats.folded_reads, 2);
    for take in [0, 1] {
        let args = [Bits::from_u64(Width::B1, take)];
        assert_eq!(replay(&r.function, Host::default(), &args)?, replay(&f, Host::default(), &args)?);
    }
    Ok(())
}

#[test]
fn exhausted_work_skips_leaf_resolution_and_verification() -> Result<(), String> {
    let caller = parse("fn @caller() -> () {
        entry:
          call 0:bv32, 100:bv64, resume
        resume:
          indirect_jump 0:bv32, 123:bv64
    }")?;
    // Planning and the first block consume ten units. One further unit
    // admits the lookup, but not even the header of the returned function.
    let mut invalid = caller.clone();
    invalid.blocks.pop();
    let invalid = Arc::new(invalid);
    for (max_steps, expected) in [(10, 0), (11, 1)] {
        let mut lookups = 0;
        let budget = Budget { max_steps, ..Budget::default() };
        let r = crate::specialize(crate::SpecializationInput { function: &caller, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget, calls: Some((Closed::default(), &mut |_, _| {
                lookups += 1;
                Some(Leaf { function: invalid.clone(), provenance: Arc::default(), resume: Address { context: ContextId(0), pc: 123 } })
            })) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
        assert_eq!(lookups, expected);
        assert!(r.stats.budget_hit && r.stats.specialized_blocks == 1 && r.stats.general_blocks == 1);
        assert_eq!(replay(&r.function, Host::default(), &[])?, replay(&caller, Host::default(), &[])?);
    }
    Ok(())
}

#[test]
fn leaf_exit_must_match_the_resume_and_every_path_must_agree() -> Result<(), String> {
    let f = parse("fn @caller() -> bv64 {
        entry:
          call 0:bv32, 100:bv64, resume
        resume:
          %v:bv64 = read_reg[1, bv64]
          ret %v
    }")?;
    for (other, pc, constant) in [(88, 123, true), (99, 123, false), (88, 124, false)] {
        let leaf = Arc::new(parse(&format!("fn @leaf() -> () {{
            entry:
              %x:bv1 = read_reg[2, bv1]
              br_if %x, left, right
            left:
              write_reg[1, bv64] 88:bv64
              indirect_jump 0:bv32, 123:bv64
            right:
              write_reg[1, bv64] {other}:bv64
              indirect_jump 0:bv32, {pc}:bv64
        }}"))?);
        let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Budget::default(), calls: Some((Closed::default(), &mut |_, _| Some(Leaf { function: leaf.clone(), provenance: Arc::default(), resume: Address { context: ContextId(0), pc: 123 } }))) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
        assert!(matches!(r.function.blocks[0].term, Term::Call { .. }));
        assert!(matches!(&r.function.blocks[1].term, Term::Return(ret) if imm(&ret[0]).is_some() == constant));
        assert_eq!(replay(&r.function, Host::default(), &[])?, replay(&f, Host::default(), &[])?);
    }
    Ok(())
}

#[test]
fn symbolic_frame_overlap_escape_and_alignment() -> Result<(), String> {
    for (store, folded) in [
        ("", true),
        ("write_mem[bv8, le, align=1] %inside, 170:bv8", true),
        ("write_mem[bv8, le, align=1] %inside, %dynamic", false),
        ("write_mem[bv8, le, align=1] %alias, 170:bv8", false),
        ("write_mem[bv8, le, align=1] 4089:bv64, 170:bv8", false),
    ] {
        let f = parse(&format!("fn @stack(%alias:bv64, %dynamic:bv8) -> bv32 {{
            entry:
              %sp:bv64 = read_reg[4, bv64]
              %p:bv64 = sub %sp, 8:bv64
              write_mem[bv32, be, align=1] %p, 0x11223344:bv32
              write_reg[5, bv64] %p
              jump join(%p)
            join(%slot:bv64):
              %q:bv64 = read_reg[5, bv64]
              %inside:bv64 = add %q, 1:bv64
              {store}
              %v:bv32 = read_mem[bv32, le, align=4] %slot
              ret %v
        }}"))?;
        let closed = Closed { stack_pointer: Some(RegId(4)), ..Default::default() };
        let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Budget::default(), calls: Some((closed, &mut |_, _| None)) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
        assert_eq!(r.stats.folded_reads, usize::from(folded));
        for sp in [4096, 4097, 8192] {
            let host = Host { regs: BTreeMap::from([(RegId(4), u64_bits(sp))]), ..Default::default() };
            let args = [u64_bits(4089), Bits::from_u64(Width::B8, 77)];
            let expected = replay(&f, host.clone(), &args);
            if sp == 4097 { assert_eq!(expected, Err("alignment fault".into())); }
            assert_eq!(replay(&r.function, host, &args), expected);
        }
    }
    Ok(())
}

#[test]
fn inlining_requires_a_proven_resume_on_all_paths() -> Result<(), String> {
    let f = parse("fn @caller() -> bv64 {
        entry:
          %sp:bv64 = read_reg[4, bv64]
          write_mem[bv64, le, align=1] %sp, 123:bv64
          call 0:bv32, 99:bv64, resume
        resume:
          %result:bv64 = read_reg[1, bv64]
          ret %result
    }")?;
    for (pc, inline) in [(123, true), (124, false)] {
        let body = Arc::new(parse(&format!("fn @leaf() -> () {{
            entry:
              %sp:bv64 = read_reg[4, bv64]
              %return:bv64 = read_mem[bv64, le, align=1] %sp
              %take:bv1 = eq %sp, 0:bv64
              br_if %take, a, b
            a:
              write_reg[1, bv64] 111:bv64
              indirect_jump 0:bv32, %return
            b:
              write_reg[1, bv64] 222:bv64
              indirect_jump 0:bv32, {pc}:bv64
        }}"))?);
        let closed = Closed { stack_pointer: Some(RegId(4)), inline_leaves: true, ..Default::default() };
        let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Budget::default(), calls: Some((closed, &mut |_, _| Some(Leaf { function: body.clone(), provenance: Arc::default(),
                resume: Address { context: ContextId(0), pc: 123 } }))) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
        assert_eq!(r.stats.inlined_calls, usize::from(inline));
        if inline {
            for (take, want) in [(0, 222), (1, 111)] {
                let host = Host { regs: BTreeMap::from([(RegId(4), u64_bits(if take == 0 { 8 } else { 0 }))]), ..Default::default() };
                assert_eq!(replay(&r.function, host, &[])?.0, Exit::Return(vec![u64_bits(want)]));
            }
        } else { assert!(matches!(r.function.blocks[0].term, Term::Call { .. })); }
    }
    Ok(())
}

#[test]
fn taken_alignment_guard_only_constrains_its_own_successor() -> Result<(), String> {
    let f = parse("fn @guards() -> bv64 {
        entry:
          %sp:bv64 = read_reg[4, bv64]
          %bits:bv4 = extract[0, bv4] %sp
          %bad:bv1 = ne %bits, 8:bv4
          br_if %bad, unaligned, next
        next:
          %frame:bv64 = sub %sp, 8:bv64
          %low:bv4 = extract[0, bv4] %frame
          %ok:bv1 = eq %low, 0:bv4
          br_if %ok, aligned, unaligned
        aligned:
          ret 1:bv64
        unaligned:
          ret 0:bv64
    }")?;
    let closed = Closed { stack_pointer: Some(RegId(4)), ..Default::default() };
    let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Budget::default(), calls: Some((closed, &mut |_, _| None)) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
    assert_eq!(r.stats.folded_branches, 1);
    for sp in 0..16 {
        let host = Host { regs: BTreeMap::from([(RegId(4), u64_bits(sp))]), ..Default::default() };
        assert_eq!(replay(&r.function, host.clone(), &[])?, replay(&f, host, &[])?);
    }
    Ok(())
}

#[test]
fn forwarding_exhaustion_preserves_unvisited_uses_and_reports_the_limit() -> Result<(), String> {
    let f = parse("fn @f(%x:bv64) -> bv64 {
        entry:
          %sp:bv64 = read_reg[4, bv64]
          write_mem[bv64, le, align=1] %sp, %x
          %v:bv64 = read_mem[bv64, le, align=1] %sp
          ret %v
    }")?;
    let specialize = |max_steps| crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Budget { max_steps, ..Budget::default() }, calls: Some((Closed { stack_pointer: Some(RegId(4)), ..Default::default() }, &mut |_, _| None)) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus));
    let full = specialize(100)?;
    assert!(!full.stats.budget_hit);
    assert_eq!(full.function.blocks[0].term, Term::Return(vec![Operand::Value(full.function.params[0].id)]));
    // Find the boundary after discovering the slot but before substituting the return.
    for steps in 1..100 {
        let r = specialize(steps)?;
        if r.stats.forwarded_slots == 1 {
            assert!(r.stats.budget_hit);
            let block = &r.function.blocks[0];
            assert_eq!(block.term, Term::Return(vec![Operand::Value(block.insts[2].results[0].id)]));
            return Ok(());
        }
    }
    Err("forwarding never reached the slot".into())
}

#[test]
fn leaf_visit_cap_is_shared_across_calls_to_the_same_body() -> Result<(), String> {
    let f = parse("fn @caller() -> () {
        entry: call 0:bv32, 99:bv64, next
        next: call 0:bv32, 99:bv64, done
        done: ret
    }")?;
    let body = Arc::new(parse("fn @leaf() -> () { entry: indirect_jump 0:bv32, 123:bv64 }")?);
    let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Budget { max_visits_per_block: 1, ..Budget::default() }, calls: Some((Closed { inline_leaves: true, ..Default::default() }, &mut |_, _| Some(Leaf { function: body.clone(), provenance: Arc::default(), resume: Address { context: ContextId(0), pc: 123 } }))) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
    assert!(r.stats.budget_hit);
    assert_eq!(r.stats.inlined_calls, 1);
    assert_eq!(r.function.blocks.iter().filter(|b| matches!(b.term, Term::Call { .. })).count(), 1);
    Ok(())
}

#[test]
fn narrow_stack_and_immutable_words_preserve_both_byte_orders() -> Result<(), String> {
    let spans = [(4096, &[1, 2, 3, 4][..])];
    for (endian, word) in [("le", 0x04030201), ("be", 0x01020304)] {
        for (reg, setup) in [
            (32, "%base:bv32 = sub %sp, 4:bv32"),
            (64, "%n:bv32 = trunc[bv32] %sp\n %p:bv32 = sub %n, 4:bv32\n %base:bv64 = sext[bv64] %p"),
        ] {
            let f = parse(&format!("fn @word() -> bv32 {{
                entry:
                  %sp:bv{reg} = read_reg[4, bv{reg}]
                  {setup}
                  %rom:bv32 = read_mem[bv32, {endian}, align=4] 4096:bv32
                  write_mem[bv32, {endian}, align=4] %base, %rom
                  %q:bv{reg} = add %base, 0:bv{reg}
                  %v:bv32 = read_mem[bv32, {endian}, align=4] %q
                  ret %v
            }}"))?;
            let closed = Closed { stack_pointer: Some(RegId(4)), immutable: Some(ReadOnlyImage::new(&spans)?), ..Default::default() };
            let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&spans)?, budget: Budget::default(), calls: Some((closed, &mut |_, _| None)) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
            assert_eq!((r.stats.folded_reads, r.stats.pruned_reads), (2, 1));
            let width = if reg == 32 { Width::B32 } else { Width::B64 };
            for sp in [0x8000, 0x8001, 0x8000_0000] {
                let host = Host { regs: BTreeMap::from([(RegId(4), Bits::from_u64(width, sp))]),
                    ram: (4096..4100).zip(1..=4).collect(), ..Host::default() };
                let expected = replay(&f, host.clone(), &[]).map(|p| p.0);
                if sp == 0x8000 { assert_eq!(expected, Ok(Exit::Return(vec![Bits::from_u64(Width::B32, word)]))); }
                assert_eq!(replay(&r.function, host, &[]).map(|p| p.0), expected);
            }
        }
    }
    Ok(())
}

#[test]
fn a_wrapping_pointer_is_not_a_wrapping_memory_access() -> Result<(), String> {
    let f = parse("fn @wrap() -> bv8 {
        entry:
          %sp:bv32 = read_reg[4, bv32]
          %last:bv32 = sub %sp, 1:bv32
          write_mem[bv16, le, align=1] %last, 0xffff:bv16
          %v:bv8 = read_mem[bv8, le, align=1] %sp
          ret %v
    }")?;
    let closed = Closed { stack_pointer: Some(RegId(4)), ..Default::default() };
    let r = crate::specialize(crate::SpecializationInput { function: &f, source: &Provenance::new(), bindings: &BTreeMap::new(), image: &ReadOnlyImage::new(&[])?, budget: Budget::default(), calls: Some((closed, &mut |_, _| None)) }, &crate::ObservationContract::canonical(crate::MemoryContract::PreciseFaults, crate::HostBus::GenericBus))?;
    assert_eq!(r.stats.folded_reads, 0);
    Ok(())
}
