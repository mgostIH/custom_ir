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
                Some(Bits::from_le_bytes(access.width, &bytes))
            }
            Event::WriteMem(addr, access, val) => {
                let width = u64::from(access.width.bits() / 8);
                let addr = addr - addr % width;
                for (i, byte) in val.to_le_bytes().into_iter().enumerate() { self.ram.insert(addr + i as u64, byte); }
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
        let residual = specialize(&f, &source, &bindings, &image, MemoryContract::Normal, budget)?;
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
        let residual = specialize(&f, &Provenance::new(), &BTreeMap::new(), &image, MemoryContract::Normal, Budget::default())?;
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
        let residual = specialize(&f, &Provenance::new(), &bindings, &image, MemoryContract::Normal, Budget::default())?;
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
    let residual = specialize(&f, &Provenance::new(), &BTreeMap::new(), &image, MemoryContract::Normal, Budget::default())?;
    let host = Host { ram: BTreeMap::from([(0x02000000, 1)]), ..Default::default() };
    assert_eq!(residual.stats.folded_reads, 0);
    let expected = replay(&f, host.clone(), &[])?;
    assert_eq!(expected.0, Exit::Return(vec![Bits::from_u64(Width::B8, 0x78)]));
    assert_eq!(replay(&residual.function, host, &[])?, expected);
    Ok(())
}
