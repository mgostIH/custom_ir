use ir_core::{ast::*, text::parse};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use ir_passes::canonical_body;

fn val(n: u64) -> Bits {
    Bits::from_u64(Width::B32, n)
}
#[derive(Default)]
struct Host {
    ram: Ram,
    observed: Vec<u64>,
    fail: bool,
}
impl MachineEnv for Host {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        if matches!(e, Event::DeviceWrite(..) | Event::Barrier(_)) {
            let before = self.ram.regs[&RegId(0)].low_u64();
            self.observed.push(before);
            self.ram.regs.insert(RegId(0), val(before + 100));
            if self.fail {
                return Err("bus fault".into());
            }
            Ok(None)
        } else {
            self.ram.event(e)
        }
    }
}
type Outcome = (
    Result<Exit, String>,
    Vec<u64>,
    std::collections::BTreeMap<RegId, Bits>,
);
fn eval(f: &Function, args: &[Bits], fail: bool) -> Result<Outcome, String> {
    let mut h = Host {
        fail,
        ..Host::default()
    };
    h.ram.regs.insert(RegId(0), val(9));
    let x = Executable::new(f)?.start(args)?.run(&mut h, 1000);
    Ok((x, h.observed, h.ram.regs))
}
#[test]
fn external_observer_sees_latest_value_and_may_clobber_it() -> Result<(), String> {
    let f = parse(
        "fn @host(%n: bv32) -> bv32 {
     bb0:
        write_reg[0, bv32] 3:bv32
        write_reg[0, bv32] %n
        device_write[3, bv32] %n
        %r: bv32 = read_reg[0, bv32]
        write_reg[1, bv32] %r
        barrier[1]
        %r2: bv32 = read_reg[0, bv32]
        ret %r2
    }",
    )?;
    let l1 = canonical_body(&f, &ir_passes::CANONICAL)?;
    for fail in [true, false] {
        let before = eval(&f, &[val(7)], fail)?;
        assert_eq!(eval(&l1, &[val(7)], fail)?, before);
        if fail {
            assert_eq!(before.1, [7]);
            assert!(before.0.is_err());
        } else {
            assert_eq!(before.1, [7, 107]);
            assert_eq!(before.0, Ok(Exit::Return(vec![val(207)])));
        }
    }
    assert_eq!(
        l1.blocks[0]
            .insts
            .iter()
            .filter(|i| matches!(i.op, Op::WriteReg(RegId(0), _)))
            .count(),
        1
    );
    Ok(())
}
#[test]
fn diamond_and_loop_supply_registers_as_parallel_block_arguments() -> Result<(), String> {
    let f = parse(
        "fn @counter(%n: bv32, %start: bv1) -> bv32 {
     bb0:
        br_if %start, left, right
     left:
        write_reg[0, bv32] 10:bv32
        jump loop(0:bv32)
     right:
        write_reg[0, bv32] 2:bv32
        jump loop(0:bv32)
     loop(%i: bv32):
        %acc: bv32 = read_reg[0, bv32]
        %acc2: bv32 = add %acc, 1:bv32
        write_reg[0, bv32] %acc2
        %j: bv32 = add %i, 1:bv32
        %more: bv1 = ult %j, %n
        br_if %more, loop(%j), exit
     exit:
        %final: bv32 = read_reg[0, bv32]
        ret %final
    }",
    )?;
    let l1 = canonical_body(&f, &ir_passes::CANONICAL)?;
    assert!(l1.blocks.iter().any(|b| b.params.len() >= 2));
    assert!(
        !l1.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::ReadReg(RegId(0), _)))
    );
    for n in [0, 1, 7, 10] {
        for b in [0, 1] {
            let args = [val(n), Bits::from_u64(Width::B1, b)];
            let before = eval(&f, &args, false)?;
            assert_eq!(eval(&l1, &args, false)?, before);
            assert_eq!(
                before.2[&RegId(0)],
                val(n.max(1) + if b == 1 { 10 } else { 2 })
            );
        }
    }
    Ok(())
}
#[test]
fn partial_join_does_not_invent_or_drop_a_register_value() -> Result<(), String> {
    let f = parse(
        "fn @partial(%pred: bv1) -> bv32 {
      entry:
        br_if %pred, changed, join
      changed:
        write_reg[0, bv32] 17:bv32
        jump join
      join:
        %4294967295: bv32 = read_reg[0, bv32]
        ret %4294967295
    }",
    )?;
    let l1 = canonical_body(&f, &ir_passes::CANONICAL)?;
    for b in [0, 1] {
        let args = [Bits::from_u64(Width::B1, b)];
        let r = eval(&l1, &args, false)?;
        assert_eq!(r, eval(&f, &args, false)?);
        assert_eq!(
            r.0,
            Ok(Exit::Return(vec![val(if b == 1 { 17 } else { 9 })]))
        );
    }
    Ok(())
}

fn reads(f: &Function, block: usize, reg: u16) -> usize {
    f.blocks[block].insts.iter().filter(|i| matches!(i.op, Op::ReadReg(RegId(r), _) if r == reg)).count()
}

/// A copy loop that advances a source pointer in a register the entry block
/// never touches: the header reads it, the backedge writes it.
#[test]
fn a_register_only_the_loop_touches_is_read_at_entry_and_carried() -> Result<(), String> {
    let f = parse(
        "fn @copy() -> () {
     entry:
        %dst: bv32 = read_reg[0, bv32]
        jump head
     head:
        %src: bv32 = read_reg[1, bv32]
        %byte: bv8 = read_mem[bv8, le, align=1] %src
        %wide: bv32 = zext[bv32] %byte
        %end: bv1 = eq %wide, 255:bv32
        br_if %end, done, body
     body:
        %to: bv32 = read_reg[0, bv32]
        write_mem[bv8, le, align=1] %to, %byte
        %to2: bv32 = add %to, 1:bv32
        write_reg[0, bv32] %to2
        %src2: bv32 = add %src, 1:bv32
        write_reg[1, bv32] %src2
        write_reg[2, bv32] %wide
        jump head
     done:
        ret
    }",
    )?;
    let l1 = canonical_body(&f, &ir_passes::CANONICAL)?;
    // Both pointers are header parameters: one entry read each, none in the loop.
    assert_eq!((reads(&l1, 0, 0), reads(&l1, 0, 1)), (1, 1), "{l1}");
    assert!(l1.blocks[1..].iter().flat_map(|b| &b.insts).all(|i| !matches!(i.op, Op::ReadReg(..))), "{l1}");
    assert_eq!(l1.blocks[1].params.len(), 2, "{l1}");
    // r2 is only written: nothing observes its entry value, so it is not read.
    assert!(l1.blocks.iter().flat_map(|b| &b.insts).all(|i| !matches!(i.op, Op::ReadReg(RegId(2), _))), "{l1}");
    for (dst, src, text) in [(0x100u64, 0x200u64, &b"abc\xff"[..]), (0x100, 0x200, b"\xff"), (0x180, 0x101, b"0123456789\xff")] {
        let run = |f: &Function| -> Result<_, String> {
            let mut ram = Ram { base: 0, bytes: vec![0; 0x400], ..Ram::default() };
            ram.bytes[src as usize..][..text.len()].copy_from_slice(text);
            ram.regs.extend([(RegId(0), val(dst)), (RegId(1), val(src)), (RegId(2), val(77))]);
            let exit = Executable::new(f)?.start(&[])?.run(&mut ram, 10_000);
            Ok((exit, ram.regs, ram.bytes))
        };
        let before = run(&f)?;
        assert_eq!(before.0, Ok(Exit::Return(vec![])));
        assert_eq!(run(&l1)?, before);
    }
    Ok(())
}

/// Entry reads are added only for a register some block then observes on a
/// path that had not touched it: never for one that is only written, whose
/// read result is unused, or that a call sits in front of.
#[test]
fn entry_reads_are_not_speculated_for_unobserved_or_clobbered_registers() -> Result<(), String> {
    let written = parse(
        "fn @written(%pred: bv1) -> () {
      entry:
        br_if %pred, changed, join
      changed:
        write_reg[5, bv32] 17:bv32
        jump join
      join:
        %dead: bv32 = read_reg[5, bv32]
        ret
    }",
    )?;
    let l1 = canonical_body(&written, &ir_passes::CANONICAL)?;
    // No entry read is added, and the join's unused read observes nothing: cleanup drops it.
    assert_eq!((reads(&l1, 0, 5), reads(&l1, 1, 5), reads(&l1, 2, 5)), (0, 0, 0), "{l1}");
    assert!(l1.blocks[2].params.is_empty(), "{l1}");
    assert_eq!(l1.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i.op, Op::WriteReg(..))).count(), 1, "{l1}");

    // After a call nothing is known about the register: an entry read would
    // not reach the join, so none is added and the read stays where it was.
    let called = parse(
        "fn @called(%pred: bv1) -> bv32 {
      entry:
        br_if %pred, changed, call
      changed:
        write_reg[5, bv32] 17:bv32
        jump join
      call:
        call 0:bv32, 64:bv32, join
      join:
        %live: bv32 = read_reg[5, bv32]
        ret %live
    }",
    )?;
    let l1 = canonical_body(&called, &ir_passes::CANONICAL)?;
    assert_eq!(l1.blocks[0].insts.len(), 0, "{l1}");
    assert_eq!(l1.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i.op, Op::ReadReg(RegId(5), _))).count(), 1, "{l1}");
    Ok(())
}

/// A branch that cleanup proves one-sided needs no entry read: the read the
/// promotion added for the other side goes when nothing uses it, and the
/// function keeps the register inputs it had.
#[test]
fn an_entry_read_for_an_infeasible_path_is_removed_again() -> Result<(), String> {
    let decided = parse(
        "fn @decided() -> bv32 {
      entry:
        br_if 1:bv1, changed, join
      changed:
        write_reg[4, bv32] 17:bv32
        jump join
      join:
        %live: bv32 = read_reg[4, bv32]
        ret %live
    }",
    )?;
    let l1 = canonical_body(&decided, &ir_passes::CANONICAL)?;
    let count = |f: &Function| f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i.op, Op::ReadReg(RegId(4), _))).count();
    assert_eq!(count(&l1), 0, "{l1}");
    assert_eq!(eval(&l1, &[], false)?, eval(&decided, &[], false)?);

    // A branch only the algebraic rules decide: the canonical form keeps the
    // read, the optimized one has no use left for it.
    let tautology = parse(&decided.to_string().replace("br_if 1:bv1", "%not: bv1 = not %pred\n    %either: bv1 = or %pred, %not\n    br_if %either")
        .replace("fn @decided()", "fn @tautology(%pred: bv1)"))?;
    let optimized = ir_passes::optimize(&tautology)?;
    assert_eq!(count(&optimized), 0, "{optimized}");

    // The same shape with an undecided branch keeps its entry read: there the
    // incoming value is what one path returns.
    let open = parse(&decided.to_string().replace("br_if 1:bv1", "br_if %pred").replace("fn @decided()", "fn @open(%pred: bv1)"))?;
    let l1 = canonical_body(&open, &ir_passes::CANONICAL)?;
    assert_eq!((reads(&l1, 0, 4), count(&l1)), (1, 1), "{l1}");
    Ok(())
}

#[test]
fn total_reads_promote_flags_and_high_register_numbers_as_ordinary_cells() -> Result<(), String> {
    use ir_core::{MemoryContract, observation::*};
    let source = parse("fn @cells() -> (bv1, bv64) {
        entry:
            write_reg[65515, bv1] 1:bv1
            write_reg[61504, bv64] 42:bv64
            %a:bv1 = read_reg[65515, bv1]
            %b:bv64 = read_reg[61504, bv64]
            ret %a, %b
    }")?;
    let contract = ObservationContract::canonical(MemoryContract::PreciseFaults, HostBus::PlainRam);
    let body = canonical_body(&source, &contract)?;
    assert!(!body.blocks[0].insts.iter().any(|i| matches!(i.op, Op::ReadReg(..))));
    let (result, _, regs) = eval(&body, &[], false)?;
    assert_eq!(result?, Exit::Return(vec![Bits::from_u64(Width::B1, 1), Bits::from_u64(Width::B64, 42)]));
    assert_eq!(regs[&RegId(65515)].low_u64(), 1);
    assert_eq!(regs[&RegId(61504)].low_u64(), 42);
    Ok(())
}

#[test]
fn unused_fallible_read_stays_on_its_path_and_observes_committed_state() -> Result<(), Box<dyn std::error::Error>> {
    use ir_core::{MemoryContract, observation::*};
    let source = parse("fn @partial(%take:bv1) -> () {
        entry:
            br_if %take, fault, done
        fault:
            write_reg[0, bv32] 17:bv32
            %ignored:bv1 = read_reg[65535, bv1]
            jump done
        done:
            ret
    }")?;
    let contract = ObservationContract::replay(ExecutionPolicy::new(MemoryContract::PreciseFaults,
        ReadPolicy::Fallible, Addressing::Flat, IoPolicy::Ordinary, HostBus::PlainRam), ReplayLayout::new([], [])?)?;
    let body = canonical_body(&source, &contract)?;
    for taken in [false, true] {
        let (exit, _, regs) = eval(&body, &[Bits::from_u64(Width::B1, taken.into())], false)?;
        if taken {
            assert!(exit.is_err());
            assert_eq!(regs[&RegId(0)], val(17));
        } else {
            assert_eq!(exit?, Exit::Return(vec![]));
            assert_eq!(regs[&RegId(0)], val(9));
        }
    }
    Ok(())
}

#[test]
fn instruction_stepping_retains_even_pure_window_boundaries() -> Result<(), Box<dyn std::error::Error>> {
    use ir_core::{MemoryContract, observation::*, provenance::{Address, Provenance, Site, SourceInst}};
    use ir_passes::{ReadOnlyImage, canonicalize};
    let body = parse("fn @phases() -> () {
        entry:
            jump next
        next:
            write_reg[3, bv32] 1:bv32
            write_reg[3, bv32] 2:bv32
            ret
    }")?;
    let phases = Provenance::from([(Site::Term(BlockId(0)), std::sync::Arc::from([SourceInst {
        address: Address { context: ContextId(0), pc: 0x400 }, bytes: Box::from([1, 2]),
    }]))]);
    let contract = ObservationContract::instruction(ExecutionPolicy::new(MemoryContract::PreciseFaults,
        ReadPolicy::Fallible, Addressing::Flat, IoPolicy::Ordinary, HostBus::GenericBus))?;
    let sites = canonicalize(ir_passes::VerifiedBody::new(body, phases.clone(), &contract)?, &ReadOnlyImage::new(&[])?)?;
    let body = sites.transformed.body.function();
    assert_eq!(sites.transformed.body.provenance(), &phases);
    assert_eq!(sites.terminators, [BlockId(0), BlockId(1)]);
    assert_eq!(body.blocks[1].insts[0].args[0], Operand::Imm(val(1)));
    assert_eq!(body.blocks[1].insts[1].args[0], Operand::Imm(val(2)));
    Ok(())
}
