use std::collections::BTreeMap;

use ir_core::{
    ast::{BlockId, Bits, ContextId, Function, RegId, Term, Width},
    provenance::Address,
    text::parse,
};
use ir_eval::{Event, Executable, Exit, MachineEnv};

use super::{CalleeReturn, inline_call};

/// Registers only: the lifted functions below touch nothing else.
struct Registers(BTreeMap<RegId, Bits>);

impl MachineEnv for Registers {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(id, width) => Ok(Some(self.0.get(&id).cloned().unwrap_or_else(|| Bits::from_u64(width, 0)))),
            Event::WriteReg(id, value) => {
                self.0.insert(id, value.clone());
                Ok(None)
            }
            other @ (Event::ReadMem(..) | Event::WriteMem(..) | Event::ReadInput(..) | Event::Trap(_)
            | Event::Barrier(_) | Event::DeviceRead(..) | Event::DeviceWrite(..)) => Err(format!("unexpected event {other:?}")),
        }
    }
}

fn run(f: &Function, r0: u64) -> Result<(Exit, u64), String> {
    let mut host = Registers([(RegId(0), Bits::from_u64(Width::B32, r0))].into());
    let exit = Executable::new(f)?.start(&[])?.run(&mut host, 1000)?;
    Ok((exit, host.0[&RegId(0)].low_u64()))
}

const THUMB: ContextId = ContextId(1);

/// Calls the doubling helper at 0x2000 with return address 0x1004 (Thumb), adds one.
const CALLER: &str = "fn @caller() -> () {
  entry:
    write_reg[14, bv32] 0x1005:bv32
    call 1:bv32, 0x2000:bv32, back
  back:
    %r: bv32 = read_reg[0, bv32]
    %next: bv32 = add %r, 1:bv32
    write_reg[0, bv32] %next
    indirect_jump 1:bv32, 0x9000:bv32
}";

/// Doubles r0 through a call to 0x3000 (return address 0x2004), then returns to lr.
const MIDDLE: &str = "fn @middle() -> () {
  entry:
    %lr: bv32 = read_reg[14, bv32]
    write_reg[4, bv32] %lr
    write_reg[14, bv32] 0x2005:bv32
    call 1:bv32, 0x3000:bv32, after
  after:
    %saved: bv32 = read_reg[4, bv32]
    %target: bv32 = and %saved, 0xfffffffe:bv32
    indirect_jump 1:bv32, %target
}";

const LEAF: &str = "fn @leaf() -> () {
  entry:
    %v: bv32 = read_reg[0, bv32]
    %w: bv32 = shl %v, 1:bv32
    write_reg[0, bv32] %w
    %lr: bv32 = read_reg[14, bv32]
    %target: bv32 = and %lr, 0xfffffffe:bv32
    indirect_jump 1:bv32, %target
}";

fn calls(f: &Function) -> usize {
    f.blocks.iter().filter(|b| matches!(b.term, Term::Call { .. })).count()
}

#[test]
fn nested_callees_continue_at_their_return_addresses() -> Result<(), String> {
    let (caller, middle, leaf) = (parse(CALLER)?, parse(MIDDLE)?, parse(LEAF)?);
    let once = inline_call(&caller, BlockId(0), &middle, CalleeReturn::Jump(Address { context: THUMB, pc: 0x1004 }))?;
    assert_eq!(calls(&once.function), 1, "the middle function's own call stays a call");
    // The middle function's call block, renumbered, is the next call site.
    let site = once.callee[0];
    let twice = inline_call(&once.function, site, &leaf, CalleeReturn::Jump(Address { context: THUMB, pc: 0x2004 }))?.function;
    assert_eq!(calls(&twice), 0);
    for x in [0, 1, 7, 0x8000_0000, 0xffff_ffff] {
        let (exit, r0) = run(&twice, x)?;
        assert_eq!(exit, Exit::IndirectJump(Address { context: THUMB, pc: 0x9000 }), "{x:#x}");
        assert_eq!(r0, (2 * x + 1) & 0xffff_ffff, "{x:#x}");
    }
    Ok(())
}

#[test]
fn a_callee_that_returns_elsewhere_still_leaves_the_function() -> Result<(), String> {
    let caller = parse(CALLER)?;
    let leaf = parse(&LEAF.replace("%target: bv32 = and %lr, 0xfffffffe:bv32", "%target: bv32 = add %lr, 15:bv32"))?;
    let back = CalleeReturn::Jump(Address { context: THUMB, pc: 0x1004 });
    let inlined = inline_call(&caller, BlockId(0), &leaf, back)?.function;
    let (exit, r0) = run(&inlined, 5)?;
    assert_eq!(exit, Exit::IndirectJump(Address { context: THUMB, pc: 0x1014 }));
    assert_eq!(r0, 10, "the continuation did not run");
    // Only a call terminator can be inlined, and only a callee without parameters.
    assert!(inline_call(&caller, BlockId(1), &leaf, back).is_err());
    let with_param = parse("fn @p(%x: bv32) -> () { entry:\n indirect_jump 1:bv32, %x\n}")?;
    assert!(inline_call(&caller, BlockId(0), &with_param, back).is_err());
    Ok(())
}

#[test]
fn discharge_return_guards_folds_intact_slot_and_retains_clobbered_slot() -> Result<(), String> {
    let intact = parse("fn @intact() -> () {
      bb0:
        write_reg[14, bv32] 0x080d74e9:bv32
        jump bb1
      bb1:
        %sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = add %sp, 0xfffffffc:bv32
        %lr: bv32 = read_reg[14, bv32]
        write_mem[bv32, le, align=1] %slot, %lr
        br_if 0:bv1, bb2, bb3
      bb2:
        jump bb3
      bb3:
        %ret: bv32 = read_mem[bv32, le, align=1] %slot
        %t: bv1 = extract[0, bv1] %ret
        %mask: bv32 = select %t, 0xfffffffe:bv32, 0xfffffffc:bv32
        %pc: bv32 = and %ret, %mask
        %ctx: bv32 = zext[bv32] %t
        %ok_c: bv1 = eq %ctx, 1:bv32
        %ok_p: bv1 = eq %pc, 0x080d74e8:bv32
        %ok: bv1 = and %ok_c, %ok_p
        br_if %ok, bb4, bb5
      bb4:
        indirect_jump 1:bv32, 0x08001000:bv32
      bb5:
        indirect_jump %ctx, %pc
    }")?;
    let mut folded = intact.clone();
    let (count, _remap) = super::discharge_return_guards(&mut folded, Some((RegId(13), 4096)))?;
    assert_eq!(count, 1, "intact saved-lr guard must fold");
    assert_eq!(
        folded.blocks.iter().filter(|b| matches!(b.term, Term::IndirectJump { .. })).count(),
        1,
        "fallback indirect jump must be pruned"
    );

    // Mutated callee clobbering the saved-lr slot (or writing any aliasing pointer) MUST retain bb5.
    let mut clobbered = parse("fn @clobbered(%alias: bv32) -> () {
      bb0:
        write_reg[14, bv32] 0x080d74e9:bv32
        jump bb1
      bb1:
        %sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = add %sp, 0xfffffffc:bv32
        %lr: bv32 = read_reg[14, bv32]
        write_mem[bv32, le, align=1] %slot, %lr
        write_mem[bv32, le, align=1] %alias, 0xdeadbeef:bv32
        %ret: bv32 = read_mem[bv32, le, align=1] %slot
        %t: bv1 = extract[0, bv1] %ret
        %mask: bv32 = select %t, 0xfffffffe:bv32, 0xfffffffc:bv32
        %pc: bv32 = and %ret, %mask
        %ctx: bv32 = zext[bv32] %t
        %ok_c: bv1 = eq %ctx, 1:bv32
        %ok_p: bv1 = eq %pc, 0x080d74e8:bv32
        %ok: bv1 = and %ok_c, %ok_p
        br_if %ok, bb2, bb3
      bb2:
        indirect_jump 1:bv32, 0x08001000:bv32
      bb3:
        indirect_jump %ctx, %pc
    }")?;
    let (count_mut, _) = super::discharge_return_guards(&mut clobbered, Some((RegId(13), 4096)))?;
    assert_eq!(count_mut, 0, "aliasing write must retain fallback guard");
    assert_eq!(
        clobbered.blocks.iter().filter(|b| matches!(b.term, Term::IndirectJump { .. })).count(),
        2
    );

    // Checkpoint B regression: bv32 wrap past 0 (two large negative adds) MUST retain fallback.
    let mut wrapped = parse("fn @wrapped() -> () {
      bb0:
        write_reg[14, bv32] 0x080d74e9:bv32
        %sp: bv32 = read_reg[13, bv32]
        %a: bv32 = add %sp, 0x80000000:bv32
        %slot: bv32 = add %a, 0x8b000000:bv32
        %lr: bv32 = read_reg[14, bv32]
        write_mem[bv32, le, align=1] %slot, %lr
        %ret: bv32 = read_mem[bv32, le, align=1] %slot
        %t: bv1 = extract[0, bv1] %ret
        %mask: bv32 = select %t, 0xfffffffe:bv32, 0xfffffffc:bv32
        %pc: bv32 = and %ret, %mask
        %ctx: bv32 = zext[bv32] %t
        %ok_c: bv1 = eq %ctx, 1:bv32
        %ok_p: bv1 = eq %pc, 0x080d74e8:bv32
        %ok: bv1 = and %ok_c, %ok_p
        br_if %ok, bb1, bb2
      bb1:
        indirect_jump 1:bv32, 0x08001000:bv32
      bb2:
        indirect_jump %ctx, %pc
    }")?;
    assert_eq!(super::discharge_return_guards(&mut wrapped, Some((RegId(13), 4096)))?.0, 0);

    // Checkpoint B regression: resumable Op::Trap between saved-lr store and reload MUST retain fallback.
    let mut trapped = parse("fn @trapped() -> () {
      bb0:
        write_reg[14, bv32] 0x080d74e9:bv32
        %sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = add %sp, 0xfffffffc:bv32
        %lr: bv32 = read_reg[14, bv32]
        write_mem[bv32, le, align=1] %slot, %lr
        trap arch(1)
        %ret: bv32 = read_mem[bv32, le, align=1] %slot
        %t: bv1 = extract[0, bv1] %ret
        %mask: bv32 = select %t, 0xfffffffe:bv32, 0xfffffffc:bv32
        %pc: bv32 = and %ret, %mask
        %ctx: bv32 = zext[bv32] %t
        %ok_c: bv1 = eq %ctx, 1:bv32
        %ok_p: bv1 = eq %pc, 0x080d74e8:bv32
        %ok: bv1 = and %ok_c, %ok_p
        br_if %ok, bb1, bb2
      bb1:
        indirect_jump 1:bv32, 0x08001000:bv32
      bb2:
        indirect_jump %ctx, %pc
    }")?;
    assert_eq!(super::discharge_return_guards(&mut trapped, Some((RegId(13), 4096)))?.0, 0);
    Ok(())
}

#[test]
fn a_ret_callee_continues_at_the_continuation() -> Result<(), String> {
    let caller = parse(CALLER)?;
    let double = parse("fn @double() -> () {
      entry:
        %v: bv32 = read_reg[0, bv32]
        %big: bv1 = ult 100:bv32, %v
        br_if %big, out, twice
      twice:
        %w: bv32 = shl %v, 1:bv32
        write_reg[0, bv32] %w
        ret
      out:
        indirect_jump 1:bv32, 0x7000:bv32
    }")?;
    let inlined = inline_call(&caller, BlockId(0), &double, CalleeReturn::Ret)?.function;
    assert_eq!(run(&inlined, 5)?, (Exit::IndirectJump(Address { context: THUMB, pc: 0x9000 }), 11));
    // The callee's own exit leaves the function.
    assert_eq!(run(&inlined, 200)?, (Exit::IndirectJump(Address { context: THUMB, pc: 0x7000 }), 200));
    // Neither mode accepts the other's return.
    assert!(inline_call(&caller, BlockId(0), &double, CalleeReturn::Jump(Address { context: THUMB, pc: 0x1004 })).is_err());
    let valued = parse("fn @v() -> bv32 { entry:\n ret 1:bv32\n}")?;
    assert!(inline_call(&caller, BlockId(0), &valued, CalleeReturn::Ret).is_err());
    Ok(())
}

#[test]
fn a_callee_that_never_returns_drops_the_continuation() -> Result<(), String> {
    let caller = parse("fn @caller(%c: bv1) -> () {
      entry:
        br_if %c, out, calling
      calling:
        call 1:bv32, 0x2000:bv32, back
      back:
        ret
      out:
        ret
    }")?;
    let away = parse("fn @away() -> () { entry:\n indirect_jump 1:bv32, 0x3000:bv32\n}")?;
    let inlined = inline_call(&caller, BlockId(1), &away, CalleeReturn::Ret)?;
    assert_eq!(inlined.caller, [Some(BlockId(0)), Some(BlockId(1)), None, Some(BlockId(2))]);
    assert_eq!(inlined.callee, [BlockId(3)]);
    let mut host = Registers(BTreeMap::new());
    let exit = Executable::new(&inlined.function)?.start(&[Bits::from_u64(Width::B1, 0)])?.run(&mut host, 100)?;
    assert_eq!(exit, Exit::IndirectJump(Address { context: THUMB, pc: 0x3000 }));
    // Callee values take IDs the caller leaves free, even below its largest one.
    let numbered = parse("fn @f() -> () {\n entry:\n %4294967295: bv8 = const 0:bv8\n call 1:bv32, 0x2000:bv32, back\n back:\n ret\n}")?;
    let valued = parse("fn @v() -> () {\n entry:\n %0: bv8 = const 1:bv8\n ret\n}")?;
    let inlined = inline_call(&numbered, BlockId(0), &valued, CalleeReturn::Ret)?;
    let ids: Vec<u32> = inlined.function.blocks.iter().flat_map(|b| &b.insts).flat_map(|i| &i.results).map(|r| r.id.0).collect();
    assert_eq!(ids, [u32::MAX, 0]);
    Ok(())
}

#[test]
fn acyclic_graphs_are_told_apart_from_loops() -> Result<(), String> {
    assert!(super::is_acyclic(&parse(MIDDLE)?));
    assert!(super::is_acyclic(&parse("fn @d(%c: bv1) -> () { entry:\n br_if %c, a, b\n a:\n jump j\n b:\n jump j\n j:\n ret\n}")?));
    assert!(!super::is_acyclic(&parse("fn @l(%c: bv1) -> () { entry:\n jump h\n h:\n br_if %c, h, x\n x:\n ret\n}")?));
    Ok(())
}
