//! Execute the exact verified CFG consumed by recover. The evaluator supplies
//! bitvector and edge semantics; the host below supplies byte RAM and calls.
use super::*;
use ir_core::text::parse;
use ir_eval::{Executable, Exit, Step, memory::Ram};

const SP: usize = 0x208;
const TOKEN: u64 = 0x1234_5678_89ab_cdef;
const CELL: usize = 0x40;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Shape {
    Local, Restore, Loan, Canary, LoadThenOverwrite,
    LateCanary, IndexedRead, PrivatePointer, PrivateAfterCall, StackArgument, ReloadWrite, ReturnPointer, UnknownPointer,
    CanaryEscape, CanaryAtReturn, BypassCanary, IndexedAlias, PublishedLoan, PrivateAlias,
    IndexedWrite, Escaped, InteriorArgument, Dynamic, WrongPop, Partial, LostFrame,
    Clobbered, Duplicate, Overlap, BelowLoan,
}
use Shape::*;

// Precision of (machine return, intact slot), independent of concrete semantics.
fn expected(shape: Shape, contract: FrameContract) -> (bool, bool) {
    match shape {
        Local | Restore => (true, true),
        LoadThenOverwrite => (true, false),
        WrongPop | Dynamic | LostFrame => (false, true),
        IndexedRead | IndexedAlias => (true, true),
        Loan | Canary | LateCanary if contract == FrameContract::AbiPrivateLocals => (true, true),
        PrivatePointer | PrivateAfterCall | ReturnPointer | UnknownPointer if contract == FrameContract::AbiPrivateLocals => (true, false),
        Loan | Canary | LateCanary | PrivatePointer | PrivateAfterCall | StackArgument | IndexedWrite | Escaped
        | ReturnPointer | UnknownPointer | ReloadWrite | CanaryEscape | CanaryAtReturn | BypassCanary | PublishedLoan | PrivateAlias
        | InteriorArgument | Partial | Clobbered | Duplicate | Overlap | BelowLoan => (false, false),
    }
}

fn program(shape: Shape, abi: &Abi<'_>, seed: u64) -> Result<Function, String> {
    let arg = abi.args[0].0;
    let depth = 128 + 16 * (seed % 4);
    let index = 2 + (seed >> 8) % 4;
    let byte = (seed >> 16) % 8;
    let local = 48 + 8 * ((seed >> 24) % 4);
    let slot = if shape == BelowLoan { 40 } else if shape == CanaryAtReturn { 0 } else { 24 };
    let canary = "write_mem[bv64, le, align=1] %guard, %encoded";
    let mut entry = "";
    let mut effect = String::new();
    let mut callee = None;
    let mut base = "%sp";
    let mut pop = 8;
    let mut after_load = "";
    match shape {
        Local => effect.push_str("write_mem[bv64, le, align=1] %local, 37:bv64"),
        LoadThenOverwrite => after_load = "write_mem[bv64, le, align=1] %top, 0:bv64",
        Restore | Dynamic | LostFrame => {
            effect.push_str("write_reg[5, bv64] %sp
                %new: bv64 = sub %sp, %size
                write_reg[4, bv64] %new");
            if shape == LostFrame { effect.push_str("\nwrite_reg[5, bv64] %local"); }
            base = if shape == Dynamic { "%current" } else { "%fp" };
        }
        Loan | Escaped | InteriorArgument => {
            effect = if shape == Loan {
                format!("write_reg[{arg}, bv64] %loan")
            } else if shape == Escaped {
                format!("write_mem[bv64, le, align=1] {CELL}:bv64, %loan")
            } else {
                // The inexact argument points *into* the return word, not
                // to an unrelated exact lower local protected by the ABI.
                format!("%interior: bv64 = add %loan, %size\nwrite_reg[{arg}, bv64] %interior")
            };
            callee = Some(if shape == Escaped { 2 } else if shape == InteriorArgument { 3 } else { 1 });
        }
        IndexedRead | IndexedWrite | IndexedAlias => {
            let start = if shape == IndexedRead { 72 } else if shape == IndexedAlias { local + index * 8 } else { index * 8 };
            if shape == IndexedAlias { entry = "write_mem[bv64, le, align=1] %local, 37:bv64"; }
            let access = if shape != IndexedWrite {
                "%value: bv64 = read_mem[bv64, le, align=1] %addr\nwrite_reg[0, bv64] %value"
            } else { "write_mem[bv64, le, align=1] %addr, 0:bv64" };
            effect = format!("%array: bv64 = sub %sp, {start}:bv64
                %idx: bv64 = read_reg[11, bv64]
                %stride: bv64 = mul %idx, 8:bv64
                %addr: bv64 = add %array, %stride
                {access}");
        }
        PrivatePointer | PrivateAfterCall | StackArgument | ReloadWrite | ReturnPointer | UnknownPointer | PublishedLoan | PrivateAlias => {
            let pointer = if shape == ReturnPointer { "%sp" } else if shape == UnknownPointer {
                entry = "%unknown: bv64 = add %loan, %size";
                "%unknown"
            } else { "%loan" };
            effect = format!("write_mem[bv64, le, align=1] %local, {pointer}");
            if shape == StackArgument {
                effect = format!("%stack_arg: bv64 = add %floor, {}:bv64
                    write_mem[bv64, le, align=1] %stack_arg, %loan
                    jump invoke
                  invoke:", 8 + abi.call_stack_home);
                callee = Some(7);
            } else if shape == PublishedLoan {
                effect.push_str(&format!("\nwrite_reg[{arg}, bv64] %local"));
                callee = Some(5);
            } else if matches!(shape, ReloadWrite | PrivateAlias) {
                effect.push_str("\n%copy: bv64 = read_mem[bv64, le, align=1] %local");
                if shape == PrivateAlias {
                    effect.push_str(&format!("\nwrite_reg[{arg}, bv64] %copy"));
                    callee = Some(6);
                } else {
                    effect.push_str("\n%alias: bv64 = add %copy, 32:bv64
                        write_mem[bv64, le, align=1] %alias, 0:bv64");
                }
            }
        }
        WrongPop => pop = 16,
        Partial => effect = format!("%byte: bv64 = add %sp, {byte}:bv64\nwrite_mem[bv8, le, align=1] %byte, 0:bv8"),
        Canary | LateCanary | Clobbered | Duplicate | Overlap | BelowLoan | CanaryEscape | CanaryAtReturn | BypassCanary => {
            if shape == Canary { entry = canary; } else { effect.push_str(canary); }
            if matches!(shape, LateCanary | BypassCanary) {
                effect.push_str("\njump check
                    check:
                    %raw: bv64 = read_mem[bv64, le, align=1] %guard
                    %decoded: bv64 = xor %raw, %sp
                    write_reg[0, bv64] %decoded");
            }
            if shape == Clobbered {
                effect.push_str("\nwrite_mem[bv64, le, align=1] %guard, 0:bv64");
            } else if shape == Duplicate {
                // Same bytes, but not a second publication of a derived pointer.
                effect.push_str(&format!("\nwrite_mem[bv64, le, align=1] %guard, {}:bv64", SP as u64 ^ seed));
            } else if shape == Overlap {
                // An otherwise admissible callee-save spill isolates the overlap check.
                effect.push_str("\n%cross: bv64 = sub %guard, 4:bv64
                    %saved: bv64 = read_reg[5, bv64]
                    write_mem[bv64, le, align=1] %cross, %saved");
            }
            let loan = if shape == CanaryEscape { "%guard" } else { "%loan" };
            effect.push_str(&format!("\nwrite_reg[{arg}, bv64] {loan}"));
            callee = Some(1);
        }
    }
    let next = callee.map_or_else(|| "jump merge".to_owned(), |pc| format!("call 0:bv32, {pc}:bv64, merge"));
    let enter = if shape == PrivateAfterCall {
        "call 0:bv32, 4:bv64, body"
    } else if shape == BypassCanary {
        "%take: bv1 = read_reg[19, bv1]\nbr_if %take, body, check"
    } else if shape == LateCanary {
        "%take: bv1 = read_reg[19, bv1]\nbr_if %take, body, merge"
    } else { "jump body" };
    let f = parse(&format!("fn @frame() -> () {{
        entry:
            %sp: bv64 = read_reg[4, bv64]
            %size: bv64 = read_reg[10, bv64]
            %local: bv64 = sub %sp, {local}:bv64
            %loan: bv64 = sub %sp, 32:bv64
            %guard: bv64 = sub %sp, {slot}:bv64
            %encoded: bv64 = xor %sp, {seed}:bv64
            %floor: bv64 = sub %sp, {depth}:bv64
            write_reg[4, bv64] %floor
            {entry}
            {enter}
        body:
            {effect}
            {next}
        merge:
            %fp: bv64 = read_reg[5, bv64]
            %current: bv64 = read_reg[4, bv64]
            %choose: bv1 = read_reg[19, bv1]
            br_if %choose, direct, offset
        direct: jump exit({base})
        offset:
            %restored: bv64 = add %floor, {depth}:bv64
            jump exit(%restored)
        exit(%top: bv64):
            write_reg[4, bv64] %top
            %target: bv64 = read_mem[bv64, le, align=1] %top
            {after_load}
            %after: bv64 = add %top, {pop}:bv64
            write_reg[4, bv64] %after
            indirect_jump 0:bv32, %target
    }}"))?;
    Ok(f)
}

#[derive(Debug)]
struct Observation { slot: u64, target: u64, sp: u64, exit: BlockId }

impl Observation {
    fn machine_return(&self) -> bool {
        self.target == TOKEN && self.sp == SP as u64 + 8
    }
}

fn word(ram: &Ram, at: usize) -> u64 {
    u64::from_le_bytes(ram.bytes[at..at + 8].try_into().expect("8-byte slice"))
}

fn execute(code: &Executable<'_>, abi: &Abi<'_>, seed: u64, direct: bool) -> Result<Observation, String> {
    let mut ram = Ram { bytes: vec![0; SP + 48], ..Ram::default() };
    ram.bytes[SP..SP + 8].copy_from_slice(&TOKEN.to_le_bytes());
    for (r, value) in [(4, SP as u64), (5, 0), (10, 32 + seed % 8), (11, 2 + (seed >> 8) % 4)] {
        ram.regs.insert(RegId(r), Bits::from_u64(Width::B64, value));
    }
    ram.regs.insert(RegId(19), Bits::from_u64(Width::B1, direct.into()));
    let mut machine = code.start(&[])?;
    for _ in 0..64 {
        let site = machine.site();
        let Step::Exit(exit) = machine.step(&mut ram)? else { continue };
        let sp = ram.regs[&abi.stack_pointer].low_u64();
        match exit {
            Exit::Call(callee) => {
                // At a machine call, SP already includes its pushed word.
                let floor = sp as usize + 8;
                ram.bytes[floor..floor + usize::from(abi.call_stack_home)].fill(0xa5);
                let address = match callee.pc {
                    1 | 3 => ram.regs[&abi.args[0]].low_u64() as usize,
                    2 => word(&ram, CELL) as usize + 32,
                    4 => floor,
                    5 => word(&ram, ram.regs[&abi.args[0]].low_u64() as usize) as usize + 32,
                    6 => ram.regs[&abi.args[0]].low_u64() as usize + 32,
                    7 => word(&ram, floor + usize::from(abi.call_stack_home)) as usize + 32,
                    _ => unreachable!(),
                };
                ram.bytes[address] = 0;
                ram.regs.insert(abi.stack_pointer, Bits::from_u64(Width::B64, sp + 8));
            }
            Exit::IndirectJump(target) => {
                let Some(Site::Term(exit)) = site else { unreachable!() };
                assert_eq!(target.context, ContextId(0));
                return Ok(Observation { target: target.pc, slot: word(&ram, SP), sp, exit });
            }
            other @ (Exit::Return(_) | Exit::Trap(_)) => panic!("unexpected exit: {other:?}"),
        }
    }
    Err("frame oracle exhausted its step bound".into())
}

fn check(shape: Shape, abi: &Abi<'_>, seed: u64) -> Result<(), String> {
    let f = program(shape, abi, seed)?;
    let code = Executable::new(&f)?;
    let paths = [execute(&code, abi, seed, false)?, execute(&code, abi, seed, true)?];
    assert_eq!(paths.iter().all(Observation::machine_return),
        !matches!(shape, IndexedWrite | Escaped | InteriorArgument | Dynamic | WrongPop | Partial | LostFrame
            | CanaryAtReturn | ReloadWrite | PublishedLoan | PrivateAlias | StackArgument),
        "{shape:?} {seed:x} {paths:?}");
    assert_eq!(paths.iter().all(|p| p.slot == TOKEN),
        !matches!(shape, IndexedWrite | Escaped | InteriorArgument | Partial | LoadThenOverwrite
            | CanaryAtReturn | ReloadWrite | PublishedLoan | PrivateAlias | StackArgument),
        "{shape:?} {seed:x} {paths:?}");
    for contract in [FrameContract::AbiPrivateLocals, FrameContract::StrictFlatMemory] {
        let frame = if contract == FrameContract::AbiPrivateLocals { recover(&f, abi)? }
            else { recover_with_contract(&f, abi, contract)? };
        for path in &paths {
            if frame.machine_returns.contains_key(&path.exit) {
                assert!(path.machine_return(), "unsound return {contract:?} {shape:?} {seed:x} {path:?}");
                assert_eq!(frame.exit_sp, Some(8));
            }
            if frame.return_slot_intact {
                assert_eq!(path.slot, TOKEN, "unsound slot {contract:?} {shape:?} {seed:x} {path:?}");
            }
        }
        if shape == IndexedAlias {
            assert!(frame.scoped.is_empty());
            assert!(frame.slots.values().all(|s| s.lifetime == SlotLifetime::Escaping));
        }
        let proofs = (frame.machine_returns.contains_key(&paths[0].exit), frame.return_slot_intact);
        assert_eq!(proofs, expected(shape, contract), "{contract:?} {shape:?} {seed:x} {paths:?}");
    }
    Ok(())
}

#[test]
fn return_slot_against_concrete_paths() -> Result<(), String> {
    let mut seed = 0x63ac_70eb_07d2_b389u64;
    for abi in [&arch_common::abi::SYSV, &arch_common::abi::WIN64] {
        for shape in [Local, Restore, Loan, Canary, LoadThenOverwrite, LateCanary, IndexedRead, PrivatePointer,
            IndexedWrite, Escaped, InteriorArgument, Dynamic, WrongPop, Partial, LostFrame,
            Clobbered, Duplicate, Overlap, BelowLoan, IndexedAlias, CanaryAtReturn, CanaryEscape,
            BypassCanary, PrivateAfterCall, StackArgument, ReloadWrite, ReturnPointer, UnknownPointer, PublishedLoan, PrivateAlias] {
            // Fixed boundary case: index 2 and a one-byte write at +3.
            check(shape, abi, 3 << 16)?;
            for _ in 0..7 {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                check(shape, abi, seed)?;
            }
        }
    }
    Ok(())
}

#[test]
fn tail_pointer_can_expose_the_entry_word() -> Result<(), String> {
    for abi in [&arch_common::abi::SYSV, &arch_common::abi::WIN64] {
        let arg = abi.args[0].0;
        let f = parse(&format!("fn @tail_pointer() -> () {{
            entry:
                %sp: bv64 = read_reg[4, bv64]
                %local: bv64 = sub %sp, 32:bv64
                write_reg[4, bv64] %local
                write_mem[bv64, le, align=1] %local, %local
                %copy: bv64 = read_mem[bv64, le, align=1] %local
                %adjusted: bv64 = add %copy, 32:bv64
                write_reg[{arg}, bv64] %adjusted
                write_reg[4, bv64] %sp
                indirect_jump 0:bv32, 256:bv64
        }}"))?;
        let callee = parse(&format!("fn @callee() -> () {{
            entry:
                %p: bv64 = read_reg[{arg}, bv64]
                write_mem[bv64, le, align=1] %p, 0:bv64
                ret
        }}"))?;
        let mut ram = Ram { bytes: vec![0; SP + 8], ..Ram::default() };
        ram.regs.insert(abi.stack_pointer, Bits::from_u64(Width::B64, SP as u64));
        ram.bytes[SP..].copy_from_slice(&TOKEN.to_le_bytes());
        let mut run = Executable::new(&f)?.start(&[])?;
        let exit = loop {
            let site = run.site();
            if let Step::Exit(exit) = run.step(&mut ram)? {
                assert!(matches!(exit, Exit::IndirectJump(target) if target.pc == 256));
                let Some(Site::Term(block)) = site else { unreachable!() };
                break block;
            }
        };
        assert_eq!(word(&ram, SP), TOKEN);
        assert_eq!(ram.regs[&abi.stack_pointer].low_u64(), SP as u64);
        let mut tail = Executable::new(&callee)?.start(&[])?;
        while let Step::Advanced(_) = tail.step(&mut ram)? {}
        assert_eq!(word(&ram, SP), 0);
        let frame = recover(&f, abi)?;
        assert!(!frame.return_slot_intact);
        assert!(!frame.tail_ready.contains(&exit));
    }
    Ok(())
}

#[test]
fn tail_transfer_needs_the_entry_word() -> Result<(), String> {
    for abi in [&arch_common::abi::SYSV, &arch_common::abi::WIN64] {
        for store in ["", "write_mem[bv8, le, align=1] %sp, 0:bv8"] {
            let f = parse(&format!("fn @tail() -> () {{
                entry:
                    %sp: bv64 = read_reg[4, bv64]
                    {store}
                    indirect_jump 0:bv32, 256:bv64
            }}"))?;
            let path = execute(&Executable::new(&f)?, abi, 0, true)?;
            assert_eq!((path.target, path.sp), (256, SP as u64));
            assert_eq!(path.slot == TOKEN, store.is_empty());
            for contract in [FrameContract::AbiPrivateLocals, FrameContract::StrictFlatMemory] {
                let frame = recover_with_contract(&f, abi, contract)?;
                assert!(frame.machine_returns.is_empty());
                assert_eq!(frame.return_slot_intact, path.slot == TOKEN);
                assert_eq!(frame.tail_ready.contains(&path.exit), path.slot == TOKEN);
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Mutant {
    InexactWrite, ExitSp, PartialWrite, Publication, Reachability, SideExit, SavedSpUse,
    BorrowOverlap, BorrowExit, TailPublication, MissingBorrower, MissingLink,
}

thread_local! {
    static MUTANT: std::cell::Cell<Option<Mutant>> = const { std::cell::Cell::new(None) };
}

pub(super) fn ignoring(check: Mutant) -> bool { MUTANT.get() == Some(check) }

fn weakened(f: &Function, abi: &Abi<'_>, mutant: Mutant) -> Result<Frame, String> {
    MUTANT.set(Some(mutant));
    let frame = recover(f, abi);
    MUTANT.set(None);
    frame
}

#[test]
fn pointer_publication_cannot_reach_a_sibling_return() -> Result<(), String> {
    for abi in [&arch_common::abi::SYSV, &arch_common::abi::WIN64] {
        for offset in [-64, 8] {
            if offset > 0 && abi.call_stack_home == 0 { continue; }
            let f = parse(&format!("fn @paths() -> () {{
                entry:
                    %sp: bv64 = read_reg[4, bv64]
                    %slot: bv64 = add %sp, {}:bv64
                    %loan: bv64 = sub %sp, 32:bv64
                    %floor: bv64 = sub %sp, 128:bv64
                    write_reg[4, bv64] %floor
                    %take: bv1 = read_reg[19, bv1]
                    br_if %take, spill, early
                spill:
                    write_mem[bv64, le, align=1] %slot, %loan
                    %reload: bv64 = read_mem[bv64, le, align=1] %slot
                    write_reg[{}, bv64] %reload
                    call 0:bv32, 6:bv64, late
                late:
                    %bad: bv64 = read_mem[bv64, le, align=1] %sp
                    %out: bv64 = add %sp, 8:bv64
                    write_reg[4, bv64] %out
                    indirect_jump 0:bv32, %bad
                early:
                    %ok: bv64 = read_mem[bv64, le, align=1] %sp
                    %after: bv64 = add %sp, 8:bv64
                    write_reg[4, bv64] %after
                    indirect_jump 0:bv32, %ok
            }}", offset as i64 as u64, abi.args[0].0))?;
            let code = Executable::new(&f)?;
            let good = execute(&code, abi, 0, false)?;
            let bad = execute(&code, abi, 0, true)?;
            assert!(good.machine_return() && !bad.machine_return());
            let frame = recover(&f, abi)?;
            assert!(frame.machine_returns.contains_key(&good.exit));
            assert!(!frame.machine_returns.contains_key(&bad.exit));
            assert!(!frame.return_slot_intact);
            assert!(recover_with_contract(&f, abi, FrameContract::StrictFlatMemory)?.machine_returns.is_empty());
            assert!(weakened(&f, abi, Mutant::Reachability)?.machine_returns.contains_key(&bad.exit));
        }
    }
    Ok(())
}

fn execute_link(f: &Function, abi: &Abi<'_>, token: u64, overwrite: Option<usize>) -> Result<(BlockId, u64, ContextId), String> {
    let mut ram = Ram { bytes: vec![0; SP + 8], ..Ram::default() };
    let (ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. }) = abi.return_address else { unreachable!() };
    for &saved in abi.callee_saved {
        ram.regs.insert(saved, Bits::from_u64(abi.pointer_width, u64::from(saved.0)));
    }
    ram.regs.insert(abi.stack_pointer, Bits::from_u64(abi.pointer_width, SP as u64));
    ram.regs.insert(reg, Bits::from_u64(abi.pointer_width, token));
    ram.regs.insert(RegId(3), Bits::from_u64(Width::B1, 0));
    let mut machine = Executable::new(f)?.start(&[])?;
    for _ in 0..64 {
        let site = machine.site();
        match machine.step(&mut ram)? {
            Step::Advanced(_) => {}
            Step::Exit(Exit::Call(_)) => {
                ram.regs.insert(reg, Bits::from_u64(abi.pointer_width, 0));
                if let Some(offset) = overwrite {
                    let p = ram.regs[&abi.args[0]].low_u64() as usize + offset;
                    ram.bytes[p..p + 4].fill(0);
                }
            }
            Step::Exit(Exit::IndirectJump(target)) => {
                let Some(Site::Term(id)) = site else { unreachable!() };
                assert_eq!(ram.regs[&abi.stack_pointer].low_u64(), SP as u64);
                return Ok((id, target.pc, target.context));
            }
            other => panic!("unexpected link exit {other:?}"),
        }
    }
    Err("link oracle exceeded step bound".into())
}

#[test]
fn saved_word_across_alignment_traps() -> Result<(), String> {
    let abi = &arch_common::abi::O32;
    let token = 0xffff_ffff_8123_4000;
    for (side, before, valid) in [
        ("trap_exit[5]", "jump save", true),
        ("ret", "jump save", false),
        ("jump save", "jump save", false),
        ("trap_exit[5]", "call 0:bv32, 4:bv64, save", false),
        ("trap_exit[5]", "write_reg[31, bv64] 0:bv64\njump save", false),
    ] {
        let f = parse(&format!("fn @save() -> () {{
            entry:
                %sp: bv64 = read_reg[29, bv64]
                %base: bv64 = sub %sp, 32:bv64
                write_reg[29, bv64] %base
                %fault: bv1 = read_reg[3, bv1]
                br_if %fault, side, next
            side: {side}
            next: {before}
            save:
                %addr: bv64 = add %base, 28:bv64
                %ra: bv64 = read_reg[31, bv64]
                %low: bv32 = trunc[bv32] %ra
                write_mem[bv32, be, align=4] %addr, %low
                %loan: bv64 = add %base, 16:bv64
                write_reg[4, bv64] %loan
                call 0:bv32, 8:bv64, out
            out:
                %word: bv32 = read_mem[bv32, be, align=4] %addr
                %link: bv64 = sext[bv64] %word
                write_reg[29, bv64] %sp
                indirect_jump 0:bv32, %link
        }}"))?;
        let (exit, pc, mode) = execute_link(&f, abi, token, (side == "ret").then_some(12))?;
        assert_eq!(recover(&f, abi)?.machine_returns.contains_key(&exit), valid, "{side} {before}");
        assert!(recover_with_contract(&f, abi, FrameContract::StrictFlatMemory)?.machine_returns.is_empty());
        if valid { assert_eq!((pc, mode), (token, ContextId(0))); }
        if side == "ret" {
            assert_ne!(pc, token);
            assert!(weakened(&f, abi, Mutant::SideExit)?.machine_returns.contains_key(&exit));
        }
    }
    Ok(())
}

#[test]
fn tail_callee_can_follow_an_owned_home_pointer_to_the_return_word() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let f = parse("fn @home() -> () {
      entry:
        %sp: bv64 = read_reg[4, bv64]
        %local: bv64 = sub %sp, 32:bv64
        %home: bv64 = add %sp, 8:bv64
        write_mem[bv64, le, align=8] %home, %local
        indirect_jump 0:bv32, 256:bv64
    }")?;
    let tail = parse("fn @tail() -> () {
      entry:
        %sp: bv64 = read_reg[4, bv64]
        %home: bv64 = add %sp, 8:bv64
        %local: bv64 = read_mem[bv64, le, align=8] %home
        %word: bv64 = add %local, 32:bv64
        write_mem[bv64, le, align=8] %word, 0:bv64
        ret
    }")?;
    let mut ram = Ram { bytes:vec![0; SP+40], ..Default::default() };
    ram.regs.insert(abi.stack_pointer,Bits::from_u64(Width::B64,SP as u64));
    ram.bytes[SP..SP+8].copy_from_slice(&TOKEN.to_le_bytes());
    let mut run = Executable::new(&f)?.start(&[])?;
    loop {
        if let Step::Exit(exit) = run.step(&mut ram)? {
            assert!(matches!(exit,Exit::IndirectJump(target) if target.pc == 256));
            break;
        }
    }
    assert_eq!(word(&ram,SP),TOKEN);
    let mut run = Executable::new(&tail)?.start(&[])?;
    while matches!(run.step(&mut ram)?,Step::Advanced(_)) {}
    assert_eq!(word(&ram,SP),0);
    assert_eq!(recover(&f,abi)?.return_slot_rejection,Some(ReturnRejection::EscapingReturnSlot));
    assert_eq!(weakened(&f,abi,Mutant::TailPublication)?.return_slot_rejection,None);
    Ok(())
}

#[test]
fn a_link_outside_the_private_spill_region_requires_a_borrower() -> Result<(), String> {
    let abi = &arch_common::abi::O32;
    // The link slot has two writes, so only the higher s0 spill qualifies
    // for lower-local isolation. The actual argument aliases the link.
    let f = parse("fn @owner() -> () {
      entry: %sp: bv64 = read_reg[29, bv64]
        %base: bv64 = sub %sp, 40:bv64
        %slot: bv64 = add %base, 20:bv64
        %local: bv64 = add %base, 24:bv64
        %high: bv64 = add %base, 32:bv64
        %saved: bv64 = read_reg[16, bv64]
        write_mem[bv64, be, align=8] %high, %saved
        write_mem[bv32, be, align=4] %local, 0:bv32
        write_mem[bv32, be, align=4] %slot, 0:bv32
        %ra: bv64 = read_reg[31, bv64]
        %word: bv32 = trunc[bv32] %ra
        write_mem[bv32, be, align=4] %slot, %word
        write_reg[4, bv64] %slot
        write_reg[29, bv64] %base
        call 0:bv32, 8:bv64, out
      out: write_reg[4, bv64] 0:bv64
        %raw: bv32 = read_mem[bv32, be, align=4] %slot
        %dest: bv64 = sext[bv64] %raw
        write_reg[29, bv64] %sp
        indirect_jump 0:bv32, %dest }")?;
    let token = 0xffff_ffff_8123_4000;
    let (exit, pc, _) = execute_link(&f, abi, token, Some(0))?;
    assert_ne!(pc, token);
    let frame = recover(&f, abi)?;
    assert_eq!(prologue_spills(&f, abi, &frame.slots).local_low, Some(-8));
    assert!(!frame.machine_returns.contains_key(&exit));
    let loans = LinkLoans::default();
    assert_eq!(loans.classify(&f, abi, ContextId(0))?[&exit], Err(ReturnRejection::UnknownBorrower));
    Ok(())
}

#[test]
fn upper_loan_requires_a_non_capturing_leaf_and_disjoint_link() -> Result<(),String> {
    let abi = &arch_common::abi::O32;
    let token = 0xffff_ffff_8123_4000;
    let callee = ir_core::provenance::Address { context:ContextId(0), pc:8 };
    for (offset, access, suffix, accepted) in [
        (24,"write_mem[bv32, be, align=4] %arg, 0:bv32","write_reg[4, bv64] 0:bv64",true),
        (24,"%low: bv64 = and %arg, 1:bv64
            %fault: bv1 = ne %low, 0:bv64
            br_if %fault, bad, read
            bad: trap_exit[4]
            read: %prev: bv16 = read_mem[bv16, be, align=2] %arg
            br_if %fault, bad, write
            write: write_mem[bv16, be, align=2] %arg, %prev","write_reg[4, bv64] 0:bv64",true),
        (24,"%low: bv64 = and %arg, 1:bv64
            %fault: bv1 = ne %low, 0:bv64
            br_if %fault, bad, read
            bad: write_mem[bv8, be, align=1] 8:bv64, 1:bv8
            trap_exit[4]
            read: %prev: bv16 = read_mem[bv16, be, align=2] %arg","write_reg[4, bv64] 0:bv64",false),
        (24,"%low: bv64 = and %arg, 1:bv64
            %fault: bv1 = ne %low, 0:bv64
            br_if %fault, bad, read
            bad: trap_exit[4]
            read: %prev: bv16 = read_mem[bv16, be, align=2] %arg
            br_if %fault, dirty, write
            dirty: write_mem[bv8, be, align=1] 8:bv64, 1:bv8
            trap_exit[4]
            write: write_mem[bv16, be, align=2] %arg, %prev","write_reg[4, bv64] 0:bv64",false),
        (24,"%low: bv64 = and %arg, 1:bv64
            %fault: bv1 = ne %low, 0:bv64
            br_if %fault, bad, read
            bad: trap_exit[4]
            read: %prev: bv16 = read_mem[bv16, be, align=2] %arg
            jump next(%fault)
            next(%leak: bv1): %out: bv8 = zext[bv8] %leak
            write_mem[bv8, be, align=1] 8:bv64, %out","write_reg[4, bv64] 0:bv64",false),
        (24,"write_mem[bv32, be, align=4] %arg, 0:bv32","br_if %bad, observer, kill
            observer: trap[4]
            trap_exit[4]
            kill: write_reg[4, bv64] 0:bv64",true),
        (24,"write_mem[bv32, be, align=4] %arg, 0:bv32","%unknown: bv1 = eq %sp, 0:bv64
            br_if %unknown, observer, kill
            observer: trap[4]
            trap_exit[4]
            kill: write_reg[4, bv64] 0:bv64",false),
        (24,"write_mem[bv32, be, align=4] %arg, 0:bv32","",false),
        (20,"write_mem[bv32, be, align=4] %arg, 0:bv32","write_reg[4, bv64] 0:bv64",false),
        (20,"%byte: bv64 = add %arg, 3:bv64\nwrite_mem[bv8, be, align=1] %byte, 1:bv8","write_reg[4, bv64] 0:bv64",false),
        (24,"%byte: bv64 = sub %arg, 1:bv64\nwrite_mem[bv8, be, align=1] %byte, 1:bv8","write_reg[4, bv64] 0:bv64",false),
        (24,"%byte: bv64 = add %arg, 3:bv64\nwrite_mem[bv8, be, align=1] %byte, 1:bv8","write_reg[4, bv64] 0:bv64",true),
        (25,"%byte: bv64 = add %arg, 0xffffffffffffffff:bv64\nwrite_mem[bv8, be, align=1] %byte, 1:bv8","write_reg[4, bv64] 0:bv64",true),
        (24,"%mid: bv64 = add %arg, 0x7fffffffffffffff:bv64\n%wrapped: bv64 = add %mid, 0x7fffffffffffffff:bv64\nwrite_mem[bv8, be, align=1] %wrapped, 1:bv8","write_reg[4, bv64] 0:bv64",false),
        (24,"%a: bv64 = sub %arg, 4:bv64\nwrite_mem[bv32, be, align=4] %a, 0:bv32","",false),
        (24,"write_mem[bv64, be, align=4] 8:bv64, %arg","",false),
        (24,"write_mem[bv32, be, align=4] %arg, 0:bv32","%a: bv64 = read_reg[4, bv64]
            %alias: bv64 = sub %a, 4:bv64\nwrite_mem[bv32, be, align=4] %alias, 0:bv32",false),
    ] {
        let borrower = parse(&format!("fn @borrow() -> () {{
            entry: %arg: bv64 = read_reg[4, bv64]
            {access}
            ret }}"))?;
        let f = parse(&format!("fn @owner() -> () {{
            entry: %sp: bv64 = read_reg[29, bv64]
            %base: bv64 = sub %sp, 32:bv64
            %slot: bv64 = add %base, 20:bv64
            %low: bv64 = and %slot, 3:bv64
            %bad: bv1 = ne %low, 0:bv64
            br_if %bad, fault, save
          fault: trap_exit[5]
          save: %ra: bv64 = read_reg[31, bv64]
            %word: bv32 = trunc[bv32] %ra
            write_mem[bv32, be, align=4] %slot, %word
            %arg: bv64 = add %base, {offset}:bv64
            write_reg[4, bv64] %arg
            write_reg[29, bv64] %base
            call 0:bv32, 8:bv64, out
          out: {suffix}
            %reload: bv32 = read_mem[bv32, be, align=4] %slot
            %dest: bv64 = sext[bv64] %reload
            write_reg[29, bv64] %sp
            indirect_jump 0:bv32, %dest }}"))?;
        let mut loans = LinkLoans::default();
        loans.record(callee,&borrower,abi);
        let mut ram = Ram { bytes:vec![0;SP+8], ..Default::default() };
        for (reg,value) in [(29,SP as u64),(31,token)] { ram.regs.insert(RegId(reg),Bits::from_u64(Width::B64,value)); }
        let mut machine = Executable::new(&f)?.start(&[])?;
        let mut result = None;
        for _ in 0..40 {
            let at = machine.site();
            match machine.step(&mut ram)? {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Call(target)) => {
                    assert_eq!(target,callee);
                    ram.regs.insert(RegId(31),Bits::from_u64(Width::B64,0));
                    let mut leaf = Executable::new(&borrower)?.start(&[])?;
                    while matches!(leaf.step(&mut ram)?,Step::Advanced(_)) {}
                }
                Step::Exit(Exit::IndirectJump(target)) => {
                    let Some(Site::Term(block)) = at else { unreachable!() };
                    result = Some((block,target.pc));
                    break;
                }
                other => panic!("unexpected exit {other:?}"),
            }
        }
        let (block,pc) = result.expect("concrete return");
        assert!(recover(&f,abi)?.machine_returns.is_empty());
        assert_eq!(loans.returns(&f,abi,ContextId(0))?.contains(&block),accepted);
        if accepted { assert_eq!(pc,token); }
        if suffix.is_empty() && access.starts_with("write_mem[bv32") {
            // The indirect destination can still observe and dereference a0.
            let observer = parse("fn @observer() -> () {
                entry: %a: bv64 = read_reg[4, bv64]
                %link: bv64 = sub %a, 4:bv64
                write_mem[bv32, be, align=4] %link, 0:bv32
                ret }")?;
            assert_eq!(pc,token);
            assert_eq!(&ram.bytes[SP-12..SP-8],&(token as u32).to_be_bytes());
            let mut run = Executable::new(&observer)?.start(&[])?;
            while matches!(run.step(&mut ram)?,Step::Advanced(_)) {}
            assert_eq!(&ram.bytes[SP-12..SP-8],&[0;4]);
            MUTANT.set(Some(Mutant::BorrowExit));
            let bad = loans.returns(&f,abi,ContextId(0));
            MUTANT.set(None);
            assert!(bad?.contains(&block));
        }
        if offset == 20 || access.starts_with("%byte: bv64 = sub") {
            assert_ne!(pc,token);
            MUTANT.set(Some(Mutant::BorrowOverlap));
            let bad = loans.returns(&f,abi,ContextId(0));
            MUTANT.set(None);
            assert!(bad?.contains(&block));
            let absent = LinkLoans::default();
            assert!(!absent.returns(&f,abi,ContextId(0))?.contains(&block));
            MUTANT.set(Some(Mutant::MissingBorrower));
            let bad = absent.returns(&f,abi,ContextId(0));
            MUTANT.set(None);
            assert!(bad?.contains(&block));
        }
        if access.starts_with("%mid:") { assert_ne!(pc,token); }
    }
    Ok(())
}

#[test]
fn forwarded_loans_require_every_body_and_no_capture() -> Result<(),String> {
    use ir_core::provenance::Address;
    let abi = &arch_common::abi::O32;
    let at = |pc| Address { context: ContextId(0), pc };
    let private = "%next: bv64 = sub %sp, 16:bv64";
    let owner = parse("fn @owner() -> () {
      entry: %sp: bv64 = read_reg[29, bv64]
        %base: bv64 = sub %sp, 40:bv64
        %slot: bv64 = add %base, 28:bv64
        %ra: bv64 = read_reg[31, bv64]
        %word: bv32 = trunc[bv32] %ra
        write_mem[bv32, be, align=4] %slot, %word
        %arg: bv64 = add %base, 32:bv64
        write_reg[4, bv64] %arg
        write_reg[29, bv64] %base
        call 0:bv32, 8:bv64, next
      next: write_reg[4, bv64] 0:bv64
        call 0:bv32, 16:bv64, out
      out: %reload: bv32 = read_mem[bv32, be, align=4] %slot
        %dest: bv64 = sext[bv64] %reload
        write_reg[29, bv64] %sp
        indirect_jump 0:bv32, %dest }")?;
    let disjoint = "%p: bv64 = add %arg, 3:bv64\nwrite_mem[bv8, be, align=1] %p, 17:bv8";
    let overlap = "%p: bv64 = sub %arg, 1:bv64\nwrite_mem[bv8, be, align=1] %p, 17:bv8";
    for (setup, effect, indexed, expected) in [
        (private, disjoint, true, None),
        (private, overlap, true, Some("borrower_overlap")),
        (private, overlap, false, Some("unknown_borrower")),
        (private, "write_mem[bv64, le, align=1] 64:bv64, %arg", true, Some("unknown_borrower")),
        // The leaf's private stack write now hits the owner's link at
        // wrapper-entry SP + 28, despite a disjoint argument footprint.
        ("%next: bv64 = add %sp, 64:bv64",
         "%top: bv64 = read_reg[29, bv64]
          %save: bv64 = sub %top, 36:bv64
          write_mem[bv32, be, align=4] %save, 0:bv32
          %value: bv8 = read_mem[bv8, be, align=1] %arg", true, Some("unknown_borrower")),
        ("%next: bv64 = sub %sp, 16:bv64
          %incoming: bv64 = add %sp, 28:bv64
          write_mem[bv32, be, align=4] %incoming, 0:bv32", disjoint, true, Some("unknown_borrower")),
    ] {
        let wrapper = parse(&format!("fn @forward() -> () {{
          entry: %sp: bv64 = read_reg[29, bv64]
            {setup}
            write_reg[29, bv64] %next
            call 0:bv32, 12:bv64, out
          out: write_reg[4, bv64] 0:bv64
            write_reg[29, bv64] %sp
            ret }}"))?;
        let leaf = parse(&format!("fn @leaf() -> () {{ entry: %arg: bv64 = read_reg[4, bv64]\n{effect}\nret }}"))?;
        let mut loans = LinkLoans::default();
        loans.record(at(8), &wrapper, abi);
        if indexed { loans.record(at(12), &leaf, abi); }
        let verdicts = loans.classify(&owner,abi,ContextId(0))?;
        for seed in [0x8001_3420, 0x8077_40c0, 0x8034_23ac] {
            let token = seed | 0xffff_ffff_0000_0000;
            let mut ram = Ram { bytes: vec![0; SP+8], ..Default::default() };
            for (reg,value) in [(29,SP as u64),(31,token)] {
                ram.regs.insert(RegId(reg),Bits::from_u64(Width::B64,value));
            }
            let mut run = Executable::new(&owner)?.start(&[])?;
            let result = loop {
                let site = run.site();
                match run.step(&mut ram)? {
                    Step::Advanced(_) => {}
                    Step::Exit(Exit::Call(target)) if target == at(8) => {
                        let mut forward = Executable::new(&wrapper)?.start(&[])?;
                        loop {
                            if let Step::Exit(exit) = forward.step(&mut ram)? {
                                assert!(matches!(exit, Exit::Call(dest) if dest == at(12)));
                                break;
                            }
                        }
                        let mut callee = Executable::new(&leaf)?.start(&[])?;
                        while let Step::Advanced(_) = callee.step(&mut ram)? {}
                        while let Step::Advanced(_) = forward.step(&mut ram)? {}
                    }
                    Step::Exit(Exit::Call(target)) if target == at(16) => {
                        let address = word(&ram, CELL) as usize;
                        if address != 0 { ram.bytes[address-1] = 17; }
                    }
                    Step::Exit(Exit::IndirectJump(dest)) => {
                        let Some(Site::Term(block)) = site else { unreachable!() };
                        break (block, dest.pc);
                    }
                    other => panic!("unexpected exit {other:?}"),
                }
            };
            assert_eq!(result.1 == token, expected.is_none());
            assert_eq!(verdicts[&result.0].err().map(ReturnRejection::as_str), expected);
            if expected == Some("unknown_borrower") {
                MUTANT.set(Some(Mutant::MissingBorrower));
                let bad = loans.classify(&owner,abi,ContextId(0));
                MUTANT.set(None);
                assert!(bad?[&result.0].is_ok());
            }
        }
    }
    Ok(())
}

#[test]
fn publication_is_ordered_against_the_return_load() -> Result<(), String> {
    for abi in [&arch_common::abi::SYSV, &arch_common::abi::WIN64] {
        for seed in [0x0137, 0x8c21, 0xb917, 0xf321] {
            let local = 8 * (2 + seed % 9);
            let publish = format!("write_mem[bv64, le, align=1] {CELL}:bv64, %local");
            let overwrite = format!("%alias: bv64 = read_mem[bv64, le, align=1] {CELL}:bv64
                %dest: bv64 = add %alias, {local}:bv64
                write_mem[bv8, le, align=1] %dest, 0:bv8");
            let load = "%target: bv64 = read_mem[bv64, le, align=1] %sp";
            for (body, safe) in [
                (format!("{publish}\n{overwrite}\n{load}"), false),
                (format!("{publish}\n{load}\n{overwrite}"), true),
                (format!("{load}\n{publish}\n{overwrite}"), true),
                (format!("{publish}\nwrite_mem[bv8, le, align=1] %local, 0:bv8\n{load}"), true),
            ] {
                let f = parse(&format!("fn @capture() -> () {{
                    entry: %sp: bv64 = read_reg[4, bv64]
                    %local: bv64 = sub %sp, {local}:bv64
                    {body}
                    %pop: bv64 = add %sp, 8:bv64
                    write_reg[4, bv64] %pop
                    indirect_jump 0:bv32, %target }}"))?;
                let path = execute(&Executable::new(&f)?, abi, seed, false)?;
                let frame = recover(&f, abi)?;
                assert_eq!(path.machine_return(), safe);
                assert_eq!(frame.machine_returns.contains_key(&path.exit), safe);
                assert!(!frame.return_slot_intact && frame.scoped.is_empty() && frame.tail_ready.is_empty());
                assert!(frame.slots.values().all(|s| s.lifetime == SlotLifetime::Escaping));
                if !safe {
                    assert_eq!(frame.return_rejections[&path.exit], ReturnRejection::PointerStoreBeforeLoad);
                    assert!(weakened(&f, abi, Mutant::Reachability)?.machine_returns.contains_key(&path.exit));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_checked_cookie_does_not_publish_the_sibling_paths_pointer() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let f = parse("fn @cookie() -> () {
      entry: %sp: bv64 = read_reg[4, bv64]
        %key: bv64 = read_reg[10, bv64]
        %encoded: bv64 = xor %key, %sp
        %guard: bv64 = sub %sp, 16:bv64
        write_mem[bv64, le, align=1] %guard, %encoded
        %floor: bv64 = sub %sp, 128:bv64
        write_reg[4, bv64] %floor
        %take: bv1 = read_reg[19, bv1]
        br_if %take, spill, check
      spill: %local: bv64 = sub %sp, 32:bv64
        %field: bv64 = sub %sp, 64:bv64
        write_mem[bv64, le, align=1] %field, %local
        %alias: bv64 = read_mem[bv64, le, align=1] %field
        write_reg[1, bv64] %alias
        call 0:bv32, 6:bv64, bad
      bad: %damaged: bv64 = read_mem[bv64, le, align=1] %sp
        %wrong: bv64 = add %sp, 8:bv64
        write_reg[4, bv64] %wrong
        indirect_jump 0:bv32, %damaged
      check: %raw: bv64 = read_mem[bv64, le, align=1] %guard
        %decoded: bv64 = xor %raw, %sp
        write_reg[1, bv64] %decoded
        call 0:bv32, 4:bv64, good
      good: %intact: bv64 = read_mem[bv64, le, align=1] %sp
        %pop: bv64 = add %sp, 8:bv64
        write_reg[4, bv64] %pop
        indirect_jump 0:bv32, %intact }")?;
    let code = Executable::new(&f)?;
    let frame = recover(&f, abi)?;
    for seed in [11,23,41] {
        let good = execute(&code,abi,seed,false)?;
        let bad = execute(&code,abi,seed,true)?;
        assert!(good.machine_return() && !bad.machine_return());
        assert!(frame.machine_returns.contains_key(&good.exit));
        assert_eq!(frame.return_rejections[&bad.exit], ReturnRejection::PointerStoreBeforeLoad);
        assert!(frame.scoped.is_empty() && !frame.return_slot_intact);
    }
    Ok(())
}

#[test]
fn publication_on_a_backedge_reaches_the_next_load() -> Result<(), String> {
    let abi = &arch_common::abi::SYSV;
    let f = parse("fn @loop() -> () {
      entry: %sp: bv64 = read_reg[4, bv64]
        jump header(1:bv1)
      header(%first: bv1):
        %loaded: bv64 = read_mem[bv64, le, align=1] %sp
        br_if %first, again, exit
      again:
        write_mem[bv64, le, align=1] 64:bv64, %sp
        %alias: bv64 = read_mem[bv64, le, align=1] 64:bv64
        write_mem[bv8, le, align=1] %alias, 0:bv8
        jump header(0:bv1)
      exit:
        %pop: bv64 = add %sp, 8:bv64
        write_reg[4, bv64] %pop
        indirect_jump 0:bv32, %loaded }")?;
    let path = execute(&Executable::new(&f)?, abi, 0, false)?;
    assert!(!path.machine_return());
    assert_eq!(recover(&f, abi)?.return_rejections[&path.exit], ReturnRejection::PointerStoreBeforeLoad);
    assert!(weakened(&f, abi, Mutant::Reachability)?.machine_returns.contains_key(&path.exit));
    Ok(())
}

#[test]
fn mmio_programming_cannot_be_treated_as_disjoint_after_publication() -> Result<(), String> {
    use ir_eval::{Event, MachineEnv};
    struct Transfer { ram: Ram, destination: usize }
    impl MachineEnv for Transfer {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>,String> {
            if let Event::WriteMem(0x0400_00d8, _, address) = event {
                self.destination = address.low_u64() as usize;
            } else if matches!(event, Event::DeviceWrite(3, _) | Event::WriteMem(0x0400_00dc, ..)) {
                self.ram.bytes[self.destination..self.destination+4].fill(0);
            } else {
                return self.ram.event(event);
            }
            Ok(None)
        }
    }
    let abi = &arch_common::abi::AAPCS;
    for (trigger, reason) in [
        ("device_write[3, bv32] 1:bv32", "opaque_effect"),
        ("write_mem[bv32, le, align=1] 0x040000dc:bv32, 1:bv32", "pointer_store_before_load"),
    ] {
        let f = parse(&format!("fn @transfer() -> () {{
          entry: %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 4:bv32
            %lr: bv32 = read_reg[14, bv32]
            write_mem[bv32, le, align=1] %slot, %lr
            write_mem[bv32, le, align=1] 0x040000d8:bv32, %slot
            {trigger}
            %raw: bv32 = read_mem[bv32, le, align=1] %slot
            %bit: bv1 = extract[0, bv1] %raw
            %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
            %pc: bv32 = and %raw, %mask
            %mode: bv32 = zext[bv32] %bit
            indirect_jump %mode, %pc }}"))?;
        let mut machine = Transfer { ram: Ram { bytes: vec![0; SP], ..Default::default() }, destination: 0 };
        machine.ram.regs.insert(RegId(13), Bits::from_u64(Width::B32, SP as u64));
        machine.ram.regs.insert(RegId(14), Bits::from_u64(Width::B32, 0x1235));
        let mut run = Executable::new(&f)?.start(&[])?;
        loop {
            if let Step::Exit(exit) = run.step(&mut machine)? {
                assert!(matches!(exit, Exit::IndirectJump(target) if target.pc == 0));
                break;
            }
        }
        let frame = recover(&f, abi)?;
        assert_eq!(frame.return_rejections[&BlockId(0)].as_str(), reason);
        if reason == "pointer_store_before_load" {
            assert!(weakened(&f, abi, Mutant::Reachability)?.machine_returns.contains_key(&BlockId(0)));
        }
    }
    Ok(())
}

#[test]
fn bounded_borrows_on_interwork_and_pushed_returns() -> Result<(), String> {
    use ir_core::provenance::Address;
    for abi in [&arch_common::abi::AAPCS, &arch_common::abi::WIN64, &arch_common::abi::SYSV] {
        let stack = has_stack_return(abi);
        let width = abi.pointer_width;
        let reg = abi.args[0];
        let (token, source, finish) = if stack {
            (TOKEN, "%sp: bv64 = read_reg[4, bv64]
                %base: bv64 = sub %sp, 80:bv64
                write_reg[4, bv64] %base
                %arg: bv64 = add %sp, 1:bv64",
                "%raw: bv64 = read_mem[bv64, le, align=1] %sp
                %pop: bv64 = add %sp, 8:bv64
                write_reg[4, bv64] %pop
                indirect_jump 0:bv32, %raw")
        } else {
            (0x1235, "%sp: bv32 = read_reg[13, bv32]
                %slot: bv32 = sub %sp, 8:bv32
                %lr: bv32 = read_reg[14, bv32]
                write_mem[bv32, le, align=1] %slot, %lr
                %base: bv32 = sub %sp, 16:bv32
                write_reg[13, bv32] %base
                %arg: bv32 = sub %sp, 4:bv32",
                "%raw: bv32 = read_mem[bv32, le, align=1] %slot
                %bit: bv1 = extract[0, bv1] %raw
                %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
                %pc: bv32 = and %raw, %mask
                %mode: bv32 = zext[bv32] %bit
                write_reg[13, bv32] %sp
                indirect_jump %mode, %pc")
        };
        let w = width.bits();
        let r = reg.0;
        let owner = parse(&format!("fn @owner() -> () {{ entry: {source}
            write_reg[{r}, bv{w}] %arg
            call 0:bv32, 8:bv{w}, out
          out: write_reg[{r}, bv{w}] 0:bv{w}
            {finish} }}"))?;
        let pop = if stack { "%old: bv64 = read_reg[4, bv64]
            %new: bv64 = add %old, 8:bv64\nwrite_reg[4, bv64] %new" } else { "" };
        for safe in [false, true] {
            let disp = if !safe { "sub %p, 1" } else if stack { "sub %p, 2" } else { "add %p, 3" };
            let leaf = parse(&format!("fn @leaf() -> () {{ entry:
                %p: bv{w} = read_reg[{r}, bv{w}]
                %byte: bv{w} = {disp}:bv{w}
                write_mem[bv8, le, align=1] %byte, 17:bv8
                {pop}
                ret }}"))?;
            let mut loans = LinkLoans::default();
            let at = Address { context: ContextId(0), pc: 8 };
            loans.record(at, &leaf, abi);
            let mut ram = Ram { bytes: vec![0;SP+8], ..Default::default() };
            ram.regs.insert(abi.stack_pointer,Bits::from_u64(width,SP as u64));
            ram.regs.insert(RegId(14),Bits::from_u64(width,token));
            ram.bytes[SP..].copy_from_slice(&token.to_le_bytes());
            let mut run = Executable::new(&owner)?.start(&[])?;
            let target = loop {
                match run.step(&mut ram)? {
                    Step::Advanced(_) => {}
                    Step::Exit(Exit::Call(callee)) => {
                        assert_eq!(callee, at);
                        let mut borrower = Executable::new(&leaf)?.start(&[])?;
                        while let Step::Advanced(_) = borrower.step(&mut ram)? {}
                    }
                    Step::Exit(Exit::IndirectJump(dest)) => break dest.pc,
                    other => panic!("unexpected exit {other:?}"),
                }
            };
            assert_eq!(target == if stack { token } else { token & !1 }, safe);
            let verdicts = loans.classify(&owner,abi,ContextId(0))?;
            assert_eq!(verdicts[&BlockId(1)].is_ok(), safe);
            assert!(recover(&owner,abi)?.machine_returns.is_empty());
        }
    }
    Ok(())
}

#[test]
fn interwork_result_escape_does_not_restore_an_unrelated_pop() -> Result<(), String> {
    let abi = &arch_common::abi::AAPCS;
    for saved in [true, false] {
        let save = if saved { "write_mem[bv32, le, align=1] %slot, %lr" } else { "" };
        let f = parse(&format!("fn @pop() -> () {{
            entry: %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 4:bv32
            %lr: bv32 = read_reg[14, bv32]
            {save}
            %raw: bv32 = read_mem[bv32, le, align=1] %slot
            write_reg[0, bv32] %raw
            write_reg[1, bv32] %slot
            %bit: bv1 = extract[0, bv1] %raw
            %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
            %pc: bv32 = and %raw, %mask
            %mode: bv32 = zext[bv32] %bit
            indirect_jump %mode, %pc }}"))?;
        let frame = recover(&f, abi)?;
        for token in [0x8004, 0x8123, 0xafc1] {
            let (block, pc, mode) = execute_link(&f, abi, token, None)?;
            let target = abi.code_pointer.decode(token).expect("entry");
            assert_eq!((pc, mode) == (target.pc, target.context), saved);
            assert_eq!(frame.machine_returns.contains_key(&block), saved);
            if !saved {
                assert_eq!(frame.return_rejections[&block], ReturnRejection::NoEntryLinkProvenance);
                assert!(weakened(&f, abi, Mutant::MissingLink)?.machine_returns.contains_key(&block));
            }
        }
        assert!(frame.scoped.is_empty() && frame.preserved_registers.is_empty() && frame.tail_ready.is_empty());
        assert_eq!(frame.slots[&(-4, Width::B32)].lifetime, SlotLifetime::Escaping);
        let mut promoted = f.clone();
        promoted = crate::mem2reg::promote(ir_passes::VerifiedBody::canonical(promoted, Default::default())?, abi)?.body.into_parts().0;
        assert!(promoted.blocks[0].insts.iter().any(|i| matches!(i.op, Op::ReadMem(_))));
    }
    Ok(())
}

#[test]
fn frame_record_sp_restore_is_not_a_general_alias() -> Result<(), String> {
    let abi = &arch_common::abi::AAPCS;
    for (damage, valid) in [
        ("", true),
        ("write_mem[bv32, le, align=1] 8:bv32, 0:bv32", true),
        ("%other: bv32 = sub %copy, 4:bv32\nwrite_mem[bv32, le, align=1] %other, 0:bv32", false),
        ("write_mem[bv8, le, align=1] %saved, 0:bv8", false),
    ] {
        let f = parse(&format!("fn @restore() -> () {{
            entry:
                %sp: bv32 = read_reg[13, bv32]
                %lr: bv32 = read_reg[14, bv32]
                %saved: bv32 = sub %sp, 8:bv32
                %link: bv32 = sub %sp, 4:bv32
                write_mem[bv32, le, align=1] %saved, %sp
                write_mem[bv32, le, align=1] %link, %lr
                %copy: bv32 = read_mem[bv32, le, align=1] %saved
                {damage}
                %raw: bv32 = read_mem[bv32, le, align=1] %link
                %bit: bv1 = extract[0, bv1] %raw
                %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
                %pc: bv32 = and %raw, %mask
                %mode: bv32 = zext[bv32] %bit
                write_reg[13, bv32] %copy
                indirect_jump %mode, %pc
        }}"))?;
        for token in [0x1000, 0x1003] {
            let (exit, pc, mode) = execute_link(&f, abi, token, None)?;
            assert_eq!(recover(&f, abi)?.machine_returns.contains_key(&exit), valid);
            assert!(recover_with_contract(&f, abi, FrameContract::StrictFlatMemory)?.machine_returns.is_empty());
            let actual = abi.code_pointer.decode(token).expect("valid link");
            if valid { assert_eq!((pc, mode), (actual.pc, actual.context)); }
            if damage.starts_with('%') {
                assert_ne!(pc, actual.pc);
                assert!(weakened(&f, abi, Mutant::SavedSpUse)?.machine_returns.contains_key(&exit));
            }
        }
    }
    Ok(())
}

#[test]
fn counterexamples_kill_return_proof_mutants() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    for (shape, mutant) in [(IndexedWrite, Mutant::InexactWrite), (WrongPop, Mutant::ExitSp),
        (Partial, Mutant::PartialWrite), (Escaped, Mutant::Publication)] {
        let f = program(shape, abi, 3 << 16)?;
        let observed = execute(&Executable::new(&f)?, abi, 3 << 16, true)?;
        assert!(recover(&f, abi)?.machine_returns.is_empty());
        let frame = weakened(&f, abi, mutant)?;
        assert!(frame.machine_returns.contains_key(&observed.exit), "inactive mutant: {shape:?}");
        assert!(!observed.machine_return(), "surviving mutant: {shape:?} {observed:?}");
        if mutant != Mutant::ExitSp {
            assert!(frame.return_slot_intact);
            assert_ne!(observed.slot, TOKEN);
        }
    }
    Ok(())
}
