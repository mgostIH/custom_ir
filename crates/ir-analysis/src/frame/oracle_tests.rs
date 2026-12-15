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
        PrivatePointer | PrivateAfterCall if contract == FrameContract::AbiPrivateLocals => (true, false),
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
    for abi in [&arch_x86::SYSV, &arch_x86::WIN64] {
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
    for abi in [&arch_x86::SYSV, &arch_x86::WIN64] {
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
    for abi in [&arch_x86::SYSV, &arch_x86::WIN64] {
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
pub(super) enum Mutant { InexactWrite, ExitSp, PartialWrite, Publication }

thread_local! {
    static MUTANT: std::cell::Cell<Option<Mutant>> = const { std::cell::Cell::new(None) };
}

pub(super) fn ignoring(check: Mutant) -> bool { MUTANT.get() == Some(check) }

#[test]
fn counterexamples_kill_return_proof_mutants() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    for (shape, mutant) in [(IndexedWrite, Mutant::InexactWrite), (WrongPop, Mutant::ExitSp),
        (Partial, Mutant::PartialWrite), (Escaped, Mutant::Publication)] {
        let f = program(shape, abi, 3 << 16)?;
        let observed = execute(&Executable::new(&f)?, abi, 3 << 16, true)?;
        assert!(recover(&f, abi)?.machine_returns.is_empty());
        MUTANT.set(Some(mutant));
        let weakened = recover(&f, abi);
        MUTANT.set(None);
        let frame = weakened?;
        assert!(frame.machine_returns.contains_key(&observed.exit), "inactive mutant: {shape:?}");
        assert!(!observed.machine_return(), "surviving mutant: {shape:?} {observed:?}");
        if mutant != Mutant::ExitSp {
            assert!(frame.return_slot_intact);
            assert_ne!(observed.slot, TOKEN);
        }
    }
    Ok(())
}
