#[path = "eval_support/n64.rs"]
mod fixture;

use arch_common::abi::O32;
use arch_common::registers::mips::{MIPS, PC};
use fixture::{CODE, ENTRY, HELPER, RAM, STOP, TABLE, decode, image};
use ir_analysis::discover::{Diagnostic, DiagnosticKind, Limits, discover};
use ir_core::{
    MemoryContract,
    ast::{Access, Bits, Endian, Function, RegId, Width},
    provenance::Address,
};
#[cfg(feature = "cranelift")]
use ir_cranelift::{CompileOptions, FastAlignment, FastMemoryEnv, FastRegion, Native};
use ir_eval::{
    Event, Executable, Exit, MachineEnv,
    memory::Ram,
    trace::{Record, Request},
};
use ir_passes::cfg;
use ir_sat::equiv::{ObservationKind, equivalence_with_contract};
use std::{cell::Cell, collections::BTreeMap};

const RAM_LEN: usize = 0x200;
const SP: u64 = RAM + RAM_LEN as u64;
const S0: u64 = RAM + 0x100;
const RESUME: Address = at(CODE + 0x1c);
const CASES: [Address; 3] = [at(CODE + 0x74), at(CODE + 0x7c), at(CODE + 0x84)];
const BUDGET: usize = 4096;
type Functions = BTreeMap<Address, Function>;
type Registers = BTreeMap<RegId, Bits>;

const fn at(pc: u64) -> Address {
    Address { pc, context: MIPS }
}

fn bits(value: u64) -> Bits {
    Bits::from_u64(Width::B64, value)
}

// Link original machine windows up to genuine architecture exits. The caller's
// JAL exits to a separately linked helper; its JR returns to a separately linked
// continuation (including the full loop). Unresolved switch cases are separate
// entry regions too; L0 does not rely on L1 discovery to locate them.
fn link_raw(image: &[u8], entry: Address) -> Result<Function, String> {
    let mut pending = vec![entry];
    let mut units = BTreeMap::new();
    while let Some(address) = pending.pop() {
        if units.contains_key(&address) || (entry != HELPER && address == HELPER) {
            continue;
        }
        if units.len() == 128 {
            return Err(format!("L0 fixture region {entry:?} exceeds window bound"));
        }
        let unit = decode(image, address, None)?
            .ok_or_else(|| format!("missing L0 window {address:?}"))?;
        pending.extend(
            cfg::window_exits(address, &unit)?
                .1
                .into_iter()
                .map(|(_, dest)| dest),
        );
        units.insert(address, unit);
    }
    cfg::link(entry, &units)
}

// Both the callback and generated code use these same RAM cells; the image is
// deliberately not a fast window so its table reads remain visible callbacks.
struct Host<'a> {
    regs: Ram,
    ram: &'a [Cell<u8>],
    rom: &'a Ram,
    #[cfg(feature = "cranelift")]
    windows: [FastRegion<'a>; 1],
    trace: Vec<Record>,
}

impl<'a> Host<'a> {
    fn new(ram: &'a [Cell<u8>], rom: &'a Ram, selector: i32) -> Self {
        let mut regs: Registers = (1..=31)
            .map(|id| (RegId(id), bits(0xcafe_0000 + u64::from(id))))
            .collect();
        regs.extend([
            (RegId(4), bits(RAM)),
            (RegId(5), bits(i64::from(selector) as u64)),
            (RegId(16), bits(S0)),
            (RegId(29), bits(SP)),
            (RegId(31), bits(STOP)),
            (PC, bits(ENTRY.pc)),
        ]);
        Self {
            regs: Ram {
                regs,
                ..Ram::default()
            },
            ram,
            rom,
            #[cfg(feature = "cranelift")]
            windows: [FastRegion::writable(RAM, ram, FastAlignment::NaturalOnly)],
            trace: Vec::new(),
        }
    }

    fn access(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let (addr, access, value) = match event {
            Event::ReadMem(addr, access) => (addr, access, None),
            Event::WriteMem(addr, access, value) => (addr, access, Some(value)),
            Event::ReadReg(..) | Event::WriteReg(..) => return self.regs.event(event),
            Event::ReadInput(..)
            | Event::Trap(_)
            | Event::Barrier(_)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => {
                return Err(format!("unexpected fixture event {event:?}"));
            }
        };
        let n = usize::from(access.width.bits() / 8);
        if !(1..=8).contains(&n)
            || access != be(access.width)
            || !addr.is_multiple_of(u64::from(access.align))
        {
            return Err(format!("unexpected fixture access {access:?} at {addr:#x}"));
        }
        if let Some(data) = addr
            .checked_sub(RAM)
            .and_then(|offset| usize::try_from(offset).ok())
            .and_then(|start| self.ram.get(start..start.checked_add(n)?))
        {
            let mut raw = [0; 8];
            if let Some(value) = value {
                assert_eq!(access.width, value.width());
                raw = value.low_u64().to_be_bytes();
                for (cell, &byte) in data.iter().zip(&raw[8 - n..]) {
                    cell.set(byte);
                }
                Ok(None)
            } else {
                for (byte, cell) in raw.iter_mut().zip(data) {
                    *byte = cell.get();
                }
                Ok(Some(Bits::from_be_bytes(access.width, &raw[..n])))
            }
        } else if value.is_none() {
            self.rom.load(addr, access).map(Some)
        } else {
            Err(format!("write outside fixture RAM at {addr:#x}"))
        }
    }

    fn reg(&self, id: u16) -> u64 {
        self.regs.regs[&RegId(id)].low_u64()
    }
}

impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let result = self.access(event);
        self.trace.push(Record::capture(event, &result));
        result
    }
}

#[cfg(feature = "cranelift")]
impl<'a> FastMemoryEnv<'a> for Host<'a> {
    fn fast_regions(&self) -> &[FastRegion<'a>] {
        &self.windows
    }
}

fn be(width: Width) -> Access {
    Access {
        width,
        endian: Endian::Big,
        align: width.bits() / 8,
    }
}

fn read(addr: u64, width: Width, value: u64) -> Record {
    Record {
        request: Request::ReadMem(addr, be(width)),
        outcome: Ok(Some(Bits::from_u64(width, value))),
    }
}

fn write_word(addr: u64, value: u32) -> Record {
    Record {
        request: Request::WriteMem(
            addr,
            be(Width::B32),
            Bits::from_u64(Width::B32, value.into()),
        ),
        outcome: Ok(None),
    }
}

fn memory_address(record: &Record) -> Option<u64> {
    match record.request {
        Request::ReadMem(addr, _) | Request::WriteMem(addr, ..) => Some(addr),
        Request::ReadReg(..)
        | Request::WriteReg(..)
        | Request::ReadInput(..)
        | Request::Trap(_)
        | Request::Barrier(_)
        | Request::DeviceRead(..)
        | Request::DeviceWrite(..) => None,
    }
}

fn put_word(ram: &mut [u8], offset: usize, value: u32) {
    ram[offset..offset + 4].copy_from_slice(&value.to_be_bytes());
}

fn initial_ram() -> [u8; RAM_LEN] {
    let mut ram = [0xa5; RAM_LEN];
    for (offset, value) in [(0, 100), (8, 0), (20, 7), (28, -4), (36, 9)] {
        put_word(&mut ram, offset, value as u32);
    }
    ram[4..7].copy_from_slice(&[0xff, 0xfd, 0xfe]);
    ram
}

fn assert_result(host: &Host<'_>, selector: i32, result: i32) {
    let mut expected = initial_ram();
    for (offset, value) in [
        (8, result as u32),
        (RAM_LEN - 16, 95),
        (RAM_LEN - 8, S0 as u32),
        (RAM_LEN - 4, STOP as u32),
    ] {
        put_word(&mut expected, offset, value);
    }
    assert!(
        host.ram.iter().map(Cell::get).eq(expected),
        "final RAM differs for selector {selector}"
    );
    for (id, value) in [
        (2, i64::from(result) as u64), // v0
        (4, RAM + 4),                  // interior argument from the JAL slot
        (5, i64::from(selector) as u64),
        (8, 3),   // loop induction variable
        (11, 9),  // last strided load
        (12, 95), // reload of helper result from reused stack word
        (13, i64::from(selector) as u64),
        (16, S0),
        (29, SP), // restored in the final JR delay slot
        (31, STOP),
        (PC.0, STOP),
    ] {
        assert_eq!(host.reg(id), value, "register {id}, selector {selector}");
    }
}

fn expected_memory(selector: i32, case: Option<Address>, result: i32) -> Vec<Record> {
    let mut ops = vec![
        write_word(SP - 4, STOP as u32),
        write_word(SP - 8, S0 as u32),
        write_word(SP - 16, selector as u32),
        read(RAM, Width::B32, 100),
        read(RAM + 4, Width::B16, 0xfffd),
        read(RAM + 6, Width::B8, 0xfe),
        read(SP - 16, Width::B32, u64::from(selector as u32)),
        write_word(SP - 16, 95),
        read(RAM + 20, Width::B32, 7),
        read(RAM + 28, Width::B32, 0xffff_fffc),
        read(RAM + 36, Width::B32, 9),
        read(SP - 16, Width::B32, 95),
    ];
    if let Some(target) = case {
        ops.push(read(
            TABLE + 4 * selector as u64,
            Width::B32,
            u64::from(target.pc as u32),
        ));
    }
    ops.extend([
        write_word(RAM + 8, result as u32),
        read(SP - 4, Width::B32, u64::from(STOP as u32)),
        read(SP - 8, Width::B32, u64::from(S0 as u32)),
    ]);
    ops
}

#[derive(Clone, Copy)]
enum Linkage {
    Raw,
    Recovered,
}

fn run_guest<M>(
    linkage: Linkage,
    case: Option<Address>,
    host: &mut Host<'_>,
    mut start: impl FnMut(Address) -> Result<M, String>,
    mut run: impl FnMut(&mut M, &mut Host<'_>) -> Result<Exit, String>,
) -> Result<(), String> {
    let mut caller = start(ENTRY)?;
    let call = match linkage {
        Linkage::Raw => Exit::IndirectJump(HELPER),
        Linkage::Recovered => Exit::Call(HELPER),
    };
    assert_eq!(run(&mut caller, host)?, call);
    assert_eq!(host.reg(PC.0), HELPER.pc);
    assert_eq!(host.reg(4), RAM + 4, "JAL delay slot set helper argument");
    assert_eq!(
        host.reg(29),
        SP - 40,
        "caller frame still live during helper"
    );
    assert_eq!(host.reg(31), RESUME.pc, "JAL link contains continuation");
    assert_eq!(run(&mut start(HELPER)?, host)?, Exit::IndirectJump(RESUME));
    assert_eq!(host.reg(PC.0), RESUME.pc);
    assert_eq!(
        host.reg(2),
        95,
        "helper JR delay slot completed signed accumulation"
    );
    let exit = match linkage {
        Linkage::Raw => {
            let exit = run(&mut start(RESUME)?, host)?;
            if let Some(case) = case {
                assert_eq!(exit, Exit::IndirectJump(case));
                run(&mut start(case)?, host)?
            } else {
                exit
            }
        }
        Linkage::Recovered => run(&mut caller, host)?, // Resume the suspended whole-function machine.
    };
    assert_eq!(exit, Exit::IndirectJump(at(STOP)));
    Ok(())
}

fn compare_backends(
    functions: &Functions,
    linkage: Linkage,
    rom: &Ram,
) -> Result<Vec<Registers>, String> {
    let evaluator = functions
        .iter()
        .map(|(&addr, f)| Ok((addr, Executable::new(f)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    #[cfg(feature = "cranelift")]
    let jit = |fast_regions| -> Result<BTreeMap<_, _>, String> {
        functions
            .iter()
            .map(|(&addr, f)| {
                Ok((
                    addr,
                    Native::compile_with(f, CompileOptions { fast_regions })?,
                ))
            })
            .collect()
    };
    #[cfg(feature = "cranelift")]
    let generic = jit(0)?;
    #[cfg(feature = "cranelift")]
    let fast = jit(1)?;
    let mut final_registers = Vec::new();
    for (selector, result) in [(0, 117), (1, 127), (2, -107), (3, 97), (-1, 97)] {
        let case = usize::try_from(selector)
            .ok()
            .and_then(|i| CASES.get(i))
            .copied();
        let initial = initial_ram();
        let cells = initial.map(Cell::new);
        let mut reference = Host::new(&cells, rom, selector);
        run_guest(
            linkage,
            case,
            &mut reference,
            |a| evaluator[&a].start(&[]),
            |m, h| m.run(h, BUDGET),
        )?;
        assert_result(&reference, selector, result);
        assert_eq!(
            reference
                .trace
                .iter()
                .filter(|r| memory_address(r).is_some())
                .collect::<Vec<_>>(),
            expected_memory(selector, case, result)
                .iter()
                .collect::<Vec<_>>(),
            "architectural memory trace, selector {selector}"
        );

        #[cfg(feature = "cranelift")]
        {
            let cells = initial.map(Cell::new);
            let mut callbacks = Host::new(&cells, rom, selector);
            run_guest(
                linkage,
                case,
                &mut callbacks,
                |a| generic[&a].start(&[]),
                |m, h| m.run(h, BUDGET as u64),
            )?;
            assert_eq!(
                callbacks.trace, reference.trace,
                "zero-window callback trace, selector {selector}"
            );
            assert_eq!(callbacks.regs.regs, reference.regs.regs);
            assert_result(&callbacks, selector, result);

            let cells = initial.map(Cell::new);
            let mut inline = Host::new(&cells, rom, selector);
            run_guest(
                linkage,
                case,
                &mut inline,
                |a| fast[&a].start(&[]),
                |m, h| m.run_fast(h, BUDGET as u64),
            )?;
            let cold = reference
                .trace
                .iter()
                .filter(|r| memory_address(r).is_none_or(|a| !(RAM..SP).contains(&a)));
            assert!(
                inline.trace.iter().eq(cold),
                "fast RAM did not bypass exactly the RAM accesses for selector {selector}"
            );
            assert_eq!(inline.regs.regs, reference.regs.regs);
            assert_result(&inline, selector, result);
        }
        final_registers.push(reference.regs.regs);
    }
    Ok(final_registers)
}

#[test]
fn offline_fixture_runs_from_entry_through_real_returns_on_both_backends() -> Result<(), String> {
    let rom = Ram {
        base: CODE,
        bytes: image(),
        ..Ram::default()
    };
    let mut raw = Functions::new();
    for entry in [ENTRY, HELPER, RESUME].into_iter().chain(CASES) {
        raw.insert(entry, link_raw(&rom.bytes, entry)?);
    }
    let expected = compare_backends(&raw, Linkage::Raw, &rom)?;

    let recovered = discover(
        &[ENTRY],
        &O32,
        &[(CODE, &rom.bytes)],
        Limits::default(),
        |addr| decode(&rom.bytes, addr, None),
        None,
    )?;
    assert_eq!(
        recovered.bodies.keys().copied().collect::<Vec<_>>(),
        [ENTRY, HELPER]
    );
    assert_eq!(
        recovered.graph.diagnostics,
        [
            Diagnostic {
                function: ENTRY,
                source: at(CODE + 0x9c),
                target: None,
                kind: DiagnosticKind::MachineReturn
            },
            Diagnostic {
                function: HELPER,
                source: at(CODE + 0x110),
                target: None,
                kind: DiagnosticKind::MachineReturn
            },
        ],
        "only the genuine returns should remain indirect; no region may be truncated"
    );
    let mut saturated: BTreeMap<_, _> = recovered
        .bodies
        .into_iter()
        .map(|(a, b)| (a, ir_analysis::CanonicalBody::unwrap_parts(b).0))
        .collect();
    assert_eq!(
        compare_backends(&saturated, Linkage::Recovered, &rom)?,
        expected,
        "canonical L1 final registers"
    );

    // Saturate entire recovered functions, not just the constituent windows.
    for function in saturated.values_mut() {
        ir_passes::saturate::saturate(function)?;
        ir_passes::simplify::simplify(function)?;
    }
    assert_eq!(
        compare_backends(&saturated, Linkage::Recovered, &rom)?,
        expected,
        "egglog L1 final registers"
    );
    Ok(())
}

#[test]
fn sat_checks_the_real_acyclic_switch_guard_and_finds_an_off_by_one() -> Result<(), String> {
    // These are the adjacent SLTIU and BEQ/delay-slot windows. Their two
    // external successors are intentional observation boundaries, not a proof
    // of the caller's cyclic CFG or recovered switch targets.
    let guard = |bytes: &[u8]| {
        let mut units = BTreeMap::new();
        for addr in [at(CODE + 0x54), at(CODE + 0x58)] {
            units.insert(
                addr,
                decode(bytes, addr, None)?.ok_or("missing fixture switch guard")?,
            );
        }
        cfg::link(at(CODE + 0x54), &units)
    };
    let mut bytes = image();
    let original = guard(&bytes)?;
    let contract = MemoryContract::PreciseFaults;
    for optimized in [
        ir_passes::canonical_body(
            &original,
            &ir_passes::ObservationContract::canonical(contract, ir_passes::HostBus::GenericBus),
        )?,
        ir_passes::optimize_with_contract(&original, contract)?,
    ] {
        assert!(equivalence_with_contract(&original, &optimized, contract)?.is_none());
    }

    // Change the real unsigned upper bound from 3 to 2, removing case 2.
    assert_eq!(bytes[0x54..0x58], [0x2d, 0xa9, 0, 3]);
    bytes[0x57] = 2;
    let wrong = guard(&bytes)?;
    let witness = equivalence_with_contract(&original, &wrong, contract)?
        .ok_or("SAT missed the broken switch guard")?;
    assert_eq!(witness.initial_registers[&RegId(13)], bits(2));
    assert_eq!(witness.ordinal, 0);
    assert_eq!(witness.left.kind, ObservationKind::IndirectJump);
    assert_eq!(witness.right.kind, ObservationKind::IndirectJump);
    for (function, observation, pc) in [
        (&original, witness.left, CODE + 0x60),
        (&wrong, witness.right, CODE + 0x8c),
    ] {
        assert_eq!(observation.args[1], bits(pc));
        let mut ram = Ram {
            regs: witness.initial_registers.clone(),
            ..Ram::default()
        };
        assert_eq!(
            Executable::new(function)?
                .start(&[])?
                .run(&mut ram, BUDGET)?,
            Exit::IndirectJump(at(pc))
        );
    }
    Ok(())
}
