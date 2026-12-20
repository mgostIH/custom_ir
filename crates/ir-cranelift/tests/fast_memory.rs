use arch_common::{Lifter, Window};
use arch_common::registers::gba::ARM;
use arch_gba::{Gba, bus::GbaBus};
use arch_common::registers::x86::LONG;
use arch_x86::X86;
use ir_core::{
    ast::{Access, Bits, Endian, Function, RegId, TrapReason, Width},
    provenance::Address,
    text::parse,
};
use ir_cranelift::{
    CompileOptions, FastAlignment, FastMemoryEnv, FastRegion, MAX_FAST_REGIONS, Native,
};
use ir_eval::{
    Event, Executable, Exit, MachineEnv,
    memory::Ram,
    trace::{Record, Recorder, Request},
};
use std::{cell::Cell, collections::BTreeMap};

const BASE: u64 = 0x0200_0000;
const SAVE: u64 = 0x0e00_0001;
const MMIO: u64 = 0x0400_0000;
const BUDGET: u64 = 512;
const NATURAL: FastAlignment = FastAlignment::NaturalOnly;
const UNALIGNED: FastAlignment = FastAlignment::AccessAlign;

fn bits(width: Width, value: u64) -> Bits {
    Bits::from_u64(width, value)
}

fn access(width: Width, align: u16) -> Access {
    Access {
        width,
        align,
        endian: Endian::Little,
    }
}

#[derive(Clone, Copy)]
struct Slot {
    guest: u64,
    offset: usize,
    len: usize,
    alignment: FastAlignment,
}

impl Slot {
    fn new(guest: u64, offset: usize, len: usize, alignment: FastAlignment) -> Self {
        Self {
            guest,
            offset,
            len,
            alignment,
        }
    }
}

#[derive(Default)]
struct Setup<'a> {
    base: u64,
    bytes: &'a [u8],
    slots: &'a [Slot],
    rom: Option<(u64, &'a [u8])>,
    regs: &'a [(RegId, Width, u64)],
    readonly: bool,
    gba: bool,
    reject_trap: bool,
}

#[derive(Clone, Copy)]
enum Backing<'a> {
    Writable(&'a [Cell<u8>]),
    Readonly(&'a [u8]),
}

impl<'a> Backing<'a> {
    fn len(self) -> usize {
        match self {
            Self::Writable(bytes) => bytes.len(),
            Self::Readonly(bytes) => bytes.len(),
        }
    }

    fn get(self, i: usize) -> u8 {
        match self {
            Self::Writable(bytes) => bytes[i].get(),
            Self::Readonly(bytes) => bytes[i],
        }
    }

    fn region(self, slot: Slot) -> FastRegion<'a> {
        let range = slot.offset..slot.offset + slot.len;
        match self {
            Self::Writable(bytes) => {
                FastRegion::writable(slot.guest, &bytes[range], slot.alignment)
            }
            Self::Readonly(bytes) => {
                FastRegion::readonly(slot.guest, &bytes[range], slot.alignment)
            }
        }
    }
}

struct Host<'a> {
    state: Ram,
    bytes: Backing<'a>,
    slots: Vec<FastRegion<'a>>,
    banks: &'a [Slot],
    rom: Option<(u64, &'a [u8])>,
    callbacks: Vec<Record>,
    save: u8,
    mmio: u32,
    reject_trap: bool,
}

impl Host<'_> {
    fn handle(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let (addr, access, value) = match event {
            Event::ReadMem(addr, access) => (addr, access, None),
            Event::WriteMem(addr, access, value) => (addr, access, Some(value)),
            Event::Trap(_) if self.reject_trap => return Err("rejected trap".into()),
            Event::Trap(_) => return Ok(None),
            other @ (Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadInput(..)
            | Event::Barrier(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..)) => return self.state.event(other),
        };
        if addr == SAVE {
            assert_eq!(access, self::access(Width::B8, 1));
            if let Some(value) = value {
                self.save = value.low_u64() as u8;
                return Ok(None);
            }
            return Ok(Some(bits(Width::B8, u64::from(self.save))));
        }
        if addr == MMIO {
            assert_eq!(access, self::access(Width::B32, 4));
            if let Some(value) = value {
                self.mmio = value.low_u64() as u32;
                return Ok(None);
            }
            return Ok(Some(bits(Width::B32, u64::from(self.mmio))));
        }
        if !addr.is_multiple_of(u64::from(access.align)) {
            return Err(format!("misaligned access at {addr:#x}"));
        }
        let count = usize::from(access.width.bits() / 8);
        if addr.checked_add((count - 1) as u64).is_none() {
            return Err("access crosses address space".into());
        }
        if let Some((base, bytes)) = self.rom
            && let Some(data) =
                bank_offset(addr, count, base, bytes.len()).map(|i| &bytes[i..i + count])
        {
            if value.is_some() {
                return Err("write to read-only region".into());
            }
            return Ok(Some(match access.endian {
                Endian::Big => Bits::from_be_bytes(access.width, data),
                Endian::Little => Bits::from_le_bytes(access.width, data),
            }));
        }
        let start = bank_offset(addr, count, self.state.base, self.bytes.len())
            .or_else(|| {
                self.banks
                    .iter()
                    .find_map(|s| bank_offset(addr, count, s.guest, s.len).map(|i| s.offset + i))
            })
            .ok_or_else(|| format!("unmapped access at {addr:#x}"))?;
        let lane = |i| match access.endian {
            Endian::Little => i,
            Endian::Big => count - 1 - i,
        };
        if let Some(value) = value {
            let Backing::Writable(bytes) = self.bytes else {
                return Err("write to read-only region".into());
            };
            let le = value.low_u64().to_le_bytes();
            for i in 0..count {
                bytes[start + i].set(le[lane(i)]);
            }
            Ok(None)
        } else {
            let mut le = [0; 8];
            for i in 0..count {
                le[lane(i)] = self.bytes.get(start + i);
            }
            Ok(Some(bits(access.width, u64::from_le_bytes(le))))
        }
    }
}

fn bank_offset(address: u64, n: usize, base: u64, len: usize) -> Option<usize> {
    let offset = usize::try_from(address.checked_sub(base)?).ok()?;
    (offset <= len.checked_sub(n)?).then_some(offset)
}

impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let result = self.handle(event);
        self.callbacks.push(Record::capture(event, &result));
        result
    }
}

// The GBA adapter shares its physical RAM with the published windows.
// Only naturally aligned CPU accesses agree with the physical byte mapping.
enum Bus<'a> {
    Plain(Host<'a>),
    Gba(GbaBus<Host<'a>>),
}

impl<'a> Bus<'a> {
    fn new(config: &Setup<'a>, backing: Backing<'a>) -> Self {
        let host = Host {
            state: Ram {
                base: config.base,
                regs: config
                    .regs
                    .iter()
                    .map(|&(r, w, v)| (r, bits(w, v)))
                    .collect(),
                ..Ram::default()
            },
            bytes: backing,
            slots: config
                .slots
                .iter()
                .map(|&slot| backing.region(slot))
                .chain(
                    config
                        .rom
                        .map(|(base, bytes)| FastRegion::readonly(base, bytes, NATURAL)),
                )
                .collect(),
            rom: config.rom,
            banks: config.slots,
            callbacks: Vec::new(),
            save: 0,
            mmio: 0,
            reject_trap: config.reject_trap,
        };
        if config.gba {
            Self::Gba(GbaBus { inner: host })
        } else {
            Self::Plain(host)
        }
    }

    fn host(&self) -> &Host<'a> {
        match self {
            Self::Plain(host) => host,
            Self::Gba(bus) => &bus.inner,
        }
    }
}

impl MachineEnv for Bus<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match self {
            Self::Plain(host) => host.event(event),
            Self::Gba(bus) => bus.event(event),
        }
    }
}

impl<'a> FastMemoryEnv<'a> for Bus<'a> {
    fn fast_regions(&self) -> &[FastRegion<'a>] {
        &self.host().slots
    }
}

#[derive(Debug, Eq, PartialEq)]
struct State {
    exit: Result<Exit, String>,
    bytes: Vec<u8>,
    regs: BTreeMap<RegId, Bits>,
    save: u8,
    mmio: u32,
}

#[derive(Debug)]
struct Run {
    state: State,
    callbacks: Vec<Record>,
}

fn run(config: &Setup<'_>, execute: impl FnOnce(&mut Bus<'_>) -> Result<Exit, String>) -> Run {
    let cells: Vec<_> = config.bytes.iter().copied().map(Cell::new).collect();
    let backing = if config.readonly {
        Backing::Readonly(config.bytes)
    } else {
        Backing::Writable(&cells)
    };
    let mut bus = Bus::new(config, backing);
    let exit = execute(&mut bus);
    let host = match bus {
        Bus::Plain(host) => host,
        Bus::Gba(bus) => bus.inner,
    };
    Run {
        state: State {
            exit,
            bytes: (0..backing.len()).map(|i| backing.get(i)).collect(),
            regs: host.state.regs,
            save: host.save,
            mmio: host.mmio,
        },
        callbacks: host.callbacks,
    }
}

struct Programs<'a> {
    eval: Executable<'a>,
    generic: Native<'a>,
    fast: Native<'a>,
}

impl<'a> Programs<'a> {
    fn new(f: &'a Function) -> Result<Self, String> {
        Ok(Self {
            eval: Executable::new(f)?,
            generic: Native::compile(f)?,
            fast: Native::compile_with(
                f,
                CompileOptions {
                    fast_regions: MAX_FAST_REGIONS,
                },
            )?,
        })
    }

    fn compare(&self, args: &[Bits], config: &Setup<'_>) -> Result<(Run, Run), String> {
        let mut eval = self.eval.start(args)?;
        let mut generic = self.generic.start(args)?;
        let mut fast = self.fast.start(args)?;
        let reference = run(config, |host| eval.run(host, BUDGET as usize));
        let slow = run(config, |host| generic.run(host, BUDGET));
        let windows = run(config, |host| fast.run_fast(host, BUDGET));
        assert_eq!(slow.state, reference.state, "generic, args {args:?}");
        assert_eq!(
            slow.callbacks, reference.callbacks,
            "generic, args {args:?}"
        );
        assert_eq!(windows.state, reference.state, "fast, args {args:?}");
        Ok((reference, windows))
    }
}

#[test]
fn endian_widths_and_window_endpoints() -> Result<(), String> {
    const VALUE: u64 = 0x0123_4567_89ab_cdef;
    let bytes: Vec<_> = (0xa0..0xc0).collect();
    for width in [Width::B8, Width::B16, Width::B32, Width::B64] {
        let n = usize::from(width.bits() / 8);
        let ty = format!("bv{}", width.bits());
        let f = parse(&format!(
            "fn @endian(%p: bv64, %v: {ty}) -> ({ty}, {ty}, {ty}, {ty}) {{
                entry:
                    %le: {ty} = read_mem[{ty}, le, align=1] %p
                    %be: {ty} = read_mem[{ty}, be, align=1] %p
                    write_mem[{ty}, be, align=1] %p, %v
                    %reversed_le: {ty} = read_mem[{ty}, le, align=1] %p
                    write_mem[{ty}, le, align=1] %p, %v
                    %reversed_be: {ty} = read_mem[{ty}, be, align=1] %p
                    ret %le, %be, %reversed_le, %reversed_be
            }}"
        ))?;
        let programs = Programs::new(&f)?;
        for (start, len, address, hit) in [
            (4, 16, 4, true),       // first legal address
            (4, 16, 20 - n, true),  // final legal address
            (4, 16, 3, false),      // one byte before the window
            (4, 16, 21 - n, false), // one byte past the final legal start
            (4, 16, 20, false),     // first byte after the window
            (4, n - 1, 4, false),   // access wider than the entire window
            (4, 0, 4, false),       // explicitly empty window
            (4, n, 4, true),        // access exactly fills the window
        ] {
            let slot = Slot::new(BASE + start as u64, start, len, UNALIGNED);
            let config = Setup {
                base: BASE,
                bytes: &bytes,
                slots: &[slot],
                ..Setup::default()
            };
            let args = [bits(Width::B64, BASE + address as u64), bits(width, VALUE)];
            let (reference, fast) = programs.compare(&args, &config)?;
            assert_eq!(reference.callbacks.len(), 6);
            let expected = if hit {
                &[][..]
            } else {
                &reference.callbacks[..]
            };
            assert_eq!(
                fast.callbacks, expected,
                "{width:?}, offset {address}, len {len}"
            );
            let source = &bytes[address..address + n];
            let stored = VALUE.to_le_bytes();
            let reversed = Bits::from_be_bytes(width, &stored[..n]);
            assert_eq!(
                fast.state.exit,
                Ok(Exit::Return(vec![
                    Bits::from_le_bytes(width, source),
                    Bits::from_be_bytes(width, source),
                    reversed.clone(),
                    reversed,
                ]))
            );
            let mut expected = bytes.clone();
            expected[address..address + n].copy_from_slice(&stored[..n]);
            assert_eq!(fast.state.bytes, expected);
        }
    }
    Ok(())
}

#[test]
fn last_guest_address_and_rejected_wrapping_operations() -> Result<(), String> {
    let f = parse(
        "fn @edge(%p: bv64, %store: bv1) -> bv16 {
            entry:
                br_if %store, write(), read()
            write:
                write_mem[bv16, le, align=1] %p, 4660:bv16
                jump read()
            read:
                %v: bv16 = read_mem[bv16, le, align=1] %p
                write_reg[3, bv16] %v
                ret %v
        }",
    )?;
    let programs = Programs::new(&f)?;
    let base = u64::MAX - 3;
    let bytes = [0x12, 0x34, 0x56, 0x78];
    let config = Setup {
        base,
        bytes: &bytes,
        slots: &[Slot::new(base, 0, 4, UNALIGNED)],
        ..Setup::default()
    };
    let (_, fast) = programs.compare(
        &[bits(Width::B64, u64::MAX - 1), bits(Width::B1, 1)],
        &config,
    )?;
    assert_eq!(
        fast.state.exit,
        Ok(Exit::Return(vec![bits(Width::B16, 0x1234)]))
    );
    assert_eq!(fast.state.bytes, [0x12, 0x34, 0x34, 0x12]);
    assert_eq!(fast.state.regs[&RegId(3)], bits(Width::B16, 0x1234));
    assert_eq!(fast.callbacks.len(), 1); // only write_reg

    for p in [0, base - 1, u64::MAX] {
        for store in [0, 1] {
            let args = [bits(Width::B64, p), bits(Width::B1, store)];
            let (reference, fast) = programs.compare(&args, &config)?;
            let error = if p == u64::MAX {
                "access crosses address space".into()
            } else {
                format!("unmapped access at {p:#x}")
            };
            assert_eq!(fast.state.exit, Err(error));
            assert_eq!(fast.state.bytes, bytes);
            assert!(fast.state.regs.is_empty());
            assert_eq!(fast.callbacks.len(), 1);
            assert_eq!(fast.callbacks, reference.callbacks);
        }
    }
    Ok(())
}

#[test]
fn readonly_reads_accelerate_but_rejected_writes_are_observable() -> Result<(), String> {
    let f = parse(
        "fn @readonly(%p: bv64, %store: bv1) -> bv32 {
            entry:
                %v: bv32 = read_mem[bv32, be, align=1] %p
                write_reg[1, bv32] %v
                br_if %store, write(), done()
            write:
                write_mem[bv32, le, align=1] %p, 0:bv32
                write_reg[2, bv32] 1:bv32
                jump done()
            done:
                ret %v
        }",
    )?;
    let programs = Programs::new(&f)?;
    let bytes = [0xde, 0xad, 0xbe, 0xef];
    let config = Setup {
        base: BASE,
        bytes: &bytes,
        slots: &[Slot::new(BASE, 0, 4, NATURAL)],
        readonly: true,
        ..Setup::default()
    };
    let v = bits(Width::B32, 0xdead_beef);
    for store in [0, 1] {
        let args = [bits(Width::B64, BASE), bits(Width::B1, store)];
        let (reference, fast) = programs.compare(&args, &config)?;
        assert_eq!(fast.callbacks, reference.callbacks[1..]);
        assert_eq!(fast.callbacks.len(), 1 + store as usize);
        assert_eq!(fast.state.bytes, bytes);
        assert_eq!(fast.state.regs, BTreeMap::from([(RegId(1), v.clone())]));
        let expected = if store == 0 {
            Ok(Exit::Return(vec![v.clone()]))
        } else {
            Err("write to read-only region".into())
        };
        assert_eq!(fast.state.exit, expected);
    }
    Ok(())
}

#[test]
fn declared_alignment_can_exceed_the_transfer_width() -> Result<(), String> {
    let f = parse(
        "fn @alignment(%p: bv64, %read: bv1) -> bv32 {
            entry:
                br_if %read, read(), write()
            write:
                write_mem[bv32, le, align=8] %p, 42:bv32
                jump read()
            read:
                %v: bv32 = read_mem[bv32, le, align=8] %p
                ret %v
        }",
    )?;
    let programs = Programs::new(&f)?;
    for mode in [NATURAL, UNALIGNED] {
        let bytes = [0; 16];
        let config = Setup {
            base: BASE,
            bytes: &bytes,
            // Guest alignment applies to %p, not the offset within this window.
            slots: &[Slot::new(BASE + 1, 1, 15, mode)],
            ..Setup::default()
        };
        let args = [bits(Width::B64, BASE + 8), bits(Width::B1, 0)];
        let (_, fast) = programs.compare(&args, &config)?;
        assert!(fast.callbacks.is_empty());
        assert_eq!(
            fast.state.exit,
            Ok(Exit::Return(vec![bits(Width::B32, 42)]))
        );
        for p in [BASE + 1, BASE + 4, BASE + 9] {
            for read in [0, 1] {
                let args = [bits(Width::B64, p), bits(Width::B1, read)];
                let (reference, fast) = programs.compare(&args, &config)?;
                assert_eq!(fast.callbacks, reference.callbacks);
                assert_eq!(fast.callbacks.len(), 1);
                assert_eq!(fast.state.exit, Err(format!("misaligned access at {p:#x}")));
                assert_eq!(fast.state.bytes, bytes);
            }
        }
    }
    Ok(())
}

#[test]
fn gba_lifted_unaligned_transfers_use_physical_alignment_and_cpu_rotation() -> Result<(), String> {
    const PC: u64 = 0x0800_0100;
    const VALUE: u64 = 0x7362_5140;
    let data = [0x11, 0x22, 0x33, 0x44, 0xaa, 0xbb, 0xcc, 0xdd];
    for (opcode, width, rotations) in [
        (
            0xe591_0000u32,
            Width::B32,
            &[0x4433_2211, 0x1144_3322, 0x2211_4433, 0x3322_1144][..],
        ), // LDR r0, [r1]
        (0xe581_0000, Width::B32, &[][..]), // STR r0, [r1]
        (0xe1d1_00b0, Width::B16, &[0x2211, 0x1100_0022][..]), // LDRH r0, [r1]
    ] {
        let lifted = Gba.lift(Window {
            address: Address {
                context: ARM,
                pc: PC,
            },
            bytes: &opcode.to_le_bytes(),
        })?;
        let programs = Programs::new(&lifted.function)?;
        let n = width.bits() / 8;
        for offset in 0..n {
            let address = BASE + u64::from(offset);
            let config = Setup {
                base: BASE,
                bytes: &data,
                slots: &[Slot::new(BASE, 0, data.len(), NATURAL)],
                gba: true,
                regs: &[
                    (RegId(0), Width::B32, VALUE),
                    (RegId(1), Width::B32, address),
                ],
                ..Setup::default()
            };
            let (reference, fast) = programs.compare(&[], &config)?;
            let physical = if rotations.is_empty() {
                Request::WriteMem(BASE, access(width, n), bits(width, VALUE))
            } else {
                Request::ReadMem(BASE, access(width, n))
            };
            assert_eq!(
                reference
                    .callbacks
                    .iter()
                    .filter(|r| r.request == physical)
                    .count(),
                1
            );
            let expected: Vec<_> = reference
                .callbacks
                .iter()
                .filter(|r| offset != 0 || r.request != physical)
                .cloned()
                .collect();
            assert_eq!(fast.callbacks, expected);
            assert_eq!(
                fast.state.exit,
                Ok(Exit::IndirectJump(Address {
                    context: ARM,
                    pc: PC + 4
                }))
            );
            assert_eq!(fast.state.regs[&RegId(1)], bits(Width::B32, address));
            if let Some(&rotated) = rotations.get(usize::from(offset)) {
                assert_eq!(fast.state.regs[&RegId(0)], bits(Width::B32, rotated));
                assert_eq!(fast.state.bytes, data);
            } else {
                assert_eq!(
                    fast.state.bytes,
                    [0x40, 0x51, 0x62, 0x73, 0xaa, 0xbb, 0xcc, 0xdd]
                );
            }
        }
    }
    Ok(())
}

#[test]
fn x86_lifted_unaligned_and_straddling_transfers() -> Result<(), String> {
    const PC: u64 = 0x1000;
    const VALUE: u64 = 0xfedc_ba98_7654_3210;
    let data: Vec<u8> = (0..24).collect();
    for (code, is_load) in [([0x48, 0x8b, 0x08], true), ([0x48, 0x89, 0x08], false)] {
        // MOV RCX,[RAX] / MOV [RAX],RCX
        let lifted = X86.lift(Window {
            address: Address {
                context: LONG,
                pc: PC,
            },
            bytes: &code,
        })?;
        let programs = Programs::new(&lifted.function)?;
        for (offset, len, mode, hit) in [
            (1, 24, UNALIGNED, true),
            (1, 24, NATURAL, false),
            (5, 8, UNALIGNED, false), // straddles two adjacent windows; must not split
            (20, 24, UNALIGNED, false), // straddles physical RAM and is rejected
        ] {
            let slots = [
                Slot::new(BASE, 0, len, mode),
                Slot::new(BASE + len as u64, len, data.len() - len, mode),
            ];
            let config = Setup {
                base: BASE,
                bytes: &data,
                slots: &slots,
                regs: &[
                    (RegId(0), Width::B64, BASE + offset as u64),
                    (RegId(1), Width::B64, VALUE),
                ],
                ..Setup::default()
            };
            let (reference, fast) = programs.compare(&[], &config)?;
            let is_memory =
                |r: &Record| matches!(r.request, Request::ReadMem(..) | Request::WriteMem(..));
            assert_eq!(
                reference.callbacks.iter().filter(|r| is_memory(r)).count(),
                1
            );
            let expected: Vec<_> = reference
                .callbacks
                .iter()
                .filter(|r| !hit || !is_memory(r))
                .cloned()
                .collect();
            assert_eq!(fast.callbacks, expected);
            if offset + 8 > data.len() {
                assert_eq!(
                    fast.state.exit,
                    Err(format!("unmapped access at {:#x}", BASE + offset as u64))
                );
                assert_eq!(fast.state.bytes, data);
                assert_eq!(fast.state.regs[&RegId(1)], bits(Width::B64, VALUE));
            } else {
                assert_eq!(
                    fast.state.exit,
                    Ok(Exit::IndirectJump(Address {
                        context: LONG,
                        pc: PC + 3
                    }))
                );
                if is_load {
                    assert_eq!(
                        fast.state.regs[&RegId(1)],
                        Bits::from_le_bytes(Width::B64, &data[offset..offset + 8])
                    );
                    assert_eq!(fast.state.bytes, data);
                } else {
                    let mut expected = data.clone();
                    expected[offset..offset + 8].copy_from_slice(&VALUE.to_le_bytes());
                    assert_eq!(fast.state.bytes, expected);
                }
            }
        }
    }
    Ok(())
}

#[test]
fn gba_hot_loop_preserves_save_bus_mmio_and_trap_order() -> Result<(), String> {
    let f = parse(
        "fn @bus() -> () {
            entry:
                jump loop(3:bv32)
            loop(%left: bv32):
                %old: bv32 = read_mem[bv32, le, align=1] 0x02000000:bv64
                %new: bv32 = add %old, 0x100:bv32
                write_mem[bv32, le, align=1] 0x02000000:bv64, %new
                write_mem[bv32, le, align=1] 0x0e000001:bv64, %new
                %save: bv32 = read_mem[bv32, le, align=1] 0x0e000001:bv64
                write_mem[bv32, le, align=1] 0x04000000:bv64, %save
                %io: bv32 = read_mem[bv32, le, align=1] 0x04000000:bv64
                write_reg[7, bv32] %io
                %next: bv32 = sub %left, 1:bv32
                %done: bv1 = eq %next, 0:bv32
                br_if %done, done(), loop(%next)
            done:
                trap[73]
                trap_exit[73]
        }",
    )?;
    let programs = Programs::new(&f)?;
    for reject_trap in [false, true] {
        let config = Setup {
            base: BASE,
            bytes: &[0x78, 0x56, 0x34, 0x12],
            slots: &[Slot::new(BASE, 0, 4, NATURAL)],
            gba: true,
            reject_trap,
            ..Setup::default()
        };
        let (reference, fast) = programs.compare(&[], &config)?;
        assert_eq!(reference.callbacks.len(), 22);
        let mut expected = Vec::new();
        for byte in 0x57..=0x59 {
            let repeated = bits(Width::B32, byte * 0x0101_0101);
            expected.extend([
                Request::WriteMem(SAVE, access(Width::B8, 1), bits(Width::B8, byte)),
                Request::ReadMem(SAVE, access(Width::B8, 1)),
                Request::WriteMem(MMIO, access(Width::B32, 4), repeated.clone()),
                Request::ReadMem(MMIO, access(Width::B32, 4)),
                Request::WriteReg(RegId(7), repeated),
            ]);
        }
        expected.push(Request::Trap(TrapReason::Arch(73)));
        assert!(
            fast.callbacks.iter().map(|r| &r.request).eq(&expected),
            "unexpected cold callbacks: {:?}",
            fast.callbacks
        );
        assert_eq!(fast.state.bytes, [0x78, 0x59, 0x34, 0x12]);
        assert_eq!(fast.state.save, 0x59);
        assert_eq!(fast.state.mmio, 0x5959_5959);
        assert_eq!(fast.state.regs[&RegId(7)], bits(Width::B32, 0x5959_5959));
        let expected_exit = if reject_trap {
            Err("rejected trap".into())
        } else {
            Ok(Exit::Trap(TrapReason::Arch(73)))
        };
        assert_eq!(fast.state.exit, expected_exit);
    }
    Ok(())
}

#[test]
fn interleaved_windows_share_bytes_with_callbacks_in_both_directions() -> Result<(), String> {
    let f = parse(
        "fn @coherence() -> (bv16, bv8, bv8, bv32, bv24) {
            entry:
                %rom: bv32 = read_mem[bv32, be, align=1] 0x08000000:bv64
                write_mem[bv8, le, align=1] 0x02000001:bv64, 0x12:bv8
                write_mem[bv16, be, align=1] 0x02000009:bv64, 0xabcd:bv16
                write_mem[bv32, be, align=1] 0x03000000:bv64, %rom
                write_mem[bv8, le, align=1] 0x02000002:bv64, 0x34:bv8
                %a: bv16 = read_mem[bv16, be, align=1] 0x02000001:bv64
                %high: bv8 = read_mem[bv8, le, align=1] 0x02000009:bv64
                %c: bv32 = read_mem[bv32, be, align=1] 0x03000000:bv64
                %low: bv8 = read_mem[bv8, le, align=1] 0x0200000a:bv64
                write_mem[bv32, le, align=1] 0x03000004:bv64, %c
                %d: bv32 = read_mem[bv32, le, align=1] 0x03000004:bv64
                %odd: bv24 = read_mem[bv24, le, align=1] 0x03000000:bv64
                ret %a, %high, %low, %d, %odd
        }",
    )?;
    let programs = Programs::new(&f)?;
    let slots = [
        Slot::new(BASE, 0, 12, NATURAL),
        Slot::new(0x0300_0000, 16, 8, NATURAL),
    ];
    let config = Setup {
        base: BASE,
        bytes: &[0xff; 24],
        rom: Some((0x0800_0000, &[0x12, 0x34, 0x56, 0x78])),
        slots: &slots,
        ..Setup::default()
    };
    let (reference, fast) = programs.compare(&[], &config)?;
    assert_eq!(reference.callbacks.len(), 12);
    assert_eq!(
        fast.callbacks,
        [
            reference.callbacks[2].clone(),
            reference.callbacks[5].clone(),
            reference.callbacks[11].clone()
        ]
    );
    assert_eq!(
        fast.state.exit,
        Ok(Exit::Return(vec![
            bits(Width::B16, 0x1234),
            bits(Width::B8, 0xab),
            bits(Width::B8, 0xcd),
            bits(Width::B32, 0x1234_5678),
            bits(Width::new(24).expect("positive width"), 0x56_3412),
        ]))
    );
    let mut expected = [0xff; 24];
    expected[1..3].copy_from_slice(&[0x12, 0x34]);
    expected[9..11].copy_from_slice(&[0xab, 0xcd]);
    expected[16..20].copy_from_slice(&[0x12, 0x34, 0x56, 0x78]);
    expected[20..24].copy_from_slice(&[0x78, 0x56, 0x34, 0x12]);
    assert_eq!(fast.state.bytes, expected);
    Ok(())
}

#[test]
fn ordinary_run_of_fast_code_preserves_full_recorder_trace() -> Result<(), String> {
    let f = parse(
        "fn @recorded() -> bv32 {
            entry:
                write_mem[bv32, le, align=4] 0x02000000:bv64, 0x01020304:bv32
                %v: bv32 = read_mem[bv32, be, align=4] 0x02000000:bv64
                write_reg[11, bv32] %v
                ret %v
        }",
    )?;
    let programs = Programs::new(&f)?;
    let config = Setup {
        base: BASE,
        bytes: &[0; 4],
        slots: &[Slot::new(BASE, 0, 4, NATURAL)],
        ..Setup::default()
    };
    let (reference, fast) = programs.compare(&[], &config)?;
    assert_eq!(fast.callbacks.len(), 1);
    let (_, no_windows) = programs.compare(
        &[],
        &Setup {
            slots: &[],
            ..config
        },
    )?;
    assert_eq!(no_windows.callbacks, reference.callbacks);
    let mut machine = programs.fast.start(&[])?;
    let mut trace = Vec::new();
    let ordinary = run(&config, |host| {
        let mut recorder = Recorder::new(host, |event, reply| {
            trace.push(Record::capture(event, reply));
            Ok(())
        });
        machine.run(&mut recorder, BUDGET)
    });
    assert_eq!(trace.len(), 3);
    assert_eq!(trace, reference.callbacks);
    assert_eq!(ordinary.callbacks, trace);
    assert_eq!(ordinary.state, reference.state);
    Ok(())
}

#[test]
fn invalid_descriptor_counts_and_ranges_are_rejected_before_callbacks() -> Result<(), String> {
    let f = parse(
        "fn @preflight() -> () {
            entry:
                write_reg[3, bv8] 1:bv8
                write_mem[bv8, le, align=1] 0x02000000:bv64, 1:bv8
                ret
        }",
    )?;
    let excess = CompileOptions {
        fast_regions: MAX_FAST_REGIONS + 1,
    };
    assert!(Native::compile_with(&f, excess).is_err());
    let native = Native::compile_with(&f, CompileOptions { fast_regions: 2 })?;
    let empty = Slot::new(BASE, 0, 0, NATURAL);
    let too_many = [empty; MAX_FAST_REGIONS + 1];
    let adjacent = [
        Slot::new(BASE, 0, 4, NATURAL),
        Slot::new(BASE + 4, 4, 4, NATURAL),
    ];
    let overlap = [adjacent[0], Slot::new(BASE + 3, 4, 4, NATURAL)];
    let wrapping = [adjacent[0], Slot::new(u64::MAX - 1, 4, 3, NATURAL)];
    for (test, slots) in [
        ("too many for compilation", &too_many[..3]),
        ("too many for ABI", &too_many[..]),
        ("overlap", &overlap),
        ("wrap", &wrapping),
    ] {
        let config = Setup {
            base: BASE,
            bytes: &[0; 8],
            slots,
            ..Setup::default()
        };
        let mut machine = native.start(&[])?;
        let rejected = run(&config, |host| machine.run_fast(host, BUDGET));
        assert!(rejected.state.exit.is_err(), "accepted {test}");
        assert!(
            rejected.callbacks.is_empty(),
            "called host before rejecting {test}"
        );
        assert_eq!(rejected.state.bytes, [0; 8]);
        assert!(rejected.state.regs.is_empty());
    }
    let empty_then_valid = [empty, adjacent[0]];
    for slots in [&adjacent[..], &empty_then_valid] {
        let config = Setup {
            base: BASE,
            bytes: &[0; 8],
            slots,
            ..Setup::default()
        };
        let mut machine = native.start(&[])?;
        let accepted = run(&config, |host| machine.run_fast(host, BUDGET));
        assert_eq!(accepted.state.exit, Ok(Exit::Return(vec![])));
        assert_eq!(accepted.callbacks.len(), 1);
        assert_eq!(accepted.state.bytes, [1, 0, 0, 0, 0, 0, 0, 0]);
    }
    Ok(())
}
