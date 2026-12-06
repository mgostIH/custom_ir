use arch_common::{Lifted, Lifter, Window};
use arch_mips::{MIPS, PC, Vr4300};
use ir_core::{
    ast::{Access, Bits, Endian, Function, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_cranelift::{CompileOptions, FastAlignment, FastMemoryEnv, FastRegion, Native};
use ir_eval::{
    Event, Executable, Exit, MachineEnv,
    memory::Ram,
    trace::{Record, Recorder, Request},
};
use std::{cell::Cell, collections::BTreeMap};

const BASE: u64 = 0xffff_ffff_8020_0000;
const ENTRY: Address = Address {
    context: MIPS,
    pc: 0xffff_ffff_8010_0000,
};
const CODE: [u32; 9] = [
    0xdc23_0000, // ld $v1, 0($at)
    0x6463_0001, // daddiu $v1, $v1, 1
    0xa023_0007, // sb $v1, 7($at)
    0xdc24_0000, // ld $a0, 0($at) (observe the byte write before sd)
    0xfc23_0000, // sd $v1, 0($at)
    0x9025_0006, // lbu $a1, 6($at) (observe the full-width write)
    0x6421_0008, // daddiu $at, $at, 8
    0x1440_fff8, // bne $v0, $zero, start
    0x6442_ffff, // daddiu $v0, $v0, -1 (both paths)
];
const POSTLUDE: Address = Address {
    pc: ENTRY.pc + 4 * CODE.len() as u64,
    ..ENTRY
};
const INITIAL: [u8; 26] = [
    0x80, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xfe, 0xff, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0xff,
    0x9a, 0x8b, 0x7c, 0x6d, 0x5e, 0x4f, 0x30, 0x21, 0xab, 0xcd,
];
const BUDGET: u64 = 512;

fn lift() -> Result<Function, String> {
    let code: Vec<_> = CODE.into_iter().flat_map(u32::to_be_bytes).collect();
    let mut units = BTreeMap::new();
    let mut offset = 0;
    while offset < code.len() {
        let address = Address {
            pc: ENTRY.pc + offset as u64,
            ..ENTRY
        };
        let unit = Vr4300.lift(Window {
            address,
            bytes: &code[offset..],
        })?;
        assert_eq!(unit.len, if offset == 28 { 8 } else { 4 });
        offset += unit.len;
        units.insert(address, unit);
    }
    // Observe the same bytes via LE IR after the actual BE guest loop. The load
    // is a hit; its result feeds a store that can be either a hit or a callback.
    let function = parse(&format!(
        "fn @observe() -> bv64 {{
        entry:
            %value: bv64 = read_mem[bv64, le, align=8] {BASE:#x}:bv64
            write_mem[bv64, le, align=8] {:#x}:bv64, %value
            ret %value
        }}",
        BASE + 16
    ))?;
    units.insert(
        POSTLUDE,
        Lifted {
            function,
            provenance: BTreeMap::new(),
            direct_call: None, computed_call: None,
            len: 4,
        },
    );
    ir_passes::cfg::link(ENTRY, &units)
}

fn bits(value: u64) -> Bits {
    Bits::from_u64(Width::B64, value)
}

struct WindowRam<'a> {
    regs: Ram,
    bytes: &'a [Cell<u8>],
    windows: Vec<FastRegion<'a>>,
    trace: Vec<Record>,
}

impl WindowRam<'_> {
    fn access(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let (addr, access, value) = if let Event::ReadMem(addr, access) = event {
            (addr, access, None)
        } else if let Event::WriteMem(addr, access, value) = event {
            (addr, access, Some(value))
        } else {
            return self.regs.event(event);
        };
        assert!(addr.is_multiple_of(u64::from(access.align)));
        let n = usize::from(access.width.bits() / 8);
        let data = addr
            .checked_sub(BASE)
            .and_then(|offset| usize::try_from(offset).ok())
            .and_then(|start| self.bytes.get(start..start.checked_add(n)?))
            .ok_or_else(|| format!("unmapped access at {addr:#x}"))?;
        if let Some(value) = value {
            let le = value.low_u64().to_le_bytes();
            let be = value.low_u64().to_be_bytes();
            let source = match access.endian {
                Endian::Big => &be[8 - n..],
                Endian::Little => &le[..n],
            };
            for (dst, &src) in data.iter().zip(source) {
                dst.set(src);
            }
            Ok(None)
        } else {
            let mut raw = [0; 8];
            for (dst, src) in raw.iter_mut().zip(data) {
                *dst = src.get();
            }
            Ok(Some(match access.endian {
                Endian::Big => Bits::from_be_bytes(access.width, &raw[..n]),
                Endian::Little => Bits::from_le_bytes(access.width, &raw[..n]),
            }))
        }
    }
}

impl MachineEnv for WindowRam<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let reply = self.access(event);
        self.trace.push(Record::capture(event, &reply));
        reply
    }
}

impl<'a> FastMemoryEnv<'a> for WindowRam<'a> {
    fn fast_regions(&self) -> &[FastRegion<'a>] {
        &self.windows
    }
}

fn recorder<'a>(ram: &'a mut Ram, trace: &'a mut Vec<Record>) -> impl MachineEnv + 'a {
    Recorder::new(ram, |request, reply| {
        trace.push(Record::capture(request, reply));
        Ok(())
    })
}

fn memory_request(record: &Record) -> Option<(u64, Access)> {
    if let Request::ReadMem(addr, access) | Request::WriteMem(addr, access, _) = record.request {
        Some((addr, access))
    } else {
        None
    }
}

#[test]
fn mips_delay_loop_shares_dirty_big_endian_ram_with_cold_callbacks() -> Result<(), String> {
    let l0 = lift()?;
    let l1 = ir_passes::canonicalize(&l0)?;
    let initial = Ram {
        base: BASE,
        bytes: INITIAL.to_vec(),
        regs: [
            (PC, bits(ENTRY.pc)),
            (RegId(1), bits(BASE)),
            (RegId(2), bits(1)),
        ]
        .into(),
    };
    let mut expected = INITIAL;
    expected[..8].copy_from_slice(&0x8012_3456_789a_ff00_u64.to_be_bytes());
    expected[8..16].copy_from_slice(&0x1122_3344_5566_7800_u64.to_be_bytes());
    expected.copy_within(..8, 16);
    for (level, function) in [("L0", &l0), ("L1", &l1)] {
        let mut reference = initial.clone();
        let mut trace = Vec::new();
        let exit = Executable::new(function)?
            .start(&[])?
            .run(&mut recorder(&mut reference, &mut trace), BUDGET as usize)?;
        assert_eq!(exit, Exit::Return(vec![bits(0x00ff_9a78_5634_1280)]));
        assert_eq!(reference.bytes, expected);
        assert_eq!(reference.regs[&PC], bits(POSTLUDE.pc));
        assert_eq!(reference.regs[&RegId(1)], bits(BASE + 16));
        assert_eq!(reference.regs[&RegId(2)], bits(u64::MAX));
        assert_eq!(reference.regs[&RegId(4)], bits(0x1122_3344_5566_7700));
        assert_eq!(reference.regs[&RegId(5)], bits(0x78));
        assert_eq!(trace.iter().filter_map(memory_request).count(), 12);

        let mut generic = initial.clone();
        let mut generic_trace = Vec::new();
        assert_eq!(
            Native::compile(function)?
                .start(&[])?
                .run(&mut recorder(&mut generic, &mut generic_trace), BUDGET,)?,
            exit,
            "{level}: zero-window exit"
        );
        assert_eq!(generic_trace, trace, "{level}: zero-window callbacks");
        assert_eq!(generic.regs, reference.regs);
        assert_eq!(generic.bytes, reference.bytes);

        let native = Native::compile_with(function, CompileOptions { fast_regions: 4 })?;
        for le_store_hit in [false, true] {
            let bytes = INITIAL.map(Cell::new);
            let windows = [0..8, 8..14, 14..16, 16..24]
                .into_iter()
                .take(3 + usize::from(le_store_hit))
                .map(|r| {
                    FastRegion::writable(
                        BASE + r.start as u64,
                        &bytes[r],
                        FastAlignment::NaturalOnly,
                    )
                })
                .collect();
            let mut host = WindowRam {
                regs: Ram {
                    regs: initial.regs.clone(),
                    ..Ram::default()
                },
                bytes: &bytes,
                windows,
                trace: Vec::new(),
            };
            assert_eq!(native.start(&[])?.run_fast(&mut host, BUDGET)?, exit);
            assert_eq!(host.regs.regs, reference.regs);
            assert_eq!(bytes.each_ref().map(Cell::get), expected);

            // Only the second iteration's aligned 64-bit accesses straddle a window.
            // Its inline SB must be visible to the cold LD, and its cold SD to the
            // inline LBU. All other BE requests hit, as does the LE postlude load.
            let is_cold = |addr, access: Access| {
                (addr == BASE + 8 && access.width == Width::B64)
                    || (addr == BASE + 16 && !le_store_hit)
            };
            let callbacks: Vec<_> = trace
                .iter()
                .filter(|record| {
                    memory_request(record).is_none_or(|(addr, access)| is_cold(addr, access))
                })
                .collect();
            assert_eq!(
                host.trace.iter().filter_map(memory_request).count(),
                if le_store_hit { 3 } else { 4 }
            );
            assert_eq!(
                host.trace.iter().collect::<Vec<_>>(),
                callbacks,
                "{level}: LE store hit={le_store_hit}"
            );
        }
    }
    Ok(())
}
