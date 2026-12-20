mod common;

use std::collections::BTreeMap;

use arch_common::{Lifter, Window};
use arch_common::registers::gba::{ARM, C, N, T, THUMB, V, Z};
use arch_gba::{Gba, assume_aligned_loads, bus::GbaBus, checked_assume_aligned_loads};
use common::{run, state};
use ir_core::{
    ast::{Access, Binary, Bits, ContextId, Endian, Function, Op, RegId, TrapReason, Width},
    provenance::Address,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use ir_passes::{MemoryContract, canonical_body, cfg::link};

const BASE: u32 = 0x0200_0000;
const PC: u32 = 0x0800_0100;

fn put(ram: &mut Ram, reg: u16, value: u32) {
    ram.regs
        .insert(RegId(reg), Bits::from_u64(Width::B32, value.into()));
}

fn get(ram: &Ram, reg: u16) -> u32 {
    ram.regs[&RegId(reg)].low_u64() as u32
}

fn jump(context: ContextId, pc: u32) -> Exit {
    Exit::IndirectJump(Address {
        context,
        pc: pc.into(),
    })
}

fn arm(opcode: u32, ram: &mut Ram) -> Exit {
    run(&opcode.to_le_bytes(), ARM, PC, ram).expect("ARM transfer replays")
}

fn thumb(opcode: u16, ram: &mut Ram) -> Exit {
    run(&opcode.to_le_bytes(), THUMB, PC, ram).expect("Thumb transfer replays")
}

fn put_word(ram: &mut Ram, off: usize, value: u32) {
    ram.bytes[off..off + 4].copy_from_slice(&value.to_le_bytes());
}

fn get_word(ram: &Ram, off: usize) -> u32 {
    u32::from_le_bytes(
        ram.bytes[off..off + 4]
            .try_into()
            .expect("word-sized slice"),
    )
}

#[test]
fn arm_unaligned_word_load_rotation_and_postindex_store_alignment() {
    let mut ram = state();
    put_word(&mut ram, 0, 0x4433_2211);
    put_word(&mut ram, 4, 0xddcc_bbaa);
    for (low, expected) in [
        (0, 0x4433_2211),
        (1, 0x1144_3322),
        (2, 0x2211_4433),
        (3, 0x3322_1144),
    ] {
        put(&mut ram, 1, BASE + low);
        assert_eq!(arm(0xe591_0000, &mut ram), jump(ARM, PC + 4)); // LDR r0,[r1]
        assert_eq!(get(&ram, 0), expected);
        assert_eq!(get(&ram, 1), BASE + low);
    }
    put(&mut ram, 0, 0x7362_5140);
    put(&mut ram, 1, BASE + 9);
    arm(0xe401_0003, &mut ram); // STR r0,[r1],#-3
    assert_eq!(get(&ram, 1), BASE + 6);
    assert_eq!(get_word(&ram, 8), 0x7362_5140);
    assert_eq!(get_word(&ram, 4), 0xddcc_bbaa);

    put(&mut ram, 1, BASE);
    arm(0xe5b1_0003, &mut ram); // LDR r0,[r1,#3]!
    assert_eq!(get(&ram, 1), BASE + 3);
    assert_eq!(get(&ram, 0), 0x3322_1144);
}

#[test]
fn arm_shifted_address_uses_barrel_shifter_without_writing_flags() {
    let mut ram = state();
    put_word(&mut ram, 16, 0x7654_3210);
    let flags = [N, Z, C, V];
    for flag in flags {
        ram.regs.insert(flag, Bits::from_u64(Width::B1, 1));
    }
    for (opcode, base, index) in [
        (0xe791_0102, BASE, 4),             // LDR r0,[r1,r2,LSL #2]
        (0xe791_0022, BASE + 16, u32::MAX), // LDR r0,[r1,r2,LSR #32]
        (0xe791_0042, BASE + 17, u32::MAX), // LDR r0,[r1,r2,ASR #32]
        (0xe791_0162, BASE + 12, 16),       // LDR r0,[r1,r2,ROR #2]
        (0xe711_0062, 0x8200_0014, 8),      // LDR r0,[r1,-r2,RRX]
    ] {
        put(&mut ram, 1, base);
        put(&mut ram, 2, index);
        arm(opcode, &mut ram);
        assert_eq!((get(&ram, 0), get(&ram, 1)), (0x7654_3210, base));
        for flag in flags {
            assert_eq!(ram.regs[&flag].low_u64(), 1);
        }
    }
}

#[test]
fn arm_narrow_loads_stores_and_signed_extension() {
    let mut ram = state();
    put_word(&mut ram, 0, 0x7f85_81a5);
    put(&mut ram, 1, BASE + 1);
    for (opcode, expected) in [
        (0xe5d1_0000, 0x81),        // LDRB r0,[r1]
        (0xe1d1_00d0, 0xffff_ff81), // LDRSB r0,[r1]
        (0xe1d1_00b0, 0xa500_0081), // LDRH r0,[r1]
        (0xe1d1_00f0, 0xffff_ff81), // LDRSH r0,[r1]
    ] {
        arm(opcode, &mut ram);
        assert_eq!(get(&ram, 0), expected);
    }
    put(&mut ram, 2, 1);
    arm(0xe011_00f2, &mut ram); // LDRSH r0,[r1],-r2: access old odd address
    assert_eq!((get(&ram, 0), get(&ram, 1)), (0xffff_ff81, BASE));
    arm(0xe1d1_00f0, &mut ram); // LDRSH r0,[r1]: aligned halfword
    assert_eq!(get(&ram, 0), 0xffff_81a5);

    put(&mut ram, 0, 0x1234_5678);
    arm(0xe1e1_00b1, &mut ram); // STRH r0,[r1,#1]! aligns to BASE
    assert_eq!(get(&ram, 1), BASE + 1);
    assert_eq!(get_word(&ram, 0), 0x7f85_5678);
    arm(0xe5c1_0002, &mut ram); // STRB r0,[r1,#2]
    assert_eq!(get_word(&ram, 0), 0x7885_5678);
}

#[test]
fn arm_literal_load_and_pc_writes() {
    let mut ram = state();
    put_word(&mut ram, 0, 0xe12f_fe13);
    assert_eq!(
        run(&0xe51f_000cu32.to_le_bytes(), ARM, BASE + 4, &mut ram).expect("ARM literal"),
        jump(ARM, BASE + 8)
    ); // LDR r0,[pc,#-12]
    assert_eq!(get(&ram, 0), 0xe12f_fe13);

    put(&mut ram, 1, BASE);
    arm(0xe581_f000, &mut ram); // STR pc,[r1]
    assert_eq!(get_word(&ram, 0), PC + 12);
    arm(0xe1c1_f0b4, &mut ram); // STRH pc,[r1,#4]
    arm(0xe5c1_f006, &mut ram); // STRB pc,[r1,#6]
    assert_eq!(&ram.bytes[4..8], &[0x0c, 0x01, 0x0c, 0]);
    put_word(&mut ram, 0, BASE + 0x33);
    assert_eq!(arm(0xe591_f000, &mut ram), jump(ARM, BASE + 0x30)); // LDR pc,[r1]
    assert_eq!(get(&ram, 15), BASE + 0x30);
    assert_eq!(ram.regs[&T].low_u64(), 0);
}

#[test]
fn readonly_view_does_not_replace_an_unaligned_rotating_rom_read() -> Result<(), String> {
    let l0 = Gba
        .lift(Window {
            address: Address {
                context: ARM,
                pc: PC.into(),
            },
            bytes: &0xe59f_0001u32.to_le_bytes(), // LDR r0,[pc,#1]
        })?
        .function;
    let mut ram = state();
    ram.base = u64::from(PC + 8);
    put_word(&mut ram, 0, 0x4433_2211);
    put_word(&mut ram, 4, 0xddcc_bbaa);
    let view = ir_passes::fold_readonly_memory(&canonical_body(&l0, &ir_passes::CANONICAL)?, &[(ram.base, &ram.bytes)])?;
    let mut bus = GbaBus { inner: ram };
    Executable::new(&view)?.start(&[])?.run(&mut bus, 64)?;
    assert_eq!(get(&bus.inner, 0), 0x1144_3322);
    Ok(())
}

#[test]
fn byte_literal_fold_reports_the_executed_site_before_zero_extension() -> Result<(), String> {
    let l0 = Gba
        .lift(Window {
            address: Address {
                context: ARM,
                pc: PC.into(),
            },
            bytes: &0xe5df_0000u32.to_le_bytes(), // LDRB r0,[pc,#0]
        })?
        .function;
    let mut ram = state();
    ram.base = u64::from(PC + 8);
    ram.bytes[0] = 0xfe;
    let (view, sites) =
        ir_passes::fold_readonly_memory_with_sites(&canonical_body(&l0, &ir_passes::CANONICAL)?, &[(ram.base, &ram.bytes)])?;
    let mut bus = GbaBus { inner: ram };
    let mut machine = Executable::new(&view)?.start(&[])?;
    let mut executed = 0;
    while let ir_eval::Step::Advanced(site) = machine.step(&mut bus)? {
        executed += usize::from(sites.contains(&site));
    }
    assert_eq!(executed, 1);
    assert_eq!(get(&bus.inner, 0), 0xfe);
    Ok(())
}

#[test]
fn thumb_literal_aligns_pipeline_pc_and_never_uses_ldr_rotation() {
    let aligned = assume_aligned_loads();
    let bytes = 0x4b01u16.to_le_bytes(); // LDR r3,[pc,#4]
    let mut ram = state();
    put_word(&mut ram, 8, 0x1122_3344);
    put_word(&mut ram, 12, 0x8877_6655);
    for pc in [BASE, BASE + 2] {
        let window = Window {
            address: Address {
                context: THUMB,
                pc: pc.into(),
            },
            bytes: &bytes,
        };
        assert_eq!(
            Gba.lift(window).expect("Thumb literal").function,
            aligned.lift(window).expect("aligned Thumb literal").function,
        );
        let exit = run(&bytes, THUMB, pc, &mut ram).expect("Thumb literal");
        assert_eq!(exit, jump(THUMB, pc + 2));
        assert_eq!(get(&ram, 3), 0x1122_3344);
    }
}

#[test]
fn thumb_immediate_register_and_sp_relative_transfers() {
    let mut ram = state();
    put_word(&mut ram, 0, 0x7f85_81a5);
    put_word(&mut ram, 4, 0x4433_2211);
    put(&mut ram, 1, BASE);
    put(&mut ram, 2, 1);
    put(&mut ram, 13, BASE + 24);
    for (opcode, expected) in [
        (0x6848, 0x4433_2211), // LDR r0,[r1,#4]
        (0x5888, 0xa57f_8581), // LDR r0,[r1,r2]
        (0x7848, 0x81),        // LDRB r0,[r1,#1]
        (0x8848, 0x7f85),      // LDRH r0,[r1,#2]
        (0x5a88, 0xa500_0081), // LDRH r0,[r1,r2]
        (0x5688, 0xffff_ff81), // LDRSB r0,[r1,r2]
        (0x5e88, 0xffff_ff81), // LDRSH r0,[r1,r2]
    ] {
        assert_eq!(thumb(opcode, &mut ram), jump(THUMB, PC + 2));
        assert_eq!(get(&ram, 0), expected);
    }
    put(&mut ram, 0, 0x1020_3040);
    thumb(0x9001, &mut ram); // STR r0,[sp,#4]
    assert_eq!(get_word(&ram, 28), 0x1020_3040);
    thumb(0x9b01, &mut ram); // LDR r3,[sp,#4]
    assert_eq!(get(&ram, 3), 0x1020_3040);
    assert_eq!(get(&ram, 13), BASE + 24);

    thumb(0x5088, &mut ram); // STR r0,[r1,r2], aligns down
    assert_eq!(get_word(&ram, 0), 0x1020_3040);
    thumb(0x8048, &mut ram); // STRH r0,[r1,#2]
    thumb(0x7048, &mut ram); // STRB r0,[r1,#1]
    assert_eq!(get_word(&ram, 0), 0x3040_4040);
}

#[test]
fn arm_block_address_modes_advance_upward_and_preserve_low_base_bits() {
    for (mode, first, final_off) in [(0, 28, 24), (1, 32, 40), (2, 24, 24), (3, 36, 40)] {
        let mut ram = state();
        put(&mut ram, 0, 0xdead_beef);
        put(&mut ram, 5, BASE + 33);
        assert_eq!(arm(0xe825_8001 | (mode << 23), &mut ram), jump(ARM, PC + 4)); // STM{da,ia,db,ib} r5!,{r0,pc}
        assert_eq!(get_word(&ram, first), 0xdead_beef);
        assert_eq!(get_word(&ram, first + 4), PC + 12);
        assert_eq!(get(&ram, 5), BASE + final_off + 1);

        put_word(&mut ram, first + 4, BASE + 0x73);
        put(&mut ram, 5, BASE + 33);
        assert_eq!(
            arm(0xe815_8002 | (mode << 23), &mut ram),
            jump(ARM, BASE + 0x70)
        ); // LDM{da,ia,db,ib} r5,{r1,pc}
        assert_eq!(get(&ram, 1), 0xdead_beef);
        assert_eq!(get(&ram, 5), BASE + 33);
    }
}

#[test]
fn block_base_in_list_and_thumb_push_pop() {
    let mut ram = state();
    put(&mut ram, 0, BASE);
    put(&mut ram, 2, 0xfeed_beef);
    arm(0xe8a0_0005, &mut ram); // STMIA r0!,{r0,r2}: base first, store old base
    assert_eq!(get_word(&ram, 0), BASE);
    assert_eq!(get_word(&ram, 4), 0xfeed_beef);
    assert_eq!(get(&ram, 0), BASE + 8);
    put(&mut ram, 2, BASE + 8);
    thumb(0xc205, &mut ram); // STMIA r2!,{r0,r2}: base later, store new base
    assert_eq!(get_word(&ram, 8), BASE + 8);
    assert_eq!(get_word(&ram, 12), BASE + 16);
    assert_eq!(get(&ram, 2), BASE + 16);

    for ctx in [ARM, THUMB] {
        put_word(&mut ram, 12, 0x7654_3210);
        put(&mut ram, 2, BASE + 8);
        if ctx == ARM {
            arm(0xe8b2_0005, &mut ram); // LDMIA r2!,{r0,r2}
        } else {
            thumb(0xca05, &mut ram); // LDMIA r2!,{r0,r2}
        }
        assert_eq!((get(&ram, 0), get(&ram, 2)), (BASE + 8, 0x7654_3210));
    }

    put(&mut ram, 13, BASE + 65);
    put(&mut ram, 14, BASE + 0x72); // Bit 0 clear must not switch out of Thumb.
    thumb(0xb505, &mut ram); // PUSH {r0,r2,lr}
    assert_eq!(get(&ram, 13), BASE + 53);
    assert_eq!(get_word(&ram, 52), BASE + 8);
    assert_eq!(get_word(&ram, 56), 0x7654_3210);
    assert_eq!(get_word(&ram, 60), BASE + 0x72);
    assert_eq!(thumb(0xbd0a, &mut ram), jump(THUMB, BASE + 0x72)); // POP {r1,r3,pc}
    assert_eq!(get(&ram, 13), BASE + 65);
    assert_eq!((get(&ram, 1), get(&ram, 3)), (BASE + 8, 0x7654_3210));
    assert_eq!(ram.regs[&T].low_u64(), 1);
}

#[test]
fn empty_block_lists_transfer_only_pc_and_count_sixteen_registers() {
    let mut ram = state();
    put(&mut ram, 1, BASE + 132);
    arm(0xe921_0000, &mut ram); // STMDB r1!,{}
    assert_eq!(get(&ram, 1), BASE + 68);
    assert_eq!(get_word(&ram, 68), PC + 12);
    put(&mut ram, 1, BASE + 128);
    put_word(&mut ram, 68, BASE + 0x23);
    assert_eq!(arm(0xe831_0000, &mut ram), jump(ARM, BASE + 0x20)); // LDMDA r1!,{}
    assert_eq!(get(&ram, 1), BASE + 64);

    put(&mut ram, 1, BASE);
    thumb(0xc100, &mut ram); // STMIA r1!,{}
    assert_eq!(get(&ram, 1), BASE + 64);
    assert_eq!(get_word(&ram, 0), PC + 6);
    put_word(&mut ram, 64, BASE + 0x35);
    assert_eq!(thumb(0xc900, &mut ram), jump(THUMB, BASE + 0x34)); // LDMIA r1!,{}
    assert_eq!(get(&ram, 1), BASE + 128);

    put(&mut ram, 13, BASE + 192);
    thumb(0xb400, &mut ram); // PUSH {}
    assert_eq!(get(&ram, 13), BASE + 128);
    assert_eq!(get_word(&ram, 128), PC + 6);
    assert_eq!(thumb(0xbc00, &mut ram), jump(THUMB, PC + 6)); // POP {}
    assert_eq!(get(&ram, 13), BASE + 192);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Observed {
    Read(u32, Width),
    Write(u32, Width, u32),
    Reg(u16, u32),
    Trap(TrapReason),
}

fn trace_arm(opcode: u32, ram: &mut Ram) -> (Exit, Vec<Observed>) {
    let (exit, _, physical) = trace_arm_buses(opcode, ram);
    (exit, physical)
}

fn trace_arm_buses(opcode: u32, ram: &mut Ram) -> (Exit, Vec<Observed>, Vec<Observed>) {
    trace_buses(
        &Gba,
        Window {
            address: Address {
                context: ARM,
                pc: PC.into(),
            },
            bytes: &opcode.to_le_bytes(),
        },
        ram,
    )
}

fn trace_buses(
    lifter: &dyn Lifter,
    window: Window<'_>,
    ram: &mut Ram,
) -> (Exit, Vec<Observed>, Vec<Observed>) {
    fn memory_event(event: Event<'_>, physical: bool) -> Option<Observed> {
        let width = |access: Access| {
            assert_eq!(access.endian, Endian::Little);
            assert_eq!(
                access.align,
                if physical { access.width.bits() / 8 } else { 1 }
            );
            access.width
        };
        match event {
            Event::ReadMem(addr, a) => Some(Observed::Read(addr as u32, width(a))),
            Event::WriteMem(addr, a, v) => {
                Some(Observed::Write(addr as u32, width(a), v.low_u64() as u32))
            }
            Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadInput(..)
            | Event::Trap(_)
            | Event::Barrier(_)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => None,
        }
    }

    use Observed::{Reg, Trap};
    struct Bus<'a> {
        ram: &'a mut Ram,
        trace: Vec<Observed>,
    }
    impl MachineEnv for Bus<'_> {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            if let Some(memory) = memory_event(event, true) {
                self.trace.push(memory);
            } else if let Event::WriteReg(id, v) = event {
                self.trace.push(Reg(id.0, v.low_u64() as u32));
            } else if let Event::Trap(code) = event {
                self.trace.push(Trap(code));
                return Ok(None);
            }
            self.ram.event(event)
        }
    }

    struct Cpu<'a> {
        physical: GbaBus<Bus<'a>>,
        memory: Vec<Observed>,
    }
    impl MachineEnv for Cpu<'_> {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            self.memory.extend(memory_event(event, false));
            self.physical.event(event)
        }
    }

    put(ram, 15, window.address.pc as u32);
    let lifted = lifter.lift(window).expect("transfer lifts");
    let executable = Executable::new(&lifted.function).expect("transfer IR verifies");
    let mut bus = Cpu {
        physical: GbaBus {
            inner: Bus {
                ram,
                trace: Vec::new(),
            },
        },
        memory: Vec::new(),
    };
    let exit = executable
        .start(&[])
        .expect("no parameters")
        .run(&mut bus, 64)
        .expect("transfer replays");
    (exit, bus.memory, bus.physical.inner.trace)
}

#[test]
fn aligned_load_view_retains_aligned_events_and_omits_dynamic_misalignment_quirks() {
    use Observed::{Read, Reg};
    let aligned = assume_aligned_loads();
    let (b8, b16, b32) = (Width::B8, Width::B16, Width::B32);
    for (arm, thumb, width, even, odd) in [
        (0xe591_0000u32, 0x5888u16, b32, 0x7f85_81a5, (b32, 0xa57f_8581, 0x7f85_81a5)), // LDR
        (0xe1d1_00b0, 0x5a88, b16, 0x81a5, (b16, 0xa500_0081, 0x81a5)), // LDRH
        (0xe1d1_00f0, 0x5e88, b16, 0xffff_81a5, (b8, 0xffff_ff81, 0xffff_81a5)), // LDRSH
        (0xe5d1_0000, 0x5c88, b8, 0xa5, (b8, 0x81, 0x81)), // LDRB
        (0xe1d1_00d0, 0x5688, b8, 0xffff_ffa5, (b8, 0xffff_ff81, 0xffff_ff81)), // LDRSB
    ] {
        let arm = arm.to_le_bytes();
        let thumb = thumb.to_le_bytes();
        for (context, bytes) in [(ARM, arm.as_slice()), (THUMB, thumb.as_slice())] {
            let window = Window {
                address: Address {
                    context,
                    pc: PC.into(),
                },
                bytes,
            };
            for (low, exact, view) in [
                (0, (width, even), (width, even)),
                (1, (odd.0, odd.1), (width, odd.2)),
            ] {
                let address = BASE + low;
                let next = PC + bytes.len() as u32;
                for (lifter, (width, expected)) in [(&Gba as &dyn Lifter, exact), (&aligned, view)] {
                    let mut ram = state();
                    put_word(&mut ram, 0, 0x7f85_81a5);
                    put(&mut ram, 1, address);
                    let (exit, cpu, physical) = trace_buses(lifter, window, &mut ram);
                    let physical_address = address & !u32::from(width.bits() / 8 - 1);
                    assert_eq!(exit, jump(context, next));
                    assert_eq!(cpu, [Read(address, width)]);
                    assert_eq!(
                        physical,
                        [Read(physical_address, width), Reg(0, expected), Reg(15, next)],
                    );
                }
            }
        }
    }
}

#[test]
fn aligned_load_view_keeps_statically_misaligned_arm_loads_exact() -> Result<(), String> {
    use Observed::{Read, Reg};
    let aligned = assume_aligned_loads();
    for (opcode, width, physical_offset, expected) in [
        (0xe59f_0001u32, Width::B32, 0, 0xa57f_8581), // LDR r0,[pc,#1]
        (0xe1df_00b1, Width::B16, 0, 0xa500_0081), // LDRH r0,[pc,#1]
        (0xe1df_00f1, Width::B8, 1, 0xffff_ff81), // LDRSH r0,[pc,#1]
    ] {
        let window = Window {
            address: Address {
                context: ARM,
                pc: PC.into(),
            },
            bytes: &opcode.to_le_bytes(),
        };
        let exact = Gba.lift(window)?;
        let view = aligned.lift(window)?;
        assert_eq!(view.function, exact.function);
        assert_eq!(view.provenance, exact.provenance);
        let mut ram = state();
        ram.base = u64::from(PC + 8);
        put_word(&mut ram, 0, 0x7f85_81a5);
        let (exit, cpu, physical) = trace_buses(&aligned, window, &mut ram);
        assert_eq!(exit, jump(ARM, PC + 4));
        assert_eq!(cpu, [Read(PC + 9, width)]);
        assert_eq!(
            physical,
            [Read(PC + 8 + physical_offset, width), Reg(0, expected), Reg(15, PC + 4)],
        );
    }
    Ok(())
}

#[test]
fn checked_load_view_marks_only_dynamic_specialized_reads() -> Result<(), String> {
    let assumed = assume_aligned_loads();
    let checked = checked_assume_aligned_loads();
    for (opcode, expected_align) in [
        (0xe591_0000u32, 4), // LDR r0,[r1]
        (0xe1d1_00b0, 2), // LDRH r0,[r1]
        (0xe1d1_00f0, 2), // LDRSH r0,[r1]
        (0xe101_0092, 4), // SWP r0,r2,[r1]
        (0xe5d1_0000, 1), // LDRB r0,[r1]
        (0xe891_0001, 1), // LDMIA r1,{r0}
        (0xe59f_0001, 1), // LDR r0,[pc,#1]
        (0xe1df_00f1, 1), // LDRSH r0,[pc,#1]
    ] {
        let window = Window {
            address: Address { context: ARM, pc: PC.into() },
            bytes: &opcode.to_le_bytes(),
        };
        let expected = assumed.lift(window)?.function;
        let mut actual = checked.lift(window)?.function;
        let mut reads = 0;
        for inst in actual.blocks.iter_mut().flat_map(|block| &mut block.insts) {
            if let Op::ReadMem(access) = &mut inst.op {
                reads += 1;
                assert_eq!(access.align, expected_align);
                access.align = 1;
            }
        }
        assert_eq!(reads, 1);
        assert_eq!(actual, expected);
    }
    Ok(())
}

#[test]
fn checked_load_view_replays_through_gba_bus_and_rejects_misaligned_addresses() -> Result<(), String> {
    let checked = checked_assume_aligned_loads();
    for (opcode, width) in [
        (0xe591_0000u32, 4u32), // LDR r0,[r1]
        (0xe1d1_00b0, 2),       // LDRH r0,[r1]
        (0xe1d1_00f0, 2),       // LDRSH r0,[r1]
    ] {
        let function = checked
            .lift(Window {
                address: Address { context: ARM, pc: PC.into() },
                bytes: &opcode.to_le_bytes(),
            })?
            .function;
        let mut bus = GbaBus { inner: state() };
        put_word(&mut bus.inner, 8, 0x0000_1234);
        put(&mut bus.inner, 1, BASE + 8);
        Executable::new(&function)?.start(&[])?.run(&mut bus, 64)?;
        assert_eq!(get(&bus.inner, 0), 0x1234, "aligned {opcode:#x}");

        let mut bus = GbaBus { inner: state() };
        put(&mut bus.inner, 0, 0xdead_beef);
        put(&mut bus.inner, 1, BASE + 8 + width / 2);
        let error = Executable::new(&function)?
            .start(&[])?
            .run(&mut bus, 64)
            .expect_err("misaligned checked load violates the view precondition");
        assert_eq!(error, format!("misaligned access at {:#x}", BASE + 8 + width / 2));
        assert_eq!(get(&bus.inner, 0), 0xdead_beef, "no write after rejection");
    }
    Ok(())
}

#[test]
fn aligned_load_view_preserves_host_faults_before_writeback() -> Result<(), String> {
    let aligned = assume_aligned_loads();
    let window = Window {
        address: Address {
            context: ARM,
            pc: PC.into(),
        },
        bytes: &0xe1f1_00f2u32.to_le_bytes(), // LDRSH r0,[r1,#2]!
    };
    for lifter in [&Gba as &dyn Lifter, &aligned] {
        let mut bus = GbaBus { inner: state() };
        put(&mut bus.inner, 0, 0xdead_beef);
        put(&mut bus.inner, 1, 0x0400_0120); // MMIO is not mapped by this host.
        let function = lifter.lift(window)?.function;
        let error = Executable::new(&function)?
            .start(&[])?
            .run(&mut bus, 64)
            .expect_err("aligned MMIO read still faults");
        assert_eq!(error, "unmapped access at 0x4000122");
        assert_eq!(get(&bus.inner, 1), 0x0400_0120);
        assert_eq!(get(&bus.inner, 0), 0xdead_beef);
    }
    Ok(())
}

#[test]
fn swaps_read_before_write_and_handle_unaligned_words_and_aliased_registers() {
    use Observed::{Read, Reg, Write};
    let mut ram = state();
    put_word(&mut ram, 0, 0x4433_2211);
    put(&mut ram, 1, BASE + 1);
    put(&mut ram, 2, 0xdead_beef);
    let (exit, trace) = trace_arm(0xe101_0092, &mut ram); // SWP r0,r2,[r1]
    assert_eq!(exit, jump(ARM, PC + 4));
    assert_eq!(
        trace,
        [
            Read(BASE, Width::B32),
            Write(BASE, Width::B32, 0xdead_beef),
            Reg(0, 0x1144_3322),
            Reg(15, PC + 4)
        ]
    );
    let (_, trace) = trace_arm(0xe141_2092, &mut ram); // SWPB r2,r2,[r1]
    assert_eq!(
        trace,
        [
            Read(BASE + 1, Width::B8),
            Write(BASE + 1, Width::B8, 0xef),
            Reg(2, 0xbe),
            Reg(15, PC + 4)
        ]
    );
    let (_, trace) = trace_arm(0xe101_0091, &mut ram); // SWP r0,r1,[r1]
    assert_eq!(
        trace,
        [
            Read(BASE, Width::B32),
            Write(BASE, Width::B32, BASE + 1),
            Reg(0, 0xefde_adef),
            Reg(15, PC + 4)
        ]
    );
}

#[test]
fn word_swap_preserves_cpu_address_and_orders_physical_save_byte_transactions() {
    use Observed::{Read, Reg, Write};
    let aligned = assume_aligned_loads();
    let window = Window {
        address: Address {
            context: ARM,
            pc: PC.into(),
        },
        bytes: &0xe101_0092u32.to_le_bytes(), // SWP r0,r2,[r1]
    };
    for (base, low, read, write, previous, assumed_previous) in [
        (
            BASE,
            0,
            Read(BASE, Width::B32),
            Write(BASE, Width::B32, 0xdead_beef),
            0x4433_2211,
            0x4433_2211,
        ),
        (
            BASE,
            3,
            Read(BASE, Width::B32),
            Write(BASE, Width::B32, 0xdead_beef),
            0x3322_1144,
            0x4433_2211,
        ),
        (
            0x0f00_0000,
            3,
            Read(0x0f00_0003, Width::B8),
            Write(0x0f00_0003, Width::B8, 0xde),
            0x4444_4444,
            0x4444_4444,
        ),
    ] {
        for (lifter, previous) in [(&Gba as &dyn Lifter, previous), (&aligned, assumed_previous)] {
            let mut ram = state();
            ram.base = base.into();
            put_word(&mut ram, 0, 0x4433_2211);
            put(&mut ram, 1, base + low);
            put(&mut ram, 2, 0xdead_beef);
            let (exit, cpu, physical) = trace_buses(lifter, window, &mut ram);
            assert_eq!(exit, jump(ARM, PC + 4));
            assert_eq!(
                cpu,
                [
                    Read(base + low, Width::B32),
                    Write(base + low, Width::B32, 0xdead_beef),
                ],
            );
            assert_eq!(physical, [read, write, Reg(0, previous), Reg(15, PC + 4)]);
        }
    }
}

#[test]
fn normal_memory_does_not_keep_overwritten_multiply_carry_live() -> Result<(), String> {
    let entry = Address {
        context: ARM,
        pc: PC.into(),
    };
    let mut units = BTreeMap::new();
    for (i, opcode) in [
        0xe010_0291_u32, // MULS r0,r1,r2
        0xe595_4000,     // LDR r4,[r5]
        0xe356_0001,     // CMP r6,#1
    ]
    .into_iter()
    .enumerate()
    {
        let address = Address {
            pc: entry.pc + i as u64 * 4,
            ..entry
        };
        units.insert(
            address,
            Gba.lift(Window {
                address,
                bytes: &opcode.to_le_bytes(),
            })?,
        );
    }
    let l0 = link(entry, &units)?;
    let normal = canonical_body(&l0, &ir_passes::CANONICAL)?;
    let precise = ir_passes::canonical_body(&l0, &ir_passes::ObservationContract::canonical(MemoryContract::PreciseFaults, ir_passes::HostBus::GenericBus))?;
    let has_booth = |f: &Function| {
        f.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::Select) && i.results[0].width.bits() == 31)
    };
    assert!(has_booth(&l0));
    assert!(
        has_booth(&precise),
        "a precise fault observes carry at the load"
    );
    let ops = || normal.blocks.iter().flat_map(|b| &b.insts).map(|i| &i.op);
    assert!(!ops().any(|op| matches!(op, Op::Select)));
    assert!(ops().any(|op| matches!(op, Op::Binary(Binary::Mul))));
    assert!(ops().any(|op| matches!(op, Op::ReadMem(a) if a.width == Width::B32)));

    let mut initial = state();
    put(&mut initial, 1, 0x1234_5678);
    put(&mut initial, 2, 0xa5);
    put(&mut initial, 5, BASE + 1);
    put(&mut initial, 15, PC);
    put_word(&mut initial, 0, 0x4433_2211);
    let replay = |f: &Function, ram| -> Result<Ram, String> {
        let mut bus = GbaBus { inner: ram };
        assert_eq!(
            Executable::new(f)?.start(&[])?.run(&mut bus, 1024)?,
            jump(ARM, PC + 12)
        );
        Ok(bus.inner)
    };
    let expected = replay(&l0, initial.clone())?;
    assert_eq!(get(&expected, 0), 0xbbbb_bb58);
    assert_eq!(get(&expected, 4), 0x1144_3322);
    assert_eq!(get(&expected, C.0), 0);
    assert_eq!(replay(&normal, initial.clone())?.regs, expected.regs);
    assert_eq!(replay(&precise, initial.clone())?.regs, expected.regs);

    initial.bytes.clear();
    let fault = |f: &Function| -> Result<Ram, String> {
        let mut bus = GbaBus {
            inner: initial.clone(),
        };
        let result = Executable::new(f)?.start(&[])?.run(&mut bus, 1024);
        assert_eq!(result, Err(format!("unmapped access at {BASE:#x}")));
        Ok(bus.inner)
    };
    let expected = fault(&l0)?;
    assert_eq!(get(&expected, C.0), 1);
    assert_eq!(get(&expected, 15), PC + 4);
    assert_eq!(fault(&precise)?.regs, expected.regs);
    Ok(())
}

#[test]
fn conditional_memory_and_writeback_events_are_not_speculative() {
    use Observed::{Read, Reg, Write};
    let mut ram = state();
    put(&mut ram, 1, BASE);
    put_word(&mut ram, 0, 0x03a5_81f7);
    ram.regs.insert(Z, Bits::from_u64(Width::B1, 0));
    let (_, trace) = trace_arm(0x01f1_00f1, &mut ram); // LDRSHEQ r0,[r1,#1]!
    assert_eq!(trace, [Reg(15, PC + 4)]);
    ram.regs.insert(Z, Bits::from_u64(Width::B1, 1));
    let (_, trace) = trace_arm(0x01f1_00f1, &mut ram);
    assert_eq!(
        trace,
        [
            Read(BASE + 1, Width::B8),
            Reg(1, BASE + 1),
            Reg(0, 0xffff_ff81),
            Reg(15, PC + 4)
        ]
    );
    let (_, trace) = trace_arm(0x01f1_00f1, &mut ram);
    assert_eq!(
        trace,
        [
            Read(BASE + 2, Width::B16),
            Reg(1, BASE + 2),
            Reg(0, 0x03a5),
            Reg(15, PC + 4)
        ]
    );

    put(&mut ram, 0, 0xaabb_ccdd);
    put(&mut ram, 2, BASE + 36);
    let (_, trace) = trace_arm(0xe922_0005, &mut ram); // STMDB r2!,{r0,r2}
    assert_eq!(
        trace,
        [
            Write(BASE + 28, Width::B32, 0xaabb_ccdd),
            Reg(2, BASE + 28),
            Write(BASE + 32, Width::B32, BASE + 28),
            Reg(15, PC + 4)
        ]
    );

    put(&mut ram, 2, BASE + 29);
    put_word(&mut ram, 32, 0x1122_3344);
    let (_, trace) = trace_arm(0xe8b2_0005, &mut ram); // LDMIA r2!,{r0,r2}
    assert_eq!(
        trace,
        [
            Read(BASE + 28, Width::B32),
            Reg(2, BASE + 37),
            Reg(0, 0xaabb_ccdd),
            Read(BASE + 32, Width::B32),
            Reg(2, 0x1122_3344),
            Reg(15, PC + 4)
        ]
    );
}

#[test]
fn unmodeled_transfer_forms_trap_before_memory_or_writeback() {
    let mut ram = state();
    put(&mut ram, 1, BASE);
    for opcode in [
        0xe8d1_0001, // LDMIA r1,{r0}^: user bank
        0xe8f1_8001, // LDMIA r1!,{r0,pc}^: restore SPSR
        0xe8c1_0001, // STMIA r1,{r0}^: user bank
        0xe4b1_0004, // LDRT r0,[r1],#4: unprivileged bus access
        0xe4e1_0004, // STRBT r0,[r1],#4: unprivileged bus access
        0xe5b1_1004, // LDR r1,[r1,#4]!: overlapping destination and writeback
        0xe5a1_1004, // STR r1,[r1,#4]!: overlapping source and writeback
        0xe5bf_f004, // LDR pc,[pc,#4]!: base PC writeback
        0xe691_0001, // LDR r0,[r1],r1: overlapping offset and writeback
        0xe791_000f, // LDR r0,[r1,pc]: prohibited PC offset
        0xe101_f092, // SWP pc,r2,[r1]: prohibited PC operand
    ] {
        let (exit, trace) = trace_arm(opcode, &mut ram);
        assert_eq!(exit, Exit::Trap(TrapReason::Unimplemented), "{opcode:08x}");
        assert_eq!(
            trace,
            [Observed::Trap(TrapReason::Unimplemented)],
            "{opcode:08x}"
        );
    }
}
