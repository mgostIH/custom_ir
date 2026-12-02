use arch_common::{Lifter, Window};
use arch_x86::*;
use ir_core::{ast::*, provenance::*};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
const BASE: u64 = 0x1000;
fn code(bytes: &[u8]) -> Result<arch_common::Lifted, String> {
    X86.lift(Window {
        address: Address {
            context: LONG,
            pc: BASE,
        },
        bytes,
    })
}
struct Bus(Ram);
impl MachineEnv for Bus {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        if matches!(e, Event::Trap(_)) {
            Ok(None)
        } else {
            self.0.event(e)
        }
    }
}
fn env() -> Bus {
    let mut bus = Bus(Ram {
        base: BASE,
        bytes: vec![0; 128],
        ..Ram::default()
    });
    for n in 0..=22 {
        let w = X86.register(RegId(n)).expect("modeled reg").width;
        bus.0.regs.insert(RegId(n), Bits::from_u64(w, 0));
    }
    bus
}
fn run(bytes: &[u8], bus: &mut Bus) -> Result<Exit, String> {
    let f = code(bytes)?.function;
    Executable::new(&f)?.start(&[])?.run(bus, 200)
}
fn reg(bus: &Bus, r: RegId) -> u64 {
    bus.0.regs[&r].low_u64()
}
fn set(bus: &mut Bus, r: RegId, n: u64) {
    bus.0
        .regs
        .insert(r, Bits::from_u64(X86.register(r).expect("reg").width, n));
}
#[test]
fn partial_register_writes_obey_rex_and_zero_extension() -> Result<(), String> {
    let mut b = env();
    set(&mut b, RegId(0), 0x1122_3344_5566_7788);
    set(&mut b, RegId(4), 0xff00);
    for (bytes, expected) in [
        (&[0xb4, 0xab][..], 0x112233445566ab88),
        (&[0xb0, 0x01], 0x112233445566ab01),
        (&[0x66, 0xb8, 0x78, 0x56], 0x1122334455665678),
        (&[0x40, 0xb4, 0x22], 0x1122334455665678),
        (&[0xb8, 0xef, 0xcd, 0xab, 0x89], 0x89abcdef),
    ] {
        run(bytes, &mut b)?;
        assert_eq!(reg(&b, RegId(0)), expected);
    }
    assert_eq!(reg(&b, RegId(4)), 0xff22);
    Ok(())
}
#[test]
fn signed_immediates_parity_aux_carry_and_overflow() -> Result<(), String> {
    let mut b = env();
    set(&mut b, RegId(0), 0x7f);
    run(&[0x04, 1], &mut b)?;
    for (r, value) in [(OF, 1), (CF, 0), (AF, 1), (ZF, 0), (SF, 1), (PF, 0)] {
        assert_eq!(reg(&b, r), value);
    }
    set(&mut b, RegId(0), 0);
    run(&[0x48, 0x83, 0xc0, 0xff], &mut b)?;
    assert_eq!(reg(&b, RegId(0)), u64::MAX);
    set(&mut b, CF, 1);
    run(&[0x48, 0xff, 0xc0], &mut b)?;
    assert_eq!(reg(&b, CF), 1);
    assert_eq!(reg(&b, ZF), 1);
    run(&[0x48, 0x83, 0xd8, 0], &mut b)?;
    assert_eq!(reg(&b, RegId(0)), u64::MAX);
    assert_eq!(reg(&b, CF), 1);
    Ok(())
}
#[test]
fn rip_relative_sib_and_address_size_override() -> Result<(), String> {
    let mut b = env();
    b.0.bytes[8..12].copy_from_slice(&0x80000081u32.to_le_bytes());
    run(&[0x48, 0x63, 0x05, 1, 0, 0, 0], &mut b)?;
    assert_eq!(reg(&b, RegId(0)), 0xffff_ffff_8000_0081);
    set(&mut b, RegId(0), 0xffff_0000_0000_1000);
    set(&mut b, RegId(1), 2);
    run(&[0x67, 0x8b, 0x14, 0x88], &mut b)?;
    assert_eq!(reg(&b, RegId(2)), 0x8000_0081);
    run(&[0x48, 0x8d, 0x54, 0x48, 0x20], &mut b)?;
    assert_eq!(reg(&b, RegId(2)), 0xffff000000001024);
    Ok(())
}
#[test]
fn invalid_faulting_and_unsupported_instructions_are_distinct() -> Result<(), String> {
    let mut b = env();
    assert!(code(&[0x48, 0x8b]).is_err());
    for (r, bytes, reason) in [
        (RegId(0), &[0x8b, 0x00][..], GP),
        (RegId(4), &[0x8b, 0x04, 0x24][..], SS),
        (RegId(4), &[0x3e, 0x8b, 0x04, 0x24][..], SS),
        (RegId(0), &[0x36, 0x8b, 0x00][..], GP),
    ] {
        set(&mut b, r, 0x8000_0000_0000);
        assert_eq!(run(bytes, &mut b)?, Exit::Trap(reason));
    }
    set(&mut b, RegId(0), 0x7fff_ffff_fffe);
    assert_eq!(run(&[0x8b, 0x00], &mut b)?, Exit::Trap(GP));
    assert_eq!(
        run(&[0x0f, 0x05], &mut b)?,
        Exit::Trap(TrapReason::Unimplemented)
    ); // SYSCALL
    assert_eq!(
        run(&[0x64, 0x8b, 0x00], &mut b)?,
        Exit::Trap(TrapReason::Unimplemented)
    ); // FS-based load
    let unit = code(&[0x48, 0x01, 0xc8, 0xff])?;
    assert_eq!(unit.len, 3);
    for bundle in unit.provenance.values() {
        assert_eq!(
            bundle[0].address,
            Address {
                pc: BASE,
                context: LONG
            }
        );
        assert_eq!(&*bundle[0].bytes, [0x48, 0x01, 0xc8]);
    }
    Ok(())
}
