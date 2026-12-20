//! Synthetic input-sensitive ARM/Thumb program shared by adapter and controller tests.
use std::{fs, path::PathBuf};

use ir_mgba_adapter::{GBA_IWRAM_BASE, GBA_ROM_BASE};
use ir_protocol::{AccessKind, AddrSpan, Coord, ObservableMachine, ProbeId, ProbeMode, ProbeSpec, Projection, TransferKind, Trigger};

fn build_synthetic_rom() -> Vec<u8> {
    let mut rom = vec![0u8; 0x200];
    let put32 = |buf: &mut [u8], off: usize, val: u32| {
        buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
    };
    let put16 = |buf: &mut [u8], off: usize, val: u16| {
        buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
    };

    // Header entry: b 0x0800_00c0
    put32(&mut rom, 0x00, 0xea00_002e);
    // Fixed value required by GBA header check (0x96) and title.
    rom[0xb2] = 0x96;
    rom[0xa0..0xac].copy_from_slice(b"IRMGBA_TEST ");

    // ARM entry @ 0x0800_00c0
    put32(&mut rom, 0xc0, 0xe59f_0038); // ldr r0, [pc, #0x38] -> 0x0400_0130 (KEYINPUT)
    put32(&mut rom, 0xc4, 0xe59f_2038); // ldr r2, [pc, #0x38] -> 0x0300_0000 (IWRAM)
    put32(&mut rom, 0xc8, 0xe1d0_30b0); // ldrh r3, [r0]
    put32(&mut rom, 0xcc, 0xe313_0001); // tst r3, #1 (A button is active-low bit 0)
    put32(&mut rom, 0xd0, 0x03a0_1011); // moveq r1, #0x11 (A pressed)
    put32(&mut rom, 0xd4, 0x13a0_1022); // movne r1, #0x22 (A released)
    put32(&mut rom, 0xd8, 0xe582_1000); // str r1, [r2]
    put32(&mut rom, 0xdc, 0x059f_4024); // ldreq r4, [pc, #0x24] -> target_a | 1
    put32(&mut rom, 0xe0, 0x159f_4024); // ldrne r4, [pc, #0x24] -> target_b | 1
    put32(&mut rom, 0xe4, 0xe12f_ff14); // bx r4 (indirect ARM -> Thumb interworking)
    for off in (0xe8..0x100).step_by(4) {
        put32(&mut rom, off, 0xe1a0_0000); // nop
    }

    // Literal pool @ 0x100
    put32(&mut rom, 0x100, 0x0400_0130); // KEYINPUT
    put32(&mut rom, 0x104, GBA_IWRAM_BASE);
    put32(&mut rom, 0x108, (GBA_ROM_BASE + 0x110) | 1); // target_a (Thumb)
    put32(&mut rom, 0x10c, (GBA_ROM_BASE + 0x120) | 1); // target_b (Thumb)

    // Thumb target_a @ 0x0800_0110 (A pressed)
    put16(&mut rom, 0x110, 0x25a5); // mov r5, #0xa5
    put16(&mut rom, 0x112, 0x6055); // str r5, [r2, #4]
    put16(&mut rom, 0x114, 0xe7fe); // b .

    // Thumb target_b @ 0x0800_0120 (A released)
    put16(&mut rom, 0x120, 0x255a); // mov r5, #0x5a
    put16(&mut rom, 0x122, 0x6055); // str r5, [r2, #4]
    put16(&mut rom, 0x124, 0xe7fe); // b .

    // Header complement checksum at 0xbd: -(sum(0xa0..0xbc) + 0x19)
    let sum = rom[0xa0..0xbd].iter().fold(0u8, |acc, &b| acc.wrapping_add(b));
    rom[0xbd] = 0u8.wrapping_sub(sum.wrapping_add(0x19));
    rom
}

pub fn write_temp_rom(tag: &str) -> (PathBuf, Vec<u8>) {
    let bytes = build_synthetic_rom();
    let dir = std::env::temp_dir().join(format!("ir_mgba_test_{}_{tag}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join("synthetic.gba");
    fs::write(&path, &bytes).expect("write synthetic rom");
    (path, bytes)
}

pub fn install_branch_probes(machine: &mut impl ObservableMachine) -> (ProbeId, ProbeId) {
    let bx_probe = machine
        .install(ProbeSpec {
            trigger: Trigger::Transfer {
                at: Coord { context: 0, addr: u64::from(GBA_ROM_BASE + 0xe4) },
                kind: TransferKind::IndirectJump,
            },
            projections: vec![Projection::TransferTarget],
            mode: ProbeMode::Stream,
        })
        .expect("install bx probe");
    let watch_probe = machine
        .install(ProbeSpec {
            trigger: Trigger::MemAccess {
                span: AddrSpan::new(u64::from(GBA_IWRAM_BASE), 4).expect("IWRAM span"),
                access: AccessKind::Write,
            },
            projections: vec![Projection::WriteDelta],
            mode: ProbeMode::Stream,
        })
        .expect("install watch probe");
    (bx_probe, watch_probe)
}
