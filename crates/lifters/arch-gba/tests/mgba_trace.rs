use std::io::BufReader;

use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::{bus::GbaBus,
    trace::{Boundary, Bus, Trace},};
use ir_core::{
    ast::{Access, Bits, Endian, Width},
    provenance::Address,
};
use ir_eval::{
    Event, MachineEnv,
    trace::{Record, Replay, Request},
};

// A 14-byte synthetic image (including two zero bytes skipped by BX) hashes to the
// fixture's ROM digest. No emulator installation or game ROM is needed.
const FIXTURE: &str = include_str!("fixtures/mgba-trace-v1.txt");
const CPU_WORD: Access = Access {
    width: Width::B32,
    endian: Endian::Little,
    align: 1,
};
const WORD: Access = Access {
    align: 4,
    ..CPU_WORD
};
const HALF: Access = Access {
    width: Width::B16,
    align: 2,
    endian: Endian::Little,
};
const BYTE: Access = Access {
    width: Width::B8,
    align: 1,
    endian: Endian::Little,
};

#[test]
fn imports_observed_steps_and_external_boundaries() -> Result<(), String> {
    let trace = Trace::parse(FIXTURE.as_bytes())?;
    assert_eq!(trace.version, "synthetic-v1");
    assert_eq!(trace.rom_sha1, [
        0x34, 0x84, 0xe9, 0xf6, 0xf3, 0x35, 0x50, 0x23, 0xfb, 0x7b,
        0xfc, 0x51, 0xc4, 0x54, 0xe0, 0x12, 0x91, 0xd6, 0x27, 0x7c,
    ]);
    assert_eq!((trace.frame, trace.keys), (26, 1));
    assert_eq!(trace.initial.address(), Address { pc: 0x0800_0000, context: THUMB });
    assert_eq!(trace.initial_ram[&0x0200_0000], [0; 8]);
    assert_eq!(trace.initial_events, [
        Boundary::Dma { channel: 3, event: Bus { write: false, bytes: 4, address: 0x0300_0000, value: 0x4433_2211 } },
        Boundary::Dma { channel: 3, event: Bus { write: true, bytes: 4, address: 0x0200_0000, value: 0x4433_2211 } },
    ]);
    assert_eq!(trace.steps.len(), 5);
    assert_eq!(trace.steps[0].opcode, 0x6808);
    assert_eq!(trace.steps[0].state.regs[0], 0x1144_3322);
    assert_eq!(trace.steps[0].indirect, None);
    assert_eq!(trace.steps[0].bus.len(), 1);
    assert_eq!(trace.steps[1].bus.len(), 1);
    assert_eq!(trace.steps[2].indirect, Some(Address { pc: 0x0800_0008, context: ARM }));
    assert_eq!(trace.steps[3].opcode, 0xe12f_ff14);
    assert_eq!(trace.steps[3].indirect, Some(Address { pc: 0x0800_000c, context: THUMB }));
    let last = &trace.steps[4];
    assert_eq!(last.indirect, Some(last.address), "BX to self is still an edge");
    assert_eq!(last.state.address(), last.address);
    assert_eq!(last.after, [
        Boundary::Dma { channel: 1, event: Bus { write: false, bytes: 4, address: 0x0300_0004, value: 0x1144_3322 } },
        Boundary::Dma { channel: 1, event: Bus { write: true, bytes: 4, address: 0x0200_0004, value: 0x1144_3322 } },
        Boundary::Irq { entered: true, state: trace.final_state },
    ]);
    assert_eq!(trace.final_state.address(), Address { pc: 0x18, context: ARM });
    assert_eq!(trace.final_state.regs[14], 0x0800_0010);
    for base in [0x0200_0000, 0x0300_0000] {
        assert_eq!(trace.final_ram[&base], [0x11, 0x22, 0x33, 0x44, 0x22, 0x33, 0x44, 0x11]);
    }
    Ok(())
}

#[test]
fn accepts_incrementally_buffered_crlf_records() -> Result<(), String> {
    let crlf = FIXTURE.replace('\n', "\r\n");
    let trace = Trace::parse(BufReader::with_capacity(3, crlf.as_bytes()))?;
    assert_eq!(trace, Trace::parse(FIXTURE.as_bytes())?);
    Ok(())
}

#[test]
fn cpu_records_match_the_physical_side_of_gba_bus() -> Result<(), String> {
    let trace = Trace::parse(FIXTURE.as_bytes())?;
    let records = || trace.steps.iter().flat_map(|step| step.bus.iter().map(Bus::record));
    let read = Bits::from_u64(Width::B32, 0x4433_2211);
    let write = Bits::from_u64(Width::B32, 0x1144_3322);
    assert!(records().eq([
        Record { request: Request::ReadMem(0x0200_0000, WORD), outcome: Ok(Some(read.clone())) },
        Record { request: Request::WriteMem(0x0300_0004, WORD, write.clone()), outcome: Ok(None) },
    ]));

    let mut bus = GbaBus { inner: Replay::new(records()) };
    assert_eq!(bus.event(Event::ReadMem(0x0200_0001, CPU_WORD))?, Some(read));
    assert_eq!(bus.event(Event::WriteMem(0x0300_0004, CPU_WORD, &write))?, None);
    bus.inner.finish()?;

    for rejected in [
        Event::ReadMem(0x0204_0001, CPU_WORD), // same backing bytes, different bus address
        Event::ReadMem(0x0200_0000, Access { align: 1, ..HALF }),
        Event::WriteMem(0x0300_0004, CPU_WORD, &write), // reordered access
    ] {
        let mut bus = GbaBus { inner: Replay::new(records()) };
        assert!(bus.event(rejected).expect_err("must reject divergence").starts_with("trace event 0:"));
    }
    let mut bus = GbaBus { inner: Replay::new(records()) };
    bus.event(Event::ReadMem(0x0200_0001, CPU_WORD))?;
    assert_eq!(bus.inner.finish(), Err("unconsumed trace at event 1".into()));

    let mut bus = GbaBus { inner: Replay::new(records()) };
    bus.event(Event::ReadMem(0x0200_0001, CPU_WORD))?;
    let tampered = Bits::from_u64(Width::B32, 0x1144_3323);
    assert!(bus.event(Event::WriteMem(0x0300_0004, CPU_WORD, &tampered))
        .expect_err("must check write payload").starts_with("trace event 1:"));
    Ok(())
}

#[test]
fn physical_halfword_and_save_byte_are_not_word_transactions() -> Result<(), String> {
    let text = FIXTURE.replacen(
        "read 4 02000000 44332211\n",
        "read 2 04000130 3fe\nread 1 0e000003 a5\nwrite 1 0e000007 11\n",
        1,
    );
    let trace = Trace::parse(text.as_bytes())?;
    assert!(trace.steps[0].bus.iter().map(Bus::record).eq([
        Record { request: Request::ReadMem(0x0400_0130, HALF), outcome: Ok(Some(Bits::from_u64(Width::B16, 0x3fe))) },
        Record { request: Request::ReadMem(0x0e00_0003, BYTE), outcome: Ok(Some(Bits::from_u64(Width::B8, 0xa5))) },
        Record { request: Request::WriteMem(0x0e00_0007, BYTE, Bits::from_u64(Width::B8, 0x11)), outcome: Ok(None) },
    ]));
    Ok(())
}

#[test]
fn resumes_at_observed_address_after_irq_entry_and_exit() -> Result<(), String> {
    let irq = FIXTURE.lines().find_map(|line| line.strip_prefix("irq enter ")).expect("IRQ fixture");
    let thumb = FIXTURE.lines().rev().find_map(|line| line.strip_prefix("state ")).expect("last Thumb state");
    let arm = irq.strip_suffix(" 18").expect("IRQ vector");
    let text = FIXTURE.replacen(
        &format!("final {irq}\n"),
        &format!("step 18 a e1a00000\nstate {arm} 1c\nirq exit {thumb}\nstep 0800000c t 4720\nstate {thumb}\nedge 0800000c t 0800000c t\nfinal {thumb}\n"),
        1,
    );
    let trace = Trace::parse(text.as_bytes())?;
    let arm_step = &trace.steps[5];
    let thumb_step = &trace.steps[6];
    assert_eq!(arm_step.address, Address { pc: 0x18, context: ARM });
    assert_eq!(arm_step.state.address(), Address { pc: 0x1c, context: ARM });
    assert_eq!(arm_step.after, [Boundary::Irq { entered: false, state: thumb_step.state }]);
    assert_eq!(thumb_step.address, Address { pc: 0x0800_000c, context: THUMB });
    Ok(())
}

fn assert_rejected(from: &str, to: &str, expected: &str) {
    let text = FIXTURE.replacen(from, to, 1);
    assert_ne!(text, FIXTURE, "replacement did not change the fixture");
    let error = Trace::parse(text.as_bytes()).expect_err("must reject invalid trace");
    assert!(error.starts_with("line ") && error.contains(expected), "{error:?} lacks {expected:?}");
}

#[test]
fn rejects_malformed_records_and_trailing_input() {
    for (from, to, message) in [
        ("mgba-trace 1", "mgba-trace 2", "unsupported trace version or platform"),
        ("meta synthetic-v1", "initial synthetic-v1", "expected meta"),
        ("3484e9f6", "3484E9f6", "40 lowercase hex digits"),
        (" 1a 1\n", " 1a 400\n", "key mask contains non-GBA bits"),
        (" 1a 1\n", " 0x1a 1\n", "invalid hex frame"),
        (" 1a 1\n", " +1a 1\n", "invalid hex frame"),
        ("read 4 02000000", "read 3 02000000", "bus width must be 1, 2, or 4 bytes"),
        ("read 4 02000000", "read 4 02000001", "misaligned physical bus address"),
        ("read 4 02000000", "read 4 0e000000", "Game Pak save bus transactions must be bytes"),
        ("read 4 02000000 44332211", "read 1 02000000 100", "bus value exceeds transfer width"),
        ("read 4 02000000 44332211", "read 4 02000000 100000000", "invalid hex bus value"),
        ("dma 3 r", "dma 4 r", "DMA channel must be 0 through 3"),
        ("dma 3 r", "dma 3 read", "DMA direction must be r or w"),
        ("end\n", "end extra\n", "unexpected extra field"),
        ("end\n", "end\nend\n", "trailing data after end"),
        ("end\n", "end\n\n", "trailing data after end"),
        ("end\n", "end", "missing terminating newline"),
        ("end\n", "", "unexpected end of trace"),
    ] {
        assert_rejected(from, to, message);
    }
    assert_eq!(
        Trace::parse(b"\xff\n".as_slice()).expect_err("reject invalid text"),
        "line 1: invalid text",
    );
}

#[test]
fn rejects_tampered_modes_addresses_and_boundary_order() {
    for (from, to, message) in [
        ("initial 3f", "initial 20", "invalid ARM7 processor mode"),
        ("step 08000000 t", "step 08000000 thumb", "instruction mode must be a or t"),
        ("step 08000000 t", "step 08000001 t", "misaligned instruction PC"),
        ("step 08000000 t 6808", "step 08000000 t 10000", "Thumb opcode exceeds 16 bits"),
        ("step 08000002 t", "step 08000004 t", "does not match boundary CPU address"),
        ("step 08000008 a", "step 08000008 t", "does not match boundary CPU address"),
        ("edge 08000004 t", "edge 08000006 t", "edge does not match"),
        ("edge 08000004 t 08000008 a", "edge 08000004 t 08000008 t", "edge does not match"),
        ("edge 0800000c t 0800000c t\n", "edge 0800000c t 0800000c t\nedge 0800000c t 0800000c t\n", "expected step, dma, irq, or final"),
        ("read 4 02000000 44332211\n", "read 4 02000000 44332211\ndma 0 r 4 02000000 44332211\n", "expected state"),
        ("dma 1 r 4 03000004 11443322", "read 4 03000004 11443322", "expected step, dma, irq, or final"),
        ("irq enter 92", "irq exit 92", "IRQ exit outside IRQ mode"),
        ("irq enter 92", "irq enter 12", "invalid IRQ entry CPSR, vector, or link register"),
        ("irq enter 92 11443322", "irq enter 92 0", "IRQ boundary changed shared registers"),
        ("03000040 08000010 18", "03000040 0800000c 18", "invalid IRQ entry CPSR, vector, or link register"),
        ("final 92 11443322", "final 92 11443323", "final CPU state does not match"),
    ] {
        assert_rejected(from, to, message);
    }
}

#[test]
fn rejects_invalid_or_unmatched_snapshot_ranges() {
    for (from, to, message) in [
        ("ram 02000000 0000000000000000\nram 03000000 1122334400000000\n", "", "missing initial RAM snapshots"),
        ("ram 02000000 0000000000000000", "ram 02000000 0", "RAM hex data has odd length"),
        ("ram 02000000 0000000000000000", "ram 02000000 0z", "invalid RAM hex data"),
        ("ram 02000000 0000000000000000", "ram ffffffff 0000", "RAM range exceeds 32-bit address space"),
        ("ram 03000000 1122334400000000", "ram 02000007 1122334400000000", "overlapping or duplicate RAM range"),
        ("ram 03000000 1122334400000000", "ram 02000000 1122334400000000", "overlapping or duplicate RAM range"),
        ("endram 02000000 1122334422334411", "endram 02000001 1122334422334411", "final RAM range does not match"),
        ("endram 02000000 1122334422334411", "endram 02000000 11223344", "final RAM range does not match"),
        ("endram 03000000 1122334422334411\n", "", "missing final RAM snapshot ranges"),
    ] {
        assert_rejected(from, to, message);
    }

    let line = format!("ram 03000000 {}", "00".repeat(512 * 1024));
    assert_rejected("ram 03000000 1122334400000000", &line, "RAM snapshot exceeds size limit");
    let line = "x".repeat(2 * 512 * 1024 + 128);
    assert_rejected("end", &line, "line exceeds size limit");
}
