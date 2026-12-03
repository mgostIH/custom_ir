//! Verify an imported hardware trace; the emulator and the ROM are not needed for replay.
use std::{collections::BTreeMap, env, fs::File, io::BufReader};
use arch_gba::{bus::{Region, region}, hardware::Label, trace::{Boundary, Bus, Trace}};
use ir_core::provenance::Address;

fn main() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let usage = "replay_mgba FILE.trace";
    let path = args.next().ok_or(usage)?;
    if args.next().is_some() { return Err(usage.into()); }
    if path == "--help" { println!("{usage}"); return Ok(()); }
    let trace = Trace::parse(BufReader::new(File::open(&path).map_err(|e| format!("{path:?}: {e}"))?))?;
    let stats = emerald_save::trace_replay::verify(&trace)?;
    print!("mGBA {} ROM SHA-1 ", trace.version);
    for b in trace.rom_sha1 { print!("{b:02x}"); }
    println!("; frame {} keys={:#05x}", trace.frame, trace.keys);
    println!("Verified {stats}");
    println!("  Next PC {:#010x} -> {:#010x}; CPSR {:#010x} -> {:#010x}",
        trace.initial.regs[15], trace.final_state.regs[15], trace.initial.cpsr, trace.final_state.cpsr);
    let mut edges = BTreeMap::<(Address, Address), usize>::new();
    let mut touches = BTreeMap::new();
    let mut observe = |boundary: Option<u8>, pc: Option<Address>, bus: &Bus| {
        if matches!(region(bus.address), Region::Io | Region::Oam | Region::Palette | Region::Vram | Region::GamePakSave) {
            let (n, _, _) = touches.entry((boundary, bus.address, bus.bytes, bus.write)).or_insert((0usize, pc, bus.value));
            *n += 1;
        }
    };
    for event in &trace.initial_events {
        if let Boundary::Dma { channel, event } = event { observe(Some(*channel), None, event); }
    }
    for step in &trace.steps {
        if let Some(target) = step.indirect { *edges.entry((step.address, target)).or_default() += 1; }
        for bus in &step.bus { observe(None, Some(step.address), bus); }
        for event in &step.after {
            if let Boundary::Dma { channel, event } = event { observe(Some(*channel), Some(step.address), event); }
        }
    }
    println!("Observed indirect edges: {} distinct (not exhaustive)", edges.len());
    for ((a,b), count) in edges.iter().take(12) {
        println!("  {:#010x}/ctx{} -> {:#010x}/ctx{} x{count}", a.pc, a.context.0, b.pc, b.context.0);
    }
    println!("Hardware touches: {} distinct address/width/direction/source tuples", touches.len());
    for ((dma, addr, bytes, write), (n, site, value)) in touches.into_iter().take(16) {
        let owner = dma.map_or_else(|| "CPU".into(), |i| format!("DMA{i}"));
        let pc = site.map_or_else(|| "at initial boundary".into(), |a| format!("at {:#010x}/ctx{}", a.pc, a.context.0));
        println!("  {owner} {}{} {} [{addr:#010x}] x{n}; first {value:#x} {pc}", if write { "W" } else { "R" }, bytes * 8, Label(addr, u16::from(bytes)));
    }
    Ok(())
}
