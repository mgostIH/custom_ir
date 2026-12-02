//! Inspect L2 evidence for one contiguous ARM or Thumb function in a raw GBA ROM.
//! Addresses and byte counts are hexadecimal; the ROM is mapped at 0x08000000.
//! Example: `cargo run -p ir-analysis --example gba_types -- ROM thumb 08088b80 14`.
use arch_common::{Lifter, Window};
use arch_gba::{AAPCS, ARM, Gba, THUMB};
use ir_analysis::{Node, analyze, view::link_calls};
use ir_core::provenance::Address;
use std::{
    collections::BTreeMap,
    fs::File,
    io::{Read, Seek, SeekFrom},
};

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let path = args
        .next()
        .ok_or("usage: gba_types ROM (arm|thumb) HEX_ADDRESS HEX_SIZE")?;
    let ctx = match args.next().as_deref() {
        Some("arm") => ARM,
        Some("thumb") => THUMB,
        _ => return Err("expected arm or thumb".into()),
    };
    let hex = |s: Option<String>| {
        u32::from_str_radix(
            s.ok_or("missing hexadecimal argument")?
                .trim_start_matches("0x"),
            16,
        )
        .map_err(|e| e.to_string())
    };
    let pc = hex(args.next())?;
    let len = hex(args.next())?;
    if args.next().is_some() {
        return Err("unexpected option".into());
    }
    let mut rom = File::open(path).map_err(|e| e.to_string())?;
    let offset = pc
        .checked_sub(0x0800_0000)
        .ok_or("address below ROM base")?;
    let size = rom.metadata().map_err(|e| e.to_string())?.len();
    if len == 0
        || offset
            .checked_add(len)
            .is_none_or(|end| u64::from(end) > size || end > 0x0200_0000)
    {
        return Err("region outside first Game Pak window or image".into());
    }
    rom.seek(SeekFrom::Start(offset.into()))
        .map_err(|e| e.to_string())?;
    let mut bytes = vec![0; len as usize];
    rom.read_exact(&mut bytes).map_err(|e| e.to_string())?;
    let entry = Address {
        context: ctx,
        pc: pc.into(),
    };
    let mut units = BTreeMap::new();
    let mut calls = BTreeMap::new();
    for i in (0..bytes.len()).step_by(if ctx == ARM { 4 } else { 2 }) {
        let address = Address {
            pc: entry.pc + i as u64,
            ..entry
        };
        let unit = Gba.lift(Window {
            address,
            bytes: &bytes[i..],
        })?;
        if let Some(call) = Gba::direct_call(&unit) {
            calls.insert(address, call);
        }
        units.insert(address, unit);
    }
    let f = link_calls(entry, units, &calls, &AAPCS)?;
    let result = analyze(&BTreeMap::from([(entry, f)]), &AAPCS)?;
    let sig = &result.signatures[&entry];
    println!(
        "{pc:#010x} {}: L2 evidence ({} SSA values)",
        if ctx == ARM { "ARM" } else { "Thumb" },
        result.values.len()
    );
    let name = |r| Gba.register(r).map_or("?", |d| d.name);
    let show = |role: &str, r, n: Node| {
        let ty = &result.types[n.0];
        println!("  {role} {}: {:?}", name(r), ty.tags);
        for (field, targets) in &ty.fields {
            let mut tags = std::collections::BTreeSet::new();
            for t in targets {
                tags.extend(result.types[t.0].tags.iter().copied());
            }
            println!(
                "    {:?} {:+} {}: {:?}",
                field.access, field.offset, field.width, tags
            );
        }
    };
    for (&r, &n) in &sig.inputs {
        show("input", r, n);
    }
    for (&r, &n) in &sig.outputs {
        show("possible output", r, n);
    }
    for slot in result.frames[&entry].slots.values() {
        println!(
            "  entry SP{:+} {}: {} read(s), {} write(s)",
            slot.offset,
            slot.width,
            slot.reads.len(),
            slot.writes.len()
        );
    }
    Ok(())
}
