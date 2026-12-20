//! Inspect L2 evidence for one contiguous ARM or Thumb function in a raw GBA ROM.
//! Addresses and byte counts are hexadecimal; the ROM is mapped at 0x08000000.
//! Example: `cargo run -p ir-analysis --example gba_types -- ROM thumb 08088b80 14`.
//! Add `--fold-rom` to compare against a view using the ROM's primary Game Pak window.
//! For pokeemerald's `GetCameraCoords`, `thumb 08088b80 e --fold-rom` lifts only the code;
//! the literal pool at 0x08088b90 is read from the ROM, not lifted as instructions.
use arch_common::{Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use ir_analysis::{Analysis, Node, analyze, analyze_with_readonly, frame::FrameContract, view::link_calls};
use ir_core::provenance::Address;
use std::{
    collections::BTreeMap,
    fs::File,
    io::{Read, Seek, SeekFrom},
};

const ROM_BASE: u32 = 0x0800_0000;
const ROM_WINDOW: u32 = 0x0200_0000;
const ROM_HEADER: usize = 0x100;

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let path = args
        .next()
        .ok_or("usage: gba_types ROM (arm|thumb) HEX_ADDRESS HEX_SIZE [--fold-rom]")?;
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
    let fold_rom = match args.next().as_deref() {
        None => false,
        Some("--fold-rom") if args.next().is_none() => true,
        _ => return Err("unexpected option".into()),
    };
    let mut rom = File::open(path).map_err(|e| e.to_string())?;
    let offset = pc
        .checked_sub(ROM_BASE)
        .ok_or("address below ROM base")?;
    let size = rom.metadata().map_err(|e| e.to_string())?.len();
    if len == 0
        || offset
            .checked_add(len)
            .is_none_or(|end| u64::from(end) > size || end > ROM_WINDOW)
    {
        return Err("region outside first Game Pak window or image".into());
    }
    let (start, count) = if fold_rom {
        (0, size.min(u64::from(ROM_WINDOW)))
    } else {
        (offset, u64::from(len))
    };
    rom.seek(SeekFrom::Start(start.into()))
        .map_err(|e| e.to_string())?;
    let mut image = vec![0; count as usize];
    rom.read_exact(&mut image).map_err(|e| e.to_string())?;
    let code_offset = (offset - start) as usize;
    let bytes = &image[code_offset..code_offset + len as usize];
    let entry = Address {
        context: ctx,
        pc: pc.into(),
    };
    let mut units = BTreeMap::new();
    for i in (0..bytes.len()).step_by(if ctx == ARM { 4 } else { 2 }) {
        let address = Address {
            pc: entry.pc + i as u64,
            ..entry
        };
        let unit = Gba.lift(Window {
            address,
            bytes: &bytes[i..],
        })?;
        units.insert(address, unit);
    }
    let functions = BTreeMap::from([(entry, link_calls(entry, units, &AAPCS)?)]);
    let result = analyze(&functions, &AAPCS)?;
    show(entry, if fold_rom { "baseline L2" } else { "L2" }, &result);
    if fold_rom {
        // The header can contain a cartridge GPIO/RTC overlay rather than plain ROM.
        let range = image
            .get(ROM_HEADER..)
            .map(|bytes| (u64::from(ROM_BASE) + ROM_HEADER as u64, bytes));
        let folded = ir_passes::fold_readonly_memory(&functions[&entry], range.as_slice())?;
        let result = analyze_with_readonly(
            &BTreeMap::from([(entry, folded)]), &AAPCS, 100_000, &BTreeMap::new(),
            FrameContract::default(), range.as_slice(),
        )?;
        show(entry, "ROM-folded L2", &result);
    }
    Ok(())
}

fn show(entry: Address, label: &str, result: &Analysis) {
    let sig = &result.signatures[&entry];
    println!(
        "{:#010x} {}: {label} evidence ({} SSA values, {} constant memory sites)",
        entry.pc,
        if entry.context == ARM { "ARM" } else { "Thumb" },
        result.values.len(),
        result.constant_accesses.len(),
    );
    if !result.immutable_literals.is_empty() {
        println!("  Immutable literals ({} ordered read sites):", result.immutable_literals.len());
        for (&(_, site), literal) in &result.immutable_literals {
            println!(
                "    [{:#x}] {} {:?} (align {}) = {} at {site:?}",
                literal.address, literal.access.width, literal.access.endian,
                literal.access.align, literal.value_hex(),
            );
        }
    }
    let name = |r| Gba.register(r).map_or("?", |d| d.name);
    let show = |role: &str, r, n: Node| {
        let ty = &result.types[n.0];
        println!("  {role} {}: {:?}", name(r), ty.tags);
        show_fields(result, n);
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
    for (&(_, site), access) in &result.constant_accesses {
        println!(
            "  {site:?} {:?} [{:#010x}] {}: {:?}",
            access.field.access,
            access.address,
            access.field.width,
            result.types[access.payload.0].tags,
        );
        show_fields(result, access.payload);
    }
}

fn show_fields(result: &Analysis, node: Node) {
    for (field, targets) in result.types[node.0].fields() {
        let mut tags = std::collections::BTreeSet::new();
        for t in targets {
            tags.extend(result.types[t.0].tags.iter().copied());
        }
        println!(
            "    {:?} {:+} {}: {:?}",
            field.access, field.offset, field.width, tags
        );
    }
}
