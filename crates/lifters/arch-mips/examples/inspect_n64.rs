//! Inspect the big-endian boot payload under the explicitly printed boot mapping.
//! No execution, decompression, PIF boot simulation or implicit ROM search.
use arch_common::Lifted;
use arch_mips::{MIPS, O32};
use ir_analysis::{
    analyze_with_provenance,
    discover::{Limits, discover},
};
use ir_core::provenance::Address;
use std::{env, fs, path::PathBuf};
#[path = "n64/fixture.rs"]
mod fixture;
#[path = "n64/image.rs"]
mod image;
#[path = "n64/report.rs"]
mod report;

const USAGE: &str = "inspect_n64 [--rom PATH | --fixture] [--entry HEX] [--max-functions N]";
fn address(s: &str) -> Result<Address, String> {
    let digits = s
        .strip_prefix("0x")
        .or_else(|| s.strip_prefix("0X"))
        .unwrap_or(s);
    let mut pc = u64::from_str_radix(digits, 16).map_err(|e| format!("invalid entry {s}: {e}"))?;
    if pc <= u64::from(u32::MAX) {
        pc = (pc as u32 as i32 as i64) as u64;
    }
    if pc & 3 != 0 {
        return Err("entry must be word-aligned".into());
    }
    Ok(Address { context: MIPS, pc })
}
fn inspect(
    entry: Address,
    max_functions: usize,
    ro: &[(u64, &[u8])],
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
) -> Result<(), String> {
    let limits = Limits {
        max_functions,
        max_blocks_per_function: 512,
        max_indirect_targets: 32,
    };
    println!(
        "Root {:#018x}; limits: {} functions, {} lifted blocks/function, {} indirect targets/site",
        entry.pc, max_functions, limits.max_blocks_per_function, limits.max_indirect_targets
    );
    let d = discover(&[entry], &O32, ro, limits, decode, None)?;
    let analysis = analyze_with_provenance(&d.functions, &O32, &d.provenance)?;
    report::show(&d, &analysis)
}
fn main() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let mut rom = None;
    let mut fixture = false;
    let mut entry = None;
    let mut max_functions = None;
    while let Some(a) = args.next() {
        match a.to_str() {
            Some("--rom") if !fixture && rom.is_none() => {
                rom = Some(PathBuf::from(args.next().ok_or("--rom needs a path")?))
            }
            Some("--fixture") if rom.is_none() && !fixture => fixture = true,
            Some("--entry") if entry.is_none() => {
                entry = Some(address(
                    args.next()
                        .and_then(|a| a.into_string().ok())
                        .as_deref()
                        .ok_or("--entry needs a hex PC")?,
                )?)
            }
            Some("--max-functions") if max_functions.is_none() => {
                let n = args
                    .next()
                    .and_then(|a| a.into_string().ok())
                    .ok_or("--max-functions needs a positive integer")?
                    .parse::<usize>()
                    .map_err(|e| e.to_string())?;
                if n == 0 {
                    return Err("max-functions must be positive".into());
                }
                max_functions = Some(n);
            }
            Some("--help" | "-h") => {
                println!("{USAGE}");
                return Ok(());
            }
            _ => return Err(USAGE.into()),
        }
    }
    let limit = max_functions.unwrap_or(16);
    if fixture {
        let bytes = fixture::image();
        println!(
            "Offline VR4300 O32 fixture; entry={:#018x}, helper={:#018x}, switch table={:#018x}",
            fixture::ENTRY.pc,
            fixture::HELPER.pc,
            fixture::TABLE
        );
        println!(
            "RAM={:#018x}; return sentinel={:#018x}; only the linked fixture image is immutable",
            fixture::RAM,
            fixture::STOP
        );
        return inspect(
            entry.unwrap_or(fixture::ENTRY),
            limit,
            &[(fixture::CODE, &bytes)],
            |addr| fixture::decode(&bytes, addr),
        );
    }
    let Some(path) = rom else {
        if entry.is_some() || max_functions.is_some() {
            return Err(USAGE.into());
        }
        println!("SKIP: pass --rom PATH or --fixture");
        return Ok(());
    };
    let raw = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let image = image::Image::parse(raw)?;
    print!("ROM order: {}; normalized .z64 SHA-1: ", image.order);
    for byte in image.sha1 {
        print!("{byte:02x}");
    }
    println!();
    println!(
        "Title: {:?}; media: {:#04x}; cart ID: {:?}; region: {:#04x}; CRC1={:08x} CRC2={:08x}",
        image.title, image.media, image.code, image.region, image.crc1, image.crc2
    );
    let span = image.kernel_range();
    println!(
        "Header entry: {:#018x}; boot payload [0x1000..{:#x}) mapped at [{:#018x}..{:#018x})",
        image.entry.pc,
        0x1000 + span.end - span.start,
        span.start,
        span.end
    );
    let root = entry.unwrap_or(image.entry);
    if !span.contains(&root.pc) {
        return Err(format!(
            "entry {:#x} outside the mapped boot payload",
            root.pc
        ));
    }
    println!(
        "Analyzing startup bytes, not assuming immutable RDRAM, initial registers, DMA overlays or TLB aliases."
    );
    inspect(root, limit, &[], |addr| image.decode(addr))
}
