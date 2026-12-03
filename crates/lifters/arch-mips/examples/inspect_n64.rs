//! Inspect the big-endian boot payload under the explicitly printed boot mapping.
//! No execution, decompression, PIF boot simulation or implicit ROM search.
use arch_common::Lifted;
use arch_mips::{MIPS, O32};
use ir_analysis::{
    analyze_with_readonly,
    dossier::{Image, ImageMapping},
    discover::{Limits, discover},
    frame::FrameContract,
};
use ir_core::provenance::Address;
use std::{env, fs, path::PathBuf};
#[path = "n64/dossier.rs"]
mod dossier;
#[path = "n64/fixture.rs"]
mod fixture;
#[path = "n64/image.rs"]
mod image;
#[path = "n64/report.rs"]
mod report;

const USAGE: &str =
    "inspect_n64 [--dossier] [--rom PATH | --fixture] [--entry HEX] [--max-functions N]";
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
    dossier_source: Option<dossier::Source<'_>>,
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
) -> Result<(), String> {
    let limits = Limits {
        max_functions,
        max_blocks_per_function: 512,
        max_indirect_targets: 32,
    };
    if dossier_source.is_none() {
        println!(
            "Root {:#018x}; limits: {} functions, {} lifted blocks/function, {} indirect targets/site",
            entry.pc, max_functions, limits.max_blocks_per_function, limits.max_indirect_targets
        );
    }
    let d = discover(&[entry], &O32, ro, limits, decode, None)?;
    let analysis = analyze_with_readonly(
        &d.functions, &O32, 100_000, &d.provenance, FrameContract::default(), ro,
    )?;
    match dossier_source {
        Some(source) => dossier::write(
            &mut std::io::stdout().lock(),
            &d,
            &analysis,
            entry,
            limits,
            source,
        ),
        None => report::show(&d, &analysis),
    }
}
fn main() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let mut rom = None;
    let mut fixture = false;
    let mut dossier = false;
    let mut entry = None;
    let mut max_functions = None;
    while let Some(a) = args.next() {
        match a.to_str() {
            Some("--rom") if !fixture && rom.is_none() => {
                rom = Some(PathBuf::from(args.next().ok_or("--rom needs a path")?))
            }
            Some("--fixture") if rom.is_none() && !fixture => fixture = true,
            Some("--dossier") if !dossier => dossier = true,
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
                if dossier || args.any(|arg| arg == "--dossier") {
                    eprintln!("{USAGE}");
                } else {
                    println!("{USAGE}");
                }
                return Ok(());
            }
            _ => return Err(USAGE.into()),
        }
    }
    let limit = max_functions.unwrap_or(16);
    if fixture {
        let bytes = fixture::image();
        let ro = [(fixture::CODE, bytes.as_slice())];
        let mappings = [ImageMapping {
            guest: fixture::ENTRY,
            file_offset: 0,
            len: bytes.len() as u64,
        }];
        let digest = dossier.then(|| dossier::sha1_hex(arch_common::image_sha1(&bytes)));
        let metadata = digest.as_deref().map(|sha1| dossier::Source {
            image: dossier::fixture_image(&mappings, &ro, sha1),
            rom_order: None,
        });
        if !dossier {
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
        }
        return inspect(
            entry.unwrap_or(fixture::ENTRY),
            limit,
            &ro,
            metadata,
            |addr| fixture::decode(&bytes, addr),
        );
    }
    let Some(path) = rom else {
        if entry.is_some() || max_functions.is_some() || dossier {
            return Err(USAGE.into());
        }
        println!("SKIP: pass --rom PATH or --fixture");
        return Ok(());
    };
    let raw = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let image = image::Image::parse(raw)?;
    let digest = dossier::sha1_hex(image.sha1);
    if !dossier {
        println!("ROM order: {}; normalized .z64 SHA-1: {digest}", image.order);
        println!(
            "Title: {:?}; media: {:#04x}; cart ID: {:?}; region: {:#04x}; CRC1={:08x} CRC2={:08x}",
            image.title, image.media, image.code, image.region, image.crc1, image.crc2
        );
    }
    let span = image.kernel_range();
    let mappings = [ImageMapping {
        guest: image.entry,
        file_offset: image::BOOT_START as u64,
        len: span.end - span.start,
    }];
    if !dossier {
        println!(
            "Header entry: {:#018x}; boot payload [0x1000..{:#x}) mapped at [{:#018x}..{:#018x})",
            image.entry.pc,
            mappings[0].file_offset + mappings[0].len,
            span.start,
            span.end
        );
    }
    let root = entry.unwrap_or(image.entry);
    if !span.contains(&root.pc) {
        return Err(format!(
            "entry {:#x} outside the mapped boot payload",
            root.pc
        ));
    }
    let metadata = if dossier {
        Some(dossier::Source {
            image: Image {
                origin: "n64_rom_normalized_z64_boot_decode_only",
                digest: Some(&digest),
                mappings: &mappings,
                readonly: &[],
            },
            rom_order: Some(image.order.name()),
        })
    } else {
        println!(
            "Analyzing startup bytes, not assuming immutable RDRAM, initial registers, DMA overlays or TLB aliases."
        );
        None
    };
    inspect(root, limit, &[], metadata, |addr| image.decode(addr))
}
