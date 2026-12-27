use ir_image::{AdmissionPolicy, PlacementRequest};
use ir_sdk::{
    ByteLen, Elf64, Gba, N64, Program, Target,
    index::{IndexBuildRequest, IndexOutput, open_index},
    inspect::{DEFAULT_BYTE_LENGTH, GuestDataAddr, read_bytes},
};
use std::{
    fs,
    path::{Path, PathBuf},
};
fn query(
    program: &Program<impl Target>,
    path: &Path,
    query: &str,
    arg: &str,
) -> Result<Value, Box<dyn std::error::Error>> {
    let mut request = IndexBuildRequest::new(program);
    request.output = Some(IndexOutput::new(path));
    request.build()?;
    let mut session = open_index(path)?;
    let mut out = Vec::new();
    session.query_json(query, Some(arg), &mut out)?;
    Ok(serde_json::from_slice(&out)?)
}
fn preview(
    program: &Program<impl Target>,
    at: u64,
    n: usize,
) -> Result<Value, Box<dyn std::error::Error>> {
    let image = program.image();
    Ok(serde_json::to_value(read_bytes(
        image,
        GuestDataAddr::resolve(image.abi(), at)?,
        ByteLen::new(n),
    )?)?)
}
use serde_json::Value;

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        for n in 0.. {
            let path = std::env::temp_dir()
                .join(format!("custom-ir-image-bytes-{}-{n}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => return Err(error),
            }
        }
        unreachable!()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn elf_with_vtable() -> Vec<u8> {
    const ENTRY: u64 = 0x401000;
    const RODATA: u64 = 0x402000;
    let mut image = vec![0; 0x2080];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
    image[20..24].copy_from_slice(&1u32.to_le_bytes());
    image[24..32].copy_from_slice(&ENTRY.to_le_bytes());
    image[32..40].copy_from_slice(&64u64.to_le_bytes());
    image[52..58].copy_from_slice(&[64, 0, 56, 0, 2, 0]);
    for (offset, start, flags, size) in [(0x1000u64, ENTRY, 5u32, 8u64), (0x2000, RODATA, 4, 0x80)]
    {
        let at = if start == ENTRY { 64 } else { 120 };
        image[at..at + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        image[at + 4..at + 8].copy_from_slice(&flags.to_le_bytes());
        for (off, value) in [
            (8, offset),
            (16, start),
            (24, start),
            (32, size),
            (40, size),
            (48, 0x1000),
        ] {
            image[at + off..at + off + 8].copy_from_slice(&value.to_le_bytes());
        }
    }
    let displacement = (RODATA + 16 - (ENTRY + 7)) as u32;
    image[0x1000..0x1003].copy_from_slice(&[0x48, 0x8d, 0x05]); // lea rax, [rip + address point]
    image[0x1003..0x1007].copy_from_slice(&displacement.to_le_bytes());
    image[0x1007] = 0xc3;
    for (at, word) in [
        (0x2008, RODATA + 0x40),
        (0x2010, ENTRY),
        (0x2040, RODATA + 0x70),
        (0x2048, RODATA + 0x60),
        (0x2070, ENTRY),
    ] {
        image[at..at + 8].copy_from_slice(&word.to_le_bytes());
    }
    image[0x2060..0x206e].copy_from_slice(b"N4demo5ThingE\0");
    image
}

#[test]
fn zero_based_elf_headers_are_not_data_references() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = Scratch::new()?;
    let index = scratch.0.join("zero.index");
    let mut bytes = elf_with_vtable();
    bytes[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    bytes[56..58].copy_from_slice(&3u16.to_le_bytes());
    let header = 64 + 2 * 56;
    bytes[header..header + 8].copy_from_slice(&[1, 0, 0, 0, 4, 0, 0, 0]);
    for field in [32, 40, 48] {
        bytes[header + field..header + field + 8].copy_from_slice(&0x1000u64.to_le_bytes());
    }
    bytes[96..104].copy_from_slice(&11u64.to_le_bytes());
    bytes[104..112].copy_from_slice(&11u64.to_le_bytes());
    let ph = 0x400u64;
    bytes.copy_within(64..232, ph as usize);
    bytes[32..40].copy_from_slice(&ph.to_le_bytes());
    // The address lies in the gap between the ELF header and the moved PHDRs.
    bytes[0x1000..0x100b].copy_from_slice(&[0xb8, 0, 3, 0, 0, 0xba, 1, 0, 0, 0, 0xc3]);
    let elf = Program::<Elf64>::from_elf_bytes_at(bytes, PlacementRequest::at(0))?;
    let refs = query(&elf, &index, "--refs-from", "0x401000")?;
    let refs = refs["references"].as_array().expect("references");
    assert_eq!(
        refs.iter()
            .map(|reference| reference["address"].as_u64())
            .collect::<Vec<_>>(),
        [Some(0x300)]
    );
    Ok(())
}

#[test]
fn elf64_rtti_address_point_and_xref_survive_real_loader() -> Result<(), Box<dyn std::error::Error>>
{
    let dir = Scratch::new()?;
    let index = dir.0.join("fixture.index");
    let elf = Program::<Elf64>::from_elf_bytes(elf_with_vtable())?;
    let found = query(&elf, &index, "--find", "demo::Thing")?;
    assert_eq!(found["objects"][0]["provenance"], "rtti");
    assert_eq!(found["objects"][0]["base"], 0x402010);
    let mut bytes = Vec::new();
    open_index(index)?.query_json("--xrefs", Some("demo::Thing"), &mut bytes)?;
    let refs: Value = serde_json::from_slice(&bytes)?;
    let hits = refs["references"].as_array().expect("xref list");
    assert!(hits.iter().any(|hit| hit["function"]
        == serde_json::json!([arch_common::registers::x86::LONG.0, 0x401000])
        && hit["kind"] == "operand"));
    let preview = preview(&elf, 0x402060, 14)?;
    assert_eq!(preview["utf8"], "N4demo5ThingE");
    assert_eq!(preview["immutable"], true);
    assert_eq!(preview["section"], "PT_LOAD");
    Ok(())
}

#[test]
fn n64_preview_uses_guest_boot_mapping_and_gba_preview_rejects_cartridge_overrun()
-> Result<(), Box<dyn std::error::Error>> {
    let mut bytes = vec![0; 0x1010];
    bytes[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    bytes[8..12].copy_from_slice(&0x80000400u32.to_be_bytes());
    bytes[0x1000..0x1008].copy_from_slice(b"Boot\x1b[0m");
    let rom = Program::<N64>::from_n64_bytes(bytes)?;
    let boot = preview(&rom, 0x80000400, 8)?;
    assert_eq!(boot["section"], "boot payload");
    assert_eq!(boot["address"], 0xffff_ffff_8000_0400u64);
    assert_eq!(boot["immutable"], false);
    assert_eq!(boot["utf8"], "Boot");
    assert!(preview(&rom, 0x8000040c, 5).is_err());
    let cart = Program::<Gba>::from_gba_bytes(
        vec![b'A'; 0x140],
        None,
        AdmissionPolicy::AllowRawCartridge,
    )?;
    let gba = preview(&cart, 0x08000100, DEFAULT_BYTE_LENGTH)?;
    assert_eq!(gba["length"], 64);
    assert_eq!(gba["immutable"], true);
    assert!(preview(&cart, 0x08000101, DEFAULT_BYTE_LENGTH).is_err());
    assert!(preview(&rom, 0x08000100, DEFAULT_BYTE_LENGTH).is_err());
    Ok(())
}
#[test]
fn n64_boot_xrefs_include_data_even_without_declared_code_partitions()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = Scratch::new()?;
    let index = dir.0.join("boot.index");
    let mut bytes = vec![0; 0x1018];
    bytes[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    bytes[8..12].copy_from_slice(&0x80000400u32.to_be_bytes());
    // Materialize an address in the boot payload, then return it.
    for (i, op) in [0x3c02_8000u32, 0x3442_0410, 0x03e0_0008, 0]
        .into_iter()
        .enumerate()
    {
        bytes[0x1000 + i * 4..0x1004 + i * 4].copy_from_slice(&op.to_be_bytes());
    }
    let rom = Program::<N64>::from_n64_bytes(bytes)?;
    let refs = query(&rom, &index, "--xrefs", "0x80000410")?;
    assert!(
        refs["references"]
            .as_array()
            .expect("references")
            .iter()
            .any(|r| r["kind"] == "operand"),
        "{refs}"
    );
    Ok(())
}

#[test]
fn elf_code_segments_are_indexed_in_address_order() -> Result<(), String> {
    let mut image = elf_with_vtable();
    image[124..128].copy_from_slice(&5u32.to_le_bytes());
    for i in 64..120 {
        image.swap(i, i + 56);
    }
    let elf = ir_image::elf::Executable::load(&image, None)?;
    assert_eq!(elf.code_end(0x401007), Some(0x401008));
    assert_eq!(elf.code_end(0x402000), Some(0x402080));
    assert_eq!(elf.code_end(0x401008), None);
    Ok(())
}
