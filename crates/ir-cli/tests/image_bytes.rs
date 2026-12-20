use std::{fs, path::PathBuf, process::{Command, Output}};

use serde_json::Value;

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        for n in 0.. {
            let path = std::env::temp_dir().join(format!("custom-ir-image-bytes-{}-{n}", std::process::id()));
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
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn invoke(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output().expect("run custom-ir")
}

fn checked(args: &[&str]) -> Vec<u8> {
    let run = invoke(args);
    assert!(run.status.success(), "{args:?}: {}", String::from_utf8_lossy(&run.stderr));
    run.stdout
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
    for (offset, start, flags, size) in [(0x1000u64, ENTRY, 5u32, 8u64), (0x2000, RODATA, 4, 0x80)] {
        let at = if start == ENTRY { 64 } else { 120 };
        image[at..at + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        image[at + 4..at + 8].copy_from_slice(&flags.to_le_bytes());
        for (off, value) in [(8, offset), (16, start), (24, start), (32, size), (40, size), (48, 0x1000)] {
            image[at + off..at + off + 8].copy_from_slice(&value.to_le_bytes());
        }
    }
    let displacement = (RODATA + 16 - (ENTRY + 7)) as u32;
    image[0x1000..0x1003].copy_from_slice(&[0x48, 0x8d, 0x05]); // lea rax, [rip + address point]
    image[0x1003..0x1007].copy_from_slice(&displacement.to_le_bytes());
    image[0x1007] = 0xc3;
    for (at, word) in [(0x2008, RODATA + 0x40), (0x2010, ENTRY), (0x2040, RODATA + 0x70), (0x2048, RODATA + 0x60), (0x2070, ENTRY)] {
        image[at..at + 8].copy_from_slice(&word.to_le_bytes());
    }
    image[0x2060..0x206e].copy_from_slice(b"N4demo5ThingE\0");
    image
}

#[test]
fn zero_based_elf_headers_are_not_data_references() -> Result<(), Box<dyn std::error::Error>> {
    let scratch = Scratch::new()?;
    let elf = scratch.0.join("zero.elf");
    let index = scratch.0.join("zero.index");
    let mut bytes = elf_with_vtable();
    bytes[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    bytes[56..58].copy_from_slice(&3u16.to_le_bytes());
    let header = 64 + 2 * 56;
    bytes[header..header + 8].copy_from_slice(&[1, 0, 0, 0, 4, 0, 0, 0]);
    for field in [32, 40, 48] { bytes[header + field..header + field + 8].copy_from_slice(&0x1000u64.to_le_bytes()); }
    bytes[96..104].copy_from_slice(&11u64.to_le_bytes());
    bytes[104..112].copy_from_slice(&11u64.to_le_bytes());
    let ph = 0x400u64;
    bytes.copy_within(64..232, ph as usize);
    bytes[32..40].copy_from_slice(&ph.to_le_bytes());
    // The address lies in the gap between the ELF header and the moved PHDRs.
    bytes[0x1000..0x100b].copy_from_slice(&[0xb8, 0, 3, 0, 0, 0xba, 1, 0, 0, 0, 0xc3]);
    fs::write(&elf, bytes)?;
    let path = index.to_str().expect("index path");
    checked(&["elf", elf.to_str().expect("elf path"), "--base", "0", "--index-all", "--index-out", path]);
    let refs: Value = serde_json::from_slice(&checked(&["query", path, "--refs-from", "0x401000", "--format", "json"]))?;
    let refs = refs["references"].as_array().expect("references");
    assert_eq!(refs.iter().map(|reference| reference["address"].as_u64()).collect::<Vec<_>>(), [Some(0x300)]);
    Ok(())
}

#[test]
fn elf64_rtti_address_point_and_xref_survive_real_loader() -> Result<(), Box<dyn std::error::Error>> {
    let dir = Scratch::new()?;
    let elf = dir.0.join("fixture.elf");
    let index = dir.0.join("fixture.index");
    fs::write(&elf, elf_with_vtable())?;
    let (elf, index) = (elf.to_str().expect("ELF path"), index.to_str().expect("index path"));
    checked(&["elf", elf, "--index-all", "--index-out", index]);
    let found: Value = serde_json::from_slice(&checked(&["query", index, "--find", "demo::Thing", "--format", "json"]))?;
    assert_eq!(found["objects"][0]["provenance"], "rtti");
    assert_eq!(found["objects"][0]["base"], 0x402010);
    let refs: Value = serde_json::from_slice(&checked(&["query", index, "--xrefs", "demo::Thing", "--format", "json"]))?;
    let hits = refs["references"].as_array().expect("xref list");
    assert!(hits.iter().any(|hit| hit["function"] == serde_json::json!([arch_common::registers::x86::LONG.0, 0x401000]) && hit["kind"] == "operand"));
    let preview: Value = serde_json::from_slice(&checked(&["read-bytes", "--elf", elf, "--address", "0x402060", "--length", "14", "--format", "json"]))?;
    assert_eq!(preview["utf8"], "N4demo5ThingE");
    assert_eq!(preview["immutable"], true);
    assert_eq!(preview["section"], "PT_LOAD");
    Ok(())
}

#[test]
fn n64_preview_uses_guest_boot_mapping_and_gba_preview_rejects_cartridge_overrun() -> Result<(), Box<dyn std::error::Error>> {
    let dir = Scratch::new()?;
    let rom = dir.0.join("fixture.z64");
    let mut bytes = vec![0; 0x1010];
    bytes[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    bytes[8..12].copy_from_slice(&0x80000400u32.to_be_bytes());
    bytes[0x1000..0x1008].copy_from_slice(b"Boot\x1b[0m");
    fs::write(&rom, bytes)?;
    let rom = rom.to_str().expect("N64 image path");
    let preview: Value = serde_json::from_slice(&checked(&["read-bytes", "--n64", rom, "--address", "0x80000400", "--length", "8", "--format", "json"]))?;
    assert_eq!(preview["section"], "boot payload");
    assert_eq!(preview["address"], 0xffff_ffff_8000_0400u64);
    assert_eq!(preview["immutable"], false);
    assert_eq!(preview["utf8"], "Boot");
    assert!(!invoke(&["read-bytes", "--n64", rom, "--address", "0x8000040c", "--length", "5"]).status.success());
    let cart = dir.0.join("fixture.gba");
    fs::write(&cart, [b'A'; 0x140])?;
    let cart = cart.to_str().expect("GBA image path");
    let preview: Value = serde_json::from_slice(&checked(&["read-bytes", "--real", cart, "--address", "0x08000100", "--format", "json"]))?;
    assert_eq!(preview["length"], 64);
    assert_eq!(preview["immutable"], true);
    assert!(!invoke(&["read-bytes", "--real", cart, "--address", "0x08000101"]).status.success());
    assert!(!invoke(&["read-bytes", "--real", cart, "--n64", rom, "--address", "0x08000100"]).status.success());
    Ok(())
}

#[test]
fn n64_boot_xrefs_include_data_even_without_declared_code_partitions() -> Result<(), Box<dyn std::error::Error>> {
    let dir = Scratch::new()?;
    let rom = dir.0.join("boot.z64");
    let index = dir.0.join("boot.index");
    let mut bytes = vec![0; 0x1018];
    bytes[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    bytes[8..12].copy_from_slice(&0x80000400u32.to_be_bytes());
    // Materialize an address in the boot payload, then return it.
    for (i, op) in [0x3c02_8000u32, 0x3442_0410, 0x03e0_0008, 0].into_iter().enumerate() {
        bytes[0x1000 + i * 4..0x1004 + i * 4].copy_from_slice(&op.to_be_bytes());
    }
    fs::write(&rom, bytes)?;
    let path = index.to_str().expect("index path");
    checked(&["n64", "--n64", rom.to_str().expect("ROM path"), "--index-all", "--index-out", path]);
    let refs: Value = serde_json::from_slice(&checked(&["query", path, "--xrefs", "0x80000410", "--format", "json"]))?;
    assert!(refs["references"].as_array().expect("references").iter().any(|r| r["kind"] == "operand"), "{refs}");
    Ok(())
}

#[test]
fn elf_code_segments_are_indexed_in_address_order() -> Result<(), String> {
    let mut image = elf_with_vtable();
    image[124..128].copy_from_slice(&5u32.to_le_bytes());
    for i in 64..120 { image.swap(i, i + 56); }
    let elf = ir_image::elf::Executable::load(&image, None)?;
    assert_eq!(elf.code_end(0x401007), Some(0x401008));
    assert_eq!(elf.code_end(0x402000), Some(0x402080));
    assert_eq!(elf.code_end(0x401008), None);
    Ok(())
}
