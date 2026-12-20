use arch_common::{MachineTarget, image_sha1, registers::{gba::{ARM, THUMB}, mips::MIPS, x86::LONG}};
use ir_image::{AdmissionPolicy, ImageBytes, ImageSource, LoadedExecutable, Placement, PlacementRequest, admit, hex_digest};

#[path = "support/cartridge.rs"]
mod cartridge;
#[path = "support/pe_fixture.rs"]
mod pe_fixture;

type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn rebased_pe_preserves_pdata_and_only_dispatch_can_see_eager_iat() -> Result {
    use pe_fixture::{DELAY_IAT_RVA, ENTRY_RVA, IMAGE_BASE, NAMED_IAT_RVA};
    let base = IMAGE_BASE - 0x1_0000;
    let image = admit(ImageSource::Pe(&pe_fixture::fixture(true)), PlacementRequest::at(base), Default::default())?;
    assert_eq!(image.mapping().placement(), Placement::Pe { preferred: IMAGE_BASE, load_base: base });
    let entry = base + u64::from(ENTRY_RVA);
    assert!(image.executable().scopes().iter().any(|&(root, start, end)| root.1 == entry && start == entry && end > entry));
    assert!(image.decode(image.target().pc(LONG, entry)?)?.is_some());
    let covers = |spans: &[(u64, &[u8])], rva: u32| spans.iter().any(|&(at, bytes)|
        (at..at + bytes.len() as u64).contains(&(base + u64::from(rva))));
    let dispatch = image.static_dispatch();
    let numeric = image.numeric();
    assert!(covers(dispatch.spans(), NAMED_IAT_RVA));
    assert!(!covers(numeric.spans(), NAMED_IAT_RVA));
    assert!(!covers(dispatch.spans(), DELAY_IAT_RVA));
    assert!(!covers(numeric.spans(), DELAY_IAT_RVA));
    let ImageBytes::Pe(pe) = image.bytes() else { panic!("expected PE") };
    let loaded = LoadedExecutable::Pe(pe);
    assert!(!loaded.admits_numeric(image.executable().ranges(), dispatch.spans()));
    assert!(loaded.admits_numeric(image.executable().ranges(), numeric.spans()));
    Ok(())
}

#[test]
fn swapped_rom_uses_normalized_identity_but_never_supplies_an_unmapped_delay_slot() -> Result {
    let mut rom = vec![0; ir_image::n64::BOOT_START + 4];
    rom[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    rom[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    rom[ir_image::n64::BOOT_START..].copy_from_slice(&0x0c00_1084u32.to_be_bytes());
    let expected = hex_digest(image_sha1(&rom));
    for pair in rom.as_chunks_mut::<2>().0 { pair.reverse(); }
    let image = admit(ImageSource::N64(rom), Default::default(), Default::default())?;
    assert_eq!(image.digest(), expected);
    let entry = 0xffff_ffff_8000_0400;
    assert_eq!(image.mapping().placement(), Placement::MappedBoot { entry });
    let ImageBytes::N64(boot) = image.bytes() else { panic!("expected boot payload") };
    assert_eq!(boot.payload_slice(entry..entry + 4), Some(&0x0c00_1084u32.to_be_bytes()[..]));
    assert_eq!(boot.payload_slice(entry - 1..entry), None);
    assert_eq!(boot.payload_slice(entry..entry + 5), None);
    assert!(image.static_dispatch().spans().is_empty());
    assert!(image.numeric().spans().is_empty());
    assert!(image.decode(image.target().pc(MIPS, entry + 4)?)?.is_none());
    let error = image.decode(image.target().pc(MIPS, entry)?).expect_err("missing delay slot");
    assert!(error.to_string().contains("delay slot"));
    Ok(())
}

#[test]
fn cartridge_symbol_extents_require_byte_agreement_and_mode_specific_code() -> Result {
    let start = gba_image::FOLDABLE_START as u32;
    let (elf, mut rom) = cartridge::cartridge(&[0x70, 0x47, 0, 0], &[
        ("$t", start, 0, 0), ("$d", start + 2, 0, 0), ("entry", start | 1, 2, 0x12),
    ]);
    let paired = |rom: &[u8]| admit(ImageSource::Gba { rom, symbols: Some(&elf) },
        Default::default(), AdmissionPolicy::RequireMatchedCartridge);
    let digest = hex_digest(image_sha1(&rom));
    let image = paired(&rom)?;
    let at = MachineTarget::GBA.pc(THUMB, start.into())?;
    assert!(image.identity().matched_symbols());
    assert_eq!(image.symbols().functions()[&at.address()], ("entry".to_owned(), 2));
    assert_eq!(image.executable().scopes(), &[(at.address().into(), start.into(), u64::from(start) + 2)]);
    assert!(image.decode(at)?.is_some());
    assert!(image.decode(image.target().pc(ARM, start.into())?)?.is_none());
    assert!(image.decode(image.target().pc(THUMB, u64::from(start) + 2)?)?.is_none());
    rom[0x100] ^= 1;
    assert!(paired(&rom).err().expect("mismatched pair").to_string().contains("ROM/ELF byte mismatch"));
    assert!(admit(ImageSource::Gba { rom: &rom, symbols: None }, Default::default(),
        AdmissionPolicy::RequireMatchedCartridge).is_err());
    assert_eq!(image.digest(), digest);
    Ok(())
}
