use ir_image::{AdmissionPolicy, ImageSource, PlacementRequest, SpanScope};

#[path = "support/pe_fixture.rs"]
#[allow(dead_code, reason = "only fixture builders and RVA constants are used")]
mod pe_fixture;

fn overlaps(start: u64, end: u64, target: u64, len: u64) -> bool {
    start < target + len && target < end
}

#[test]
fn pe_mapped_spans_exclude_import_holes_and_gate_writable_data() -> Result<(), String> {
    let bytes = pe_fixture::fixture(true);
    let image = ir_image::admit(
        ImageSource::Pe(&bytes),
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    ).map_err(|e| e.to_string())?;
    let base = image.load_base();
    let named_iat = base + u64::from(pe_fixture::NAMED_IAT_RVA);
    let ordinal_iat = base + u64::from(pe_fixture::ORDINAL_IAT_RVA);
    let delay_iat = base + u64::from(pe_fixture::DELAY_IAT_RVA);
    let data = base + u64::from(pe_fixture::RELOCATED_POINTER_RVA);

    let ro = image.mapped_spans(SpanScope::ConcreteReadonly);
    assert!(!ro.is_empty());
    for span in &ro {
        assert!(span.immutable && !span.initial_only, "{span:?}");
        assert!(span.start > base, "PE header Rva(0) must be excluded from ConcreteReadonly: {span:?}");
        assert!(!overlaps(span.start, span.end, named_iat, 8), "named IAT leaked into readonly: {span:?}");
        assert!(!overlaps(span.start, span.end, ordinal_iat, 8), "ordinal IAT leaked into readonly: {span:?}");
        assert!(!overlaps(span.start, span.end, delay_iat, 8), "delay IAT leaked into readonly: {span:?}");
        assert!(!overlaps(span.start, span.end, data, 8), "writable .data leaked into readonly: {span:?}");
    }

    let initial = image.mapped_spans(SpanScope::InitialMapped);
    // Every ConcreteReadonly byte interval must lie within InitialMapped.
    for r in &ro {
        assert!(
            initial.iter().any(|i| i.start <= r.start && r.end <= i.end && i.immutable),
            "ConcreteReadonly span not covered by immutable InitialMapped span: {r:?}"
        );
    }
    for span in &initial {
        assert!(!overlaps(span.start, span.end, named_iat, 8), "named IAT leaked into initial: {span:?}");
        assert!(!overlaps(span.start, span.end, ordinal_iat, 8), "ordinal IAT leaked into initial: {span:?}");
    }
    // Delay-load IAT holds initial file-backed thunk pointers (mutable, not synthetic).
    let delay_span = initial
        .iter()
        .find(|s| overlaps(s.start, s.end, delay_iat, 8))
        .expect("delay IAT span in InitialMapped");
    assert!(!delay_span.immutable && delay_span.initial_only, "{delay_span:?}");
    // Immutable .rdata bytes adjacent to loader holes remain immutable.
    assert!(initial.iter().any(|s| s.name == ".rdata" && s.immutable && !s.initial_only));
    let data_span = initial
        .iter()
        .find(|s| overlaps(s.start, s.end, data, 8))
        .expect(".data span in InitialMapped");
    assert!(!data_span.immutable && data_span.initial_only, "{data_span:?}");
    // Synthetic eager IAT slots must never appear in concrete_prefix previews.
    assert_eq!(image.concrete_prefix(named_iat, 8), None);
    assert_eq!(image.concrete_prefix(named_iat - 4, 16), Some(4));
    Ok(())
}

#[test]
fn pe_zero_fill_bss_section_is_searchable_in_initial_only() -> Result<(), String> {
    let mut b = pe_fixture::PeBuilder::new(false);
    b.entry = pe_fixture::ENTRY_RVA;
    b.section(".text", pe_fixture::ENTRY_RVA, 0x200, pe_fixture::CODE, vec![0xc3]);
    b.section(".bss", 0x3000, 0x100, pe_fixture::READ_WRITE, Vec::new());
    let bytes = b.build();
    let image = ir_image::admit(
        ImageSource::Pe(&bytes),
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    ).map_err(|e| e.to_string())?;
    let bss = image.load_base() + 0x3000;
    assert!(!image.mapped_spans(SpanScope::ConcreteReadonly).iter().any(|s| overlaps(s.start, s.end, bss, 1)));
    let span = image
        .mapped_spans(SpanScope::InitialMapped)
        .into_iter()
        .find(|s| s.start == bss && s.end == bss + 0x100)
        .expect(".bss virtual extent in InitialMapped");
    assert!(!span.immutable && span.initial_only && span.bytes.len() == 0x100);
    assert!(span.bytes.iter().all(|&byte| byte == 0));
    Ok(())
}

fn elf_ro_rw_and_header() -> Vec<u8> {
    let mut img = vec![0u8; 0x3100];
    img[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    img[16..20].copy_from_slice(&[2, 0, 62, 0]);
    img[20..24].copy_from_slice(&1u32.to_le_bytes());
    img[24..32].copy_from_slice(&0x401000u64.to_le_bytes());
    img[32..40].copy_from_slice(&64u64.to_le_bytes());
    img[52..58].copy_from_slice(&[64, 0, 56, 0, 3, 0]);
    for (i, (off, va, flags, size)) in [
        (0x1000u64, 0x401000u64, 5u32, 0x20u64),
        (0x2000, 0x402000, 4, 0x40),
        (0x3000, 0x403000, 6, 0x20),
    ]
    .into_iter()
    .enumerate()
    {
        let at = 64 + i * 56;
        img[at..at + 4].copy_from_slice(&1u32.to_le_bytes());
        img[at + 4..at + 8].copy_from_slice(&flags.to_le_bytes());
        for (field, val) in [(8, off), (16, va), (24, va), (32, size), (40, size), (48, 0x1000)] {
            img[at + field..at + field + 8].copy_from_slice(&val.to_le_bytes());
        }
    }
    img[0x1000] = 0xc3;
    img[0x2000..0x2006].copy_from_slice(b"rostr\0");
    img[0x3000..0x3006].copy_from_slice(b"rwstr\0");
    img
}

#[test]
fn elf_gba_and_n64_mapped_spans_enforce_immutability_and_boot_scope() -> Result<(), String> {
    let elf_bytes = elf_ro_rw_and_header();
    let elf = ir_image::admit(
        ImageSource::Elf(&elf_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    ).map_err(|e| e.to_string())?;
    let ro = elf.mapped_spans(SpanScope::ConcreteReadonly);
    assert!(ro.iter().any(|s| s.start == 0x402000 && s.immutable && !s.initial_only));
    assert!(!ro.iter().any(|s| overlaps(s.start, s.end, 0x403000, 1)), "writable ELF leaked into readonly");
    let init = elf.mapped_spans(SpanScope::InitialMapped);
    let rw = init.iter().find(|s| overlaps(s.start, s.end, 0x403000, 1)).expect("rw span");
    assert!(!rw.immutable && rw.initial_only, "{rw:?}");

    let gba_bytes = vec![b'G'; 0x140];
    let gba = ir_image::admit(
        ImageSource::Gba { rom: &gba_bytes, symbols: None },
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    ).map_err(|e| e.to_string())?;
    let gba_ro = gba.mapped_spans(SpanScope::ConcreteReadonly);
    assert_eq!(gba_ro.len(), 1);
    assert_eq!(gba_ro[0].start, 0x0800_0100);
    assert!(gba_ro[0].immutable && !gba_ro[0].initial_only);
    let gba_init = gba.mapped_spans(SpanScope::InitialMapped);
    assert_eq!(gba_init.len(), 2);
    assert_eq!(gba_init[0].start, 0x0800_0000);
    assert!(!gba_init[0].immutable && gba_init[0].initial_only);
    assert_eq!(gba_init[1].start, 0x0800_0100);
    assert!(gba_init[1].immutable && !gba_init[1].initial_only);

    let mut n64_bytes = vec![0u8; 0x1020];
    n64_bytes[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    n64_bytes[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    n64_bytes[0x1000..0x1005].copy_from_slice(b"Boot\0");
    let n64 = ir_image::admit(
        ImageSource::N64(n64_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    ).map_err(|e| e.to_string())?;
    assert!(n64.mapped_spans(SpanScope::ConcreteReadonly).is_empty());
    let n64_init = n64.mapped_spans(SpanScope::InitialMapped);
    assert_eq!(n64_init.len(), 1);
    assert!(!n64_init[0].immutable && n64_init[0].initial_only);
    assert!(n64_init[0].excluded_note.is_some());
    Ok(())
}
