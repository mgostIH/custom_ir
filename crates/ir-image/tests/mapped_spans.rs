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
    assert!(!gba_init[0].executable, "cartridge header/GPIO is not code");
    assert!(gba_init[1].executable && gba_ro[0].executable);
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

fn synthetic_elf(
    kind: u16,
    machine: u16,
    segs: &[(u32, u32, u64, u64, u64, u64)],
    payload: &[(usize, &[u8])],
) -> Vec<u8> {
    let header_end = 64 + segs.len() * 56;
    let max_end = payload
        .iter()
        .map(|(off, data)| off + data.len())
        .max()
        .unwrap_or(0)
        .max(header_end + 0x200);
    let mut buf = vec![0u8; max_end];
    buf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    buf[16..18].copy_from_slice(&kind.to_le_bytes());
    buf[18..20].copy_from_slice(&machine.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&(segs.len() as u16).to_le_bytes());
    for (i, &(ty, flags, off, vaddr, filesz, memsz)) in segs.iter().enumerate() {
        let p = 64 + i * 56;
        buf[p..p + 4].copy_from_slice(&ty.to_le_bytes());
        buf[p + 4..p + 8].copy_from_slice(&flags.to_le_bytes());
        buf[p + 8..p + 16].copy_from_slice(&off.to_le_bytes());
        buf[p + 16..p + 24].copy_from_slice(&vaddr.to_le_bytes());
        buf[p + 32..p + 40].copy_from_slice(&filesz.to_le_bytes());
        buf[p + 40..p + 48].copy_from_slice(&memsz.to_le_bytes());
    }
    for &(off, data) in payload {
        buf[off..off + data.len()].copy_from_slice(data);
    }
    buf
}

#[test]
fn shared_geometry_agrees_across_static_elf_pie_and_pe() -> Result<(), String> {
    use arch_common::{FileOffset, StaticVa};
    use ir_analysis::elf::{ET_DYN, ET_EXEC, EM_X86_64, PF_R, PF_W, PF_X, PT_LOAD};

    let code_bytes = [0xb8u8, 1, 0, 0, 0, 0xc3];
    let ro_bytes = b"readonly\0";
    let rw_bytes = b"writable\0";
    let elf_cases = [
        (ET_EXEC, 0x401000u64, 0u64, None),
        (ET_DYN, 0x1000, 0x5555_5555_4000, Some(0x5555_5555_4000)),
        (ET_DYN, 0x1000, 0x6000_0000_0000, Some(0x6000_0000_0000)),
        (ET_DYN, 0x1000, 0xffff_8000_0000_0000, Some(0xffff_8000_0000_0000)),
    ];
    let lifter = ir_image::elf::analysis_lifter(false);
    for (kind, text_va, base, load_arg) in elf_cases {
        let segs = [
            (PT_LOAD, PF_R | PF_X, 0x1000, text_va, 0x10, 0x40),
            (PT_LOAD, PF_R, 0x2000, text_va + 0x1000, 0x20, 0x20),
            (PT_LOAD, PF_R | PF_W, 0x3000, text_va + 0x2000, 0x10, 0x30),
            // Pure BSS executable segment: mapped, never file-backed executable code.
            (PT_LOAD, PF_R | PF_X, 0x3010, text_va + 0x3000, 0, 0x100),
        ];
        let mut raw = synthetic_elf(
            kind,
            EM_X86_64,
            &segs,
            &[
                (0x1000, &code_bytes),
                (0x2000, ro_bytes),
                (0x3000, rw_bytes),
            ],
        );
        raw.resize(0x3100, 0);
        raw[24..32].copy_from_slice(&text_va.to_le_bytes());

        let analysis = ir_analysis::elf::layout(&raw, base)?;
        let image = ir_image::elf::Executable::load(&raw, load_arg)?;
        assert_eq!(image.image(), (analysis.image_start, analysis.image_end));
        let expected_mappings: Vec<_> = analysis
            .loads
            .iter()
            .filter_map(|seg| {
                let (span, file_off) = seg.geometry.executable_backing_span()?;
                Some((span.start().get(), file_off.get(), span.len()))
            })
            .collect();
        let actual_mappings: Vec<_> = image
            .mappings()
            .into_iter()
            .map(|m| (m.guest.pc, m.file_offset, m.len))
            .collect();
        assert_eq!(actual_mappings, expected_mappings);
        assert_eq!(actual_mappings.len(), 1, "pure BSS PT_LOAD must not appear in code mappings");

        for seg in &analysis.loads {
            let start = seg.geometry.vaddr().get();
            let loaded = image.bytes(start).expect("segment mapped");
            assert!(loaded.len() as u64 >= seg.geometry.memsz());
            assert_eq!(&loaded[..seg.data.len()], seg.data);
            assert!(loaded[seg.data.len()..seg.geometry.memsz() as usize].iter().all(|&b| b == 0));

            if seg.geometry.is_bss_only() {
                assert_eq!(seg.geometry.file_offset_of(StaticVa(start)), None);
                assert_eq!(image.file_offset_of(StaticVa(start)), None);
                assert_eq!(image.code_end(start), None);
                assert!(image.decode(ir_core::provenance::Address {
                    context: arch_common::registers::x86::LONG,
                    pc: start,
                }, None, &lifter)?.is_none());
            } else {
                let first = StaticVa(start);
                let last = StaticVa(start + seg.geometry.backed_len() - 1);
                let end = StaticVa(start + seg.geometry.backed_len());
                let base_off = seg.geometry.file_offset().get();
                assert_eq!(image.file_offset_of(first), Some(FileOffset(base_off)));
                assert_eq!(seg.geometry.file_offset_of(first), Some(FileOffset(base_off)));
                assert_eq!(
                    image.file_offset_of(last),
                    Some(FileOffset(base_off + seg.geometry.backed_len() - 1))
                );
                assert_eq!(
                    seg.geometry.file_offset_of(last),
                    Some(FileOffset(base_off + seg.geometry.backed_len() - 1))
                );
                assert_eq!(image.file_offset_of(end), None);
                assert_eq!(seg.geometry.file_offset_of(end), None);
                assert_eq!(image.file_offset_of(StaticVa(start - 1)), None);
            }
        }
        let text_start = base + text_va;
        let decoded = image.decode(ir_core::provenance::Address {
            context: arch_common::registers::x86::LONG,
            pc: text_start,
        }, None, &lifter)?;
        assert!(decoded.is_some());
        assert!(image.decode(ir_core::provenance::Address {
            context: arch_common::registers::x86::LONG,
            pc: text_start + 0x10,
        }, None, &lifter)?.is_none(), "zero-fill suffix must not decode");
    }

    // Preferred and rebased PE share geometry across ir-analysis and ir-image.
    let pe_bytes = pe_fixture::fixture(false);
    for rebased in [None, Some(pe_fixture::IMAGE_BASE + 0x20000)] {
        let analysis = ir_analysis::pe::layout(&pe_bytes, rebased)?;
        let image = ir_image::pe::Executable::load(&pe_bytes, rebased)?;
        let base = rebased.unwrap_or(pe_fixture::IMAGE_BASE);
        assert_eq!(image.base(), base);
        assert_eq!(analysis.base, base);
        for sec in &analysis.sections {
            let start = sec.geometry.vaddr().get();
            if sec.geometry.is_bss_only() {
                assert_eq!(image.file_offset_of(StaticVa(start)), None);
                assert_eq!(sec.geometry.file_offset_of(StaticVa(start)), None);
                continue;
            }
            let first = StaticVa(start);
            let last = StaticVa(start + sec.geometry.backed_len() - 1);
            let end = StaticVa(start + sec.geometry.backed_len());
            let off = sec.geometry.file_offset().get();
            assert_eq!(image.file_offset_of(first), Some(FileOffset(off)));
            assert_eq!(sec.geometry.file_offset_of(first), Some(FileOffset(off)));
            assert_eq!(image.file_offset_of(last), Some(FileOffset(off + sec.geometry.backed_len() - 1)));
            assert_eq!(image.file_offset_of(end), None);
            assert_eq!(sec.geometry.file_offset_of(end), None);
            if sec.geometry.perms().execute {
                let (slice_va, slice) = image
                    .executable_backing_slice(ir_core::provenance::Address {
                        context: arch_common::registers::x86::LONG,
                        pc: start,
                    })
                    .expect("backed executable section");
                assert_eq!(slice_va, start);
                assert_eq!(slice, sec.data);
            }
        }
    }
    Ok(())
}

#[test]
fn shared_elf_geometry_negative_controls_agree_between_analysis_and_image() {
    use ir_analysis::elf::{
        ET_DYN, ET_EXEC, EM_X86_64, PF_R, PF_W, PF_X, PN_XNUM, PT_DYNAMIC, PT_GNU_RELRO, PT_LOAD,
    };
    use ir_analysis::geometry::MAX_LOAD_SEGMENTS;

    let assert_both_err = |label: &str, bytes: &[u8], analysis_base: u64, image_base: Option<u64>, a_needle: &str, i_needle: &str| {
        let a = ir_analysis::elf::layout(bytes, analysis_base).err().unwrap_or_else(|| {
            panic!("{label}: ir-analysis unexpectedly accepted")
        });
        let i = ir_image::elf::Executable::load(bytes, image_base).err().unwrap_or_else(|| {
            panic!("{label}: ir-image unexpectedly accepted")
        });
        assert!(a.contains(a_needle), "{label}: ir-analysis error {a:?} missing {a_needle:?}");
        assert!(i.contains(i_needle), "{label}: ir-image error {i:?} missing {i_needle:?}");
    };

    // Format hints match across both layers.
    for (bytes, needle) in [
        (&b"MZ\0\0"[..], "Windows PE"),
        (&b"\x00asm\x01\0\0\0"[..], "WASM"),
        (&b"\xcf\xfa\xed\xfe\0\0\0\0"[..], "Mach-O"),
        (&[0x80, 0x37, 0x12, 0x40][..], "N64"),
        (&b"\x7fELF\x01\x01\x01\0"[..], "ELF32"),
        (&b"\x7fELF\x02\x02\x01\0"[..], "big-endian"),
    ] {
        let a = ir_analysis::elf::layout(bytes, 0).err().expect("analysis hint");
        let i = ir_image::elf::Executable::load(bytes, None).err().expect("image hint");
        assert!(a.contains(needle) && i.contains(needle), "mismatch for {needle}: {a:?} vs {i:?}");
    }

    // Truncated program header table.
    let mut trunc_ph = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_LOAD, PF_R, 0x100, 0x401000, 0x10, 0x10)], &[]);
    trunc_ph.truncate(80);
    assert_both_err("truncated phdr", &trunc_ph, 0, None, "truncated", "Invalid ELF program header");

    // Truncated segment payload.
    let trunc_seg = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_LOAD, PF_R, 0x1000, 0x401000, 0x20, 0x20)], &[]);
    assert_both_err("truncated segment", &trunc_seg, 0, None, "outside the file", "outside the file");

    // p_filesz > p_memsz.
    let filesz_gt = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_LOAD, PF_R, 0x100, 0x401000, 0x21, 0x20)], &[]);
    assert_both_err("filesz > memsz", &filesz_gt, 0, None, "size", "size");

    // zero-memsz with nonzero filesz alongside a valid PT_LOAD.
    let zero_memsz = synthetic_elf(
        ET_EXEC,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R | PF_X, 0x100, 0x402000, 0x10, 0x10),
            (PT_LOAD, PF_R, 0x100, 0x401000, 1, 0),
        ],
        &[],
    );
    let a_zero = ir_analysis::elf::layout(&zero_memsz, 0).err().expect("analysis zero memsz");
    let i_zero = ir_image::elf::Executable::load(&zero_memsz, None).err().expect("image zero memsz");
    assert!(a_zero.contains("size") && i_zero.contains("size"), "{a_zero:?} vs {i_zero:?}");

    // Pure BSS PT_LOAD with p_offset past EOF is accepted consistently without backing.
    let bss_eof = synthetic_elf(
        ET_EXEC,
        EM_X86_64,
        &[(PT_LOAD, PF_R | PF_X, 0x10_0000, 0x401000, 0, 0x100)],
        &[],
    );
    let a_bss = ir_analysis::elf::layout(&bss_eof, 0).expect("analysis pure BSS past EOF");
    let i_bss = ir_image::elf::Executable::load(&bss_eof, None).expect("image pure BSS past EOF");
    assert!(a_bss.loads[0].geometry.is_bss_only());
    assert_eq!(a_bss.loads[0].geometry.executable_backing_span(), None);
    assert_eq!(i_bss.file_offset_of(arch_common::StaticVa(0x401000)), None);
    assert!(i_bss.mappings().is_empty());
    assert_eq!(i_bss.code_end(0x401000), None);

    // Empty load table (zero PT_LOAD and only zero-memsz PT_LOAD).
    let no_load = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_GNU_RELRO, PF_R, 0x100, 0x401000, 0, 0)], &[]);
    assert_both_err("no PT_LOAD", &no_load, 0, None, "no non-empty PT_LOAD", "no non-empty PT_LOAD");
    let only_empty_load = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_LOAD, PF_R, 0x100, 0x401000, 0, 0)], &[]);
    assert_both_err("only empty PT_LOAD", &only_empty_load, 0, None, "no non-empty PT_LOAD", "no non-empty PT_LOAD");

    // Arithmetic overflow & canonical-hole crossing.
    let off_overflow = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_LOAD, PF_R, u64::MAX, 0x401000, 4, 4)], &[]);
    assert_both_err("file offset overflow", &off_overflow, 0, None, "overflow", "overflow");
    let va_wrap = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_LOAD, PF_R, 0x100, u64::MAX - 15, 0x10, 0x10)], &[]);
    assert_both_err("va wrap u64::MAX", &va_wrap, 0, None, "overflow", "overflow");
    let hole = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_LOAD, PF_R, 0x100, 0x0000_7fff_ffff_fff0, 0x20, 0x20)], &[]);
    assert_both_err("canonical hole crossing", &hole, 0, None, "gap", "gap");

    // Overlapping PT_LOAD.
    let overlap = synthetic_elf(
        ET_EXEC,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R | PF_X, 0x100, 0x401000, 0x20, 0x40),
            (PT_LOAD, PF_R | PF_W, 0x180, 0x401030, 0x20, 0x20),
        ],
        &[],
    );
    assert_both_err("overlapping PT_LOAD", &overlap, 0, None, "overlap", "overlap");

    // > 4096 PT_LOAD segments.
    let too_many_segs: Vec<_> = (0..=MAX_LOAD_SEGMENTS)
        .map(|i| (PT_LOAD, PF_R, 0, 0x40_0000 + (i as u64) * 0x1000, 0, 0x10))
        .collect();
    let too_many = synthetic_elf(ET_EXEC, EM_X86_64, &too_many_segs, &[]);
    assert_both_err(">4096 PT_LOAD", &too_many, 0, None, "4096", "4096");

    // Aggregate memsz > 1 GiB.
    let aggregate = synthetic_elf(
        ET_EXEC,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R, 0x100, 0x4000_0000, 0, 0x2000_0001),
            (PT_LOAD, PF_W, 0x100, 0x8000_0000, 0, 0x2000_0000),
        ],
        &[],
    );
    assert_both_err("aggregate > 1 GiB", &aggregate, 0, None, "aggregate", "aggregate");

    // Unaligned / non-canonical PIE base and nonzero ET_EXEC base.
    let pie = synthetic_elf(ET_DYN, EM_X86_64, &[(PT_LOAD, PF_R | PF_X, 0x100, 0x1000, 0x10, 0x10)], &[]);
    assert_both_err("unaligned PIE base", &pie, 0x5555_5555_4001, Some(0x5555_5555_4001), "canonical page", "canonical page");
    assert_both_err("non-canonical PIE base", &pie, 0x0000_8000_0000_0000, Some(0x0000_8000_0000_0000), "canonical page", "canonical page");
    let exec = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_LOAD, PF_R | PF_X, 0x100, 0x401000, 0x10, 0x10)], &[]);
    assert_both_err("nonzero ET_EXEC base", &exec, 0x1000, Some(0x1000), "load bias 0", "fixed addresses");

    // Duplicate/ambiguous PT_GNU_RELRO and PT_DYNAMIC, and canonical-hole RELRO/DYNAMIC.
    let dup_relro = synthetic_elf(
        ET_DYN,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R | PF_W, 0x100, 0x1000, 0x80, 0x80),
            (PT_GNU_RELRO, PF_R, 0x100, 0x1000, 0x20, 0x20),
            (PT_GNU_RELRO, PF_R, 0x120, 0x1020, 0x20, 0x20),
        ],
        &[],
    );
    assert_both_err("duplicate RELRO", &dup_relro, 0x5555_5555_4000, Some(0x5555_5555_4000), "duplicate", "duplicate");
    let dup_dyn = synthetic_elf(
        ET_DYN,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R | PF_W, 0x100, 0x1000, 0x80, 0x80),
            (PT_DYNAMIC, PF_R | PF_W, 0x100, 0x1000, 0x20, 0x20),
            (PT_DYNAMIC, PF_R | PF_W, 0x120, 0x1020, 0x20, 0x20),
        ],
        &[],
    );
    assert_both_err("duplicate PT_DYNAMIC", &dup_dyn, 0x5555_5555_4000, Some(0x5555_5555_4000), "duplicate", "duplicate");
    let hole_relro = synthetic_elf(
        ET_EXEC,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R, 0x100, 0x401000, 0x10, 0x10),
            (PT_GNU_RELRO, PF_R, 0, 0x0000_7fff_ffff_f000, 0, 0xffff_0000_0000_2000),
        ],
        &[],
    );
    assert_both_err("canonical-hole RELRO", &hole_relro, 0, None, "PT_GNU_RELRO", "PT_GNU_RELRO");
    assert_both_err("canonical-hole RELRO gap", &hole_relro, 0, None, "gap", "gap");
    let hole_dyn = synthetic_elf(
        ET_EXEC,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R, 0x100, 0x401000, 0x10, 0x10),
            (PT_DYNAMIC, PF_R | PF_W, 0, 0x0000_7fff_ffff_f000, 0, 0xffff_0000_0000_2000),
        ],
        &[],
    );
    assert_both_err("canonical-hole PT_DYNAMIC", &hole_dyn, 0, None, "PT_DYNAMIC", "PT_DYNAMIC");
    assert_both_err("canonical-hole PT_DYNAMIC gap", &hole_dyn, 0, None, "gap", "gap");

    // PN_XNUM missing section header, truncated carrier table, invalid e_shstrndx/SHN_XINDEX,
    // or truncated .shstrtab fail in both; conforming passes.
    let mut xnum = synthetic_elf(ET_EXEC, EM_X86_64, &[(PT_LOAD, PF_R | PF_X, 0x100, 0x401000, 0x10, 0x10)], &[]);
    xnum[56..58].copy_from_slice(&PN_XNUM.to_le_bytes());
    assert_both_err("PN_XNUM missing sh0", &xnum, 0, None, "PN_XNUM", "Missing ELF section headers");
    let shoff = xnum.len();
    xnum.resize(shoff + 136, 0);
    xnum[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    xnum[58..60].copy_from_slice(&64u16.to_le_bytes());
    xnum[60..62].copy_from_slice(&2u16.to_le_bytes()); // sh0 + .shstrtab
    xnum[62..64].copy_from_slice(&1u16.to_le_bytes()); // e_shstrndx = 1
    xnum[shoff + 44..shoff + 48].copy_from_slice(&1u32.to_le_bytes()); // sh0.sh_info = 1 phdr
    let sh1 = shoff + 64;
    xnum[sh1 + 4..sh1 + 8].copy_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
    xnum[sh1 + 24..sh1 + 32].copy_from_slice(&((shoff + 128) as u64).to_le_bytes());
    xnum[sh1 + 32..sh1 + 40].copy_from_slice(&1u64.to_le_bytes());
    let a_xnum = ir_analysis::elf::layout(&xnum, 0).expect("analysis PN_XNUM");
    let i_xnum = ir_image::elf::Executable::load(&xnum, None).expect("image PN_XNUM");
    assert_eq!(i_xnum.image(), (a_xnum.image_start, a_xnum.image_end));

    let mut trunc_shnum = xnum.clone();
    trunc_shnum.truncate(shoff + 64);
    assert_both_err("PN_XNUM truncated e_shnum", &trunc_shnum, 0, None, "truncated", "Invalid ELF section header");
    let mut trunc_ext = trunc_shnum.clone();
    trunc_ext[60..62].copy_from_slice(&0u16.to_le_bytes());
    trunc_ext[shoff + 32..shoff + 40].copy_from_slice(&2u64.to_le_bytes());
    assert_both_err("PN_XNUM truncated sh0.sh_size", &trunc_ext, 0, None, "truncated", "Invalid ELF section header");

    let mut zero_shstr = trunc_shnum.clone();
    zero_shstr[60..62].copy_from_slice(&1u16.to_le_bytes());
    zero_shstr[62..64].copy_from_slice(&0u16.to_le_bytes());
    assert_both_err("PN_XNUM e_shstrndx == 0", &zero_shstr, 0, None, "e_shstrndx", "e_shstrndx");
    let mut oob_shstr = xnum.clone();
    oob_shstr[62..64].copy_from_slice(&2u16.to_le_bytes());
    assert_both_err("PN_XNUM e_shstrndx >= shnum", &oob_shstr, 0, None, "e_shstrndx", "e_shstrndx");
    let mut xindex_oob = xnum.clone();
    xindex_oob[62..64].copy_from_slice(&0xffffu16.to_le_bytes());
    xindex_oob[shoff + 40..shoff + 44].copy_from_slice(&2u32.to_le_bytes());
    assert_both_err("PN_XNUM SHN_XINDEX out of range", &xindex_oob, 0, None, "e_shstrndx", "e_shstrndx");
    let mut trunc_shstrtab = xnum.clone();
    trunc_shstrtab[sh1 + 32..sh1 + 40].copy_from_slice(&64u64.to_le_bytes());
    assert_both_err("PN_XNUM truncated shstrtab", &trunc_shstrtab, 0, None, "shstrtab", "shstrtab");

    // SHF_ALLOC sections crossing into the canonical gap (SHF_WRITE and .got.plt)
    // must be rejected rather than silently dropping loader exclusions.
    for (sec_name, sh_flags) in [
        (&b".data\0"[..], 0x3u64),    // SHF_WRITE | SHF_ALLOC
        (&b".got.plt\0"[..], 0x2u64), // SHF_ALLOC (no SHF_WRITE)
    ] {
        let mut sh_elf = synthetic_elf(
            ET_EXEC,
            EM_X86_64,
            &[(PT_LOAD, PF_R, 0x100, 0x0000_7fff_ffff_f000, 0x1000, 0x1000)],
            &[],
        );
        sh_elf.resize(0x1400, 0);
        let mut shstr = vec![0u8];
        shstr.extend_from_slice(sec_name);
        let shstr_off = 0x1100usize;
        sh_elf[shstr_off..shstr_off + shstr.len()].copy_from_slice(&shstr);
        let shstr_tab = b".shstrtab\0";
        let shstr_name_off = shstr.len() as u32;
        sh_elf[shstr_off + shstr.len()..shstr_off + shstr.len() + shstr_tab.len()].copy_from_slice(shstr_tab);
        shstr.extend_from_slice(shstr_tab);

        let sh_table = 0x1200usize;
        sh_elf[40..48].copy_from_slice(&(sh_table as u64).to_le_bytes());
        sh_elf[58..60].copy_from_slice(&64u16.to_le_bytes());
        sh_elf[60..62].copy_from_slice(&3u16.to_le_bytes());
        sh_elf[62..64].copy_from_slice(&2u16.to_le_bytes());

        // Section 1: overlaps mapped [0x7ffffffff000, 0x800000000000) and crosses into canonical gap.
        let s1 = sh_table + 64;
        sh_elf[s1..s1 + 4].copy_from_slice(&1u32.to_le_bytes());
        sh_elf[s1 + 4..s1 + 8].copy_from_slice(&1u32.to_le_bytes()); // SHT_PROGBITS
        sh_elf[s1 + 8..s1 + 16].copy_from_slice(&sh_flags.to_le_bytes());
        sh_elf[s1 + 16..s1 + 24].copy_from_slice(&0x0000_7fff_ffff_fff0u64.to_le_bytes());
        sh_elf[s1 + 24..s1 + 32].copy_from_slice(&0x100u64.to_le_bytes());
        sh_elf[s1 + 32..s1 + 40].copy_from_slice(&0x20u64.to_le_bytes());

        // Section 2: .shstrtab
        let s2 = sh_table + 128;
        sh_elf[s2..s2 + 4].copy_from_slice(&shstr_name_off.to_le_bytes());
        sh_elf[s2 + 4..s2 + 8].copy_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
        sh_elf[s2 + 24..s2 + 32].copy_from_slice(&(shstr_off as u64).to_le_bytes());
        sh_elf[s2 + 32..s2 + 40].copy_from_slice(&(shstr.len() as u64).to_le_bytes());

        let err = ir_image::elf::Executable::load(&sh_elf, None)
            .err()
            .expect("canonical-gap SHF_ALLOC section must be rejected");
        assert!(err.contains("SHF_ALLOC section"), "unexpected error: {err}");
    }

    // Zero-memsz RELRO ignored consistently; sub-page RELRO keeps declared_relro only.
    let relro_sub = synthetic_elf(
        ET_DYN,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R | PF_W, 0x100, 0x1000, 0x80, 0x80),
            (PT_GNU_RELRO, PF_R, 0, 0x0000_8000_0000_0000, 0, 0),
            (PT_GNU_RELRO, PF_R, 0x100, 0x1020, 0x40, 0x40),
        ],
        &[],
    );
    let a_sub = ir_analysis::elf::layout(&relro_sub, 0x5555_5555_4000).expect("analysis subpage relro");
    let i_sub = ir_image::elf::Executable::load(&relro_sub, Some(0x5555_5555_4000)).expect("image subpage relro");
    assert!(a_sub.declared_relro.is_some() && a_sub.relro.is_none());
    assert_eq!(i_sub.image(), (a_sub.image_start, a_sub.image_end));

    // Unresolved PT_DYNAMIC relocation stays unverified in LoadedExecutable.
    let mut dyn_elf = synthetic_elf(
        ET_DYN,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R | PF_W, 0x1000, 0x1000, 0x200, 0x200),
            (PT_DYNAMIC, PF_R | PF_W, 0x1000, 0x1000, 0x80, 0x80),
        ],
        &[],
    );
    dyn_elf.resize(0x1200, 0);
    let base = 0x5555_5555_4000u64;
    let put_u64 = |buf: &mut [u8], at: usize, val: u64| buf[at..at + 8].copy_from_slice(&val.to_le_bytes());
    put_u64(&mut dyn_elf, 0x1000, 7); // DT_RELA
    put_u64(&mut dyn_elf, 0x1008, 0x1100);
    put_u64(&mut dyn_elf, 0x1010, 8); // DT_RELASZ
    put_u64(&mut dyn_elf, 0x1018, 24);
    put_u64(&mut dyn_elf, 0x1020, 9); // DT_RELAENT
    put_u64(&mut dyn_elf, 0x1028, 24);
    put_u64(&mut dyn_elf, 0x1100, 0x1180); // r_offset
    put_u64(&mut dyn_elf, 0x1108, 37); // R_X86_64_IRELATIVE (unresolved)
    put_u64(&mut dyn_elf, 0x1110, 0x1000);
    let loaded = ir_image::elf::Executable::load(&dyn_elf, Some(base)).expect("dyn elf loads");
    assert!(loaded.overlaps_unverified_bytes(base + 0x1180, 8));
    assert!(!loaded.immutable_bytes(base + 0x1180, 8));
}
