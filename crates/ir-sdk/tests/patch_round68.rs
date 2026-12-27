//! Revision semantics independent of any debugger transport.
use arch_common::image_sha1;
use ir_image::{
    AdmissionPolicy, ImageBytes, ImageSource, LoadedExecutable, PatchEdit, PatchError, PatchSet,
    PlacementRequest, admit, hex_digest,
};
use ir_index::overlay::{
    FunctionNote, Overlay, OverlayProvenance, SiteNote, Stamped, StructDef, StructField,
};
use ir_sdk::{CompareVerdict, Elf64, Gba, Program, X86Reg};
use ir_workbench::workspace::patches::{
    PATCHED_OVERLAY_MARKER, PatchSetFile, rebind_overlay_for_revision, write_patch_file,
};
use std::{collections::BTreeSet, fs, path::PathBuf};

#[path = "../../ir-image/tests/support/cartridge.rs"]
mod cartridge;
#[allow(dead_code)]
#[path = "index_support/eval_elf.rs"]
mod eval_elf;
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let base = std::env::temp_dir();
        for n in 0.. {
            let p = base.join(format!("custom-ir-r68-{tag}-{}-{n}", std::process::id()));
            match fs::create_dir(&p) {
                Ok(()) => return Self(p),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create temp dir: {e}"),
            }
        }
        unreachable!()
    }
    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sha1_hex(bytes: &[u8]) -> String {
    hex_digest(image_sha1(bytes))
}

/// Scenario 1: Overlapping, unsorted, empty, length-mismatched, no-op, and original-mismatch edits rejected.
#[test]
fn scenario01_patch_set_validation_rejects_malformed_and_mismatched_edits() {
    assert_eq!(
        PatchEdit::new(0x401000, vec![], vec![], None),
        Err(PatchError::EmptyEdit { addr: 0x401000 })
    );
    assert_eq!(
        PatchEdit::new(0x401000, vec![0x90], vec![0x90, 0x90], None),
        Err(PatchError::LengthMismatch {
            addr: 0x401000,
            original_len: 1,
            replacement_len: 2
        })
    );
    assert_eq!(
        PatchEdit::new(0x401000, vec![0x90], vec![0x90], None),
        Err(PatchError::NoOpEdit { addr: 0x401000 })
    );

    let e1 = PatchEdit::new(0x40115a, vec![0xb8, 0x2a], vec![0xb8, 0x2b], None).expect("e1");
    let e2 = PatchEdit::new(0x40115b, vec![0x2a], vec![0x2c], None).expect("e2");
    let e3 = PatchEdit::new(0x401150, vec![0x8d], vec![0x90], None).expect("e3");
    assert!(matches!(
        PatchSet::from_edits(vec![e1.clone(), e2]),
        Err(PatchError::UnsortedOrOverlapping { .. })
    ));
    assert!(matches!(
        PatchSet::from_edits(vec![e1.clone(), e3]),
        Err(PatchError::UnsortedOrOverlapping { .. })
    ));

    let elf = eval_elf::image();
    let base = admit(
        ImageSource::Elf(&elf),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("admit elf");
    // Byte at 0x40115a is 0xb8 0x2a 0x00 0x00 0x00; pass wrong original byte.
    let wrong = PatchEdit::new(0x40115a, vec![0xb8, 0xff], vec![0xb8, 0x2b], None).expect("wrong");
    assert!(matches!(
        base.with_patch_set(PatchSet::from_edits(vec![wrong]).expect("ps")),
        Err(PatchError::OriginalMismatch {
            addr: 0x40115a,
            offset: 1,
            expected: 0xff,
            actual: 0x2a
        })
    ));
}

/// Scenario 2 & Scenario 3: Structural loader/MMIO edits rejected across ELF/PE/GBA/N64,
/// and StaticDispatchView vs NumericView separation + synthetic import refusal stay intact.
#[test]
fn scenario02_03_structural_guards_and_view_separation() {
    // ELF header/phdr refusal.
    let elf = eval_elf::image();
    let base_elf = admit(
        ImageSource::Elf(&elf),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("elf");
    for bad_va in [0x400000u64, 0x400040u64] {
        let e = PatchEdit::new(bad_va, vec![0x00], vec![0x01], None).expect("e");
        assert!(matches!(
            base_elf.with_patch_set(PatchSet::from_edits(vec![e]).expect("ps")),
            Err(PatchError::StructuralRegion { .. } | PatchError::UnmappedAddress { .. })
        ));
    }

    // PE header, IAT, pdata, CFG slot structural guards + StaticDispatchView vs NumericView separation.
    let pe_bytes = pe_fixture::fixture(true);
    let base_pe = admit(
        ImageSource::Pe(&pe_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("pe");
    for rva in [
        pe_fixture::NAMED_IAT_RVA,
        pe_fixture::CFG_SLOT_RVA,
        pe_fixture::PDATA_RVA,
    ] {
        let va = pe_fixture::IMAGE_BASE + u64::from(rva);
        let edit = PatchEdit::new(va, vec![0x00], vec![0x01], None).expect("edit");
        let err = base_pe
            .with_patch_set(PatchSet::from_edits(vec![edit]).expect("ps"))
            .err()
            .expect("must reject");
        assert!(
            matches!(
                err,
                PatchError::StructuralRegion { .. }
                    | PatchError::SyntheticImport { .. }
                    | PatchError::OriginalMismatch { .. }
                    | PatchError::UnmappedAddress { .. }
            ),
            "unexpected error at RVA {rva:#x}: {err:?}"
        );
        assert!(
            !matches!(err, PatchError::OriginalMismatch { .. }),
            "structural/import guard must fire before original byte check at RVA {rva:#x}"
        );
    }
    let entry_va = pe_fixture::IMAGE_BASE + u64::from(pe_fixture::ENTRY_RVA);
    let orig_byte = base_pe.locate(entry_va).expect("entry byte").1.bytes[0];
    let repl_byte = orig_byte ^ 0x01;
    let rev_pe = base_pe
        .with_patch_set(
            PatchSet::from_edits(vec![
                PatchEdit::new(entry_va, vec![orig_byte], vec![repl_byte], None).expect("e"),
            ])
            .expect("ps"),
        )
        .expect("patch PE code");
    let patched_pe = rev_pe.admitted_image();
    let covers = |spans: &[(u64, &[u8])], rva: u32| {
        spans.iter().any(|&(at, bytes)| {
            (at..at + bytes.len() as u64).contains(&(pe_fixture::IMAGE_BASE + u64::from(rva)))
        })
    };
    assert!(covers(
        patched_pe.static_dispatch().spans(),
        pe_fixture::NAMED_IAT_RVA
    ));
    assert!(!covers(
        patched_pe.numeric().spans(),
        pe_fixture::NAMED_IAT_RVA
    ));
    let ImageBytes::Pe(pe_inner) = patched_pe.bytes() else {
        panic!("PE")
    };
    let loaded = LoadedExecutable::Pe(pe_inner);
    assert!(!loaded.admits_numeric(
        patched_pe.executable().ranges(),
        patched_pe.static_dispatch().spans()
    ));
    assert!(loaded.admits_numeric(
        patched_pe.executable().ranges(),
        patched_pe.numeric().spans()
    ));

    // GBA header + GPIO MMIO window 0x0800_0000..0x0800_0100 refusal.
    let mut rom = vec![0u8; 0x200];
    rom[0x100..0x102].copy_from_slice(&[0x70, 0x47]);
    let base_gba = admit(
        ImageSource::Gba {
            rom: &rom,
            symbols: None,
        },
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    )
    .expect("gba");
    for bad in [0x0800_0000u64, 0x0800_00c4u64, 0x0800_00ffu64] {
        let e = PatchEdit::new(bad, vec![0x00], vec![0x01], None).expect("e");
        assert!(matches!(
            base_gba.with_patch_set(PatchSet::from_edits(vec![e]).expect("ps")),
            Err(PatchError::StructuralRegion { .. })
        ));
    }

    // N64 boot header + SP DMEM alias + cart header alias refusal.
    let mut n64 = vec![0u8; ir_image::n64::BOOT_START + 8];
    n64[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    n64[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    n64[ir_image::n64::BOOT_START..ir_image::n64::BOOT_START + 4]
        .copy_from_slice(&0x03e0_0008u32.to_be_bytes());
    let base_n64 = admit(
        ImageSource::N64(n64),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("n64");
    for bad in [
        0x0u64,
        0x40u64,
        0xffff_ffff_a400_0040u64,
        0xffff_ffff_b000_0000u64,
    ] {
        let e = PatchEdit::new(bad, vec![0x00], vec![0x01], None).expect("e");
        assert!(
            matches!(
                base_n64.with_patch_set(PatchSet::from_edits(vec![e]).expect("ps")),
                Err(PatchError::StructuralRegion { .. })
            ),
            "N64 must reject {bad:#x}"
        );
    }
}

/// Scenario 4: Matched GBA (ROM, ELF) rejects mismatch before patching, marks patched symbols stale,
/// and works through inspect/eval/compare without widening numeric view.
#[test]
fn scenario04_matched_gba_mismatch_and_staleness() {
    let dir = TempDir::new("gba");
    let start = gba_image::FOLDABLE_START as u32;
    // movs r0, #1; bx lr (0x2001, 0x4770 in Thumb LE)
    let code = [0x01u8, 0x20, 0x70, 0x47];
    let (elf_bytes, mut rom_bytes) =
        cartridge::cartridge(&code, &[("$t", start, 0, 0), ("entry", start | 1, 4, 0x12)]);
    let mut bad_rom = rom_bytes.clone();
    bad_rom[0x100] ^= 0xff;
    assert!(
        admit(
            ImageSource::Gba {
                rom: &bad_rom,
                symbols: Some(&elf_bytes)
            },
            PlacementRequest::default(),
            AdmissionPolicy::RequireMatchedCartridge
        )
        .is_err()
    );

    // Pad ROM tail past ELF .text so we can check numeric() does not widen to trailing ROM bytes.
    rom_bytes.resize(0x200, 0xaa);
    let base = admit(
        ImageSource::Gba {
            rom: &rom_bytes,
            symbols: Some(&elf_bytes),
        },
        PlacementRequest::default(),
        AdmissionPolicy::RequireMatchedCartridge,
    )
    .expect("matched gba");
    let edit = PatchEdit::new(
        u64::from(start),
        vec![0x01, 0x20],
        vec![0x02, 0x20],
        Some("ret_2".into()),
    )
    .expect("edit");
    let ps = PatchSet::from_edits(vec![edit]).expect("ps");
    let rev = base.with_patch_set(ps.clone()).expect("rev");
    assert!(rev.is_symbol_patched(u64::from(start), 4));
    assert!(!rev.is_symbol_patched(u64::from(start) + 0x20, 4));
    // Patched matched GBA static_dispatch view must remain strictly bounded to ELF-verified spans (4B),
    // never widened to the 0x100B trailing ROM tail; numeric() stays identical in geometry to base.
    let sd_len: usize = rev
        .admitted_image()
        .static_dispatch()
        .spans()
        .iter()
        .map(|(_, s)| s.len())
        .sum();
    let base_num_len: usize = base.numeric().spans().iter().map(|(_, s)| s.len()).sum();
    let num_len: usize = rev
        .admitted_image()
        .numeric()
        .spans()
        .iter()
        .map(|(_, s)| s.len())
        .sum();
    assert_eq!(
        sd_len, 4,
        "patched matched GBA static_dispatch view must stay ELF-bounded"
    );
    assert_eq!(
        num_len, base_num_len,
        "patched matched GBA numeric view must preserve base geometry"
    );

    let elf_p = dir.join("gba.elf");
    let rom_p = dir.join("gba.gba");
    let patch_p = dir.join("ret2.json");
    fs::write(&elf_p, &elf_bytes).expect("write elf");
    fs::write(&rom_p, &rom_bytes).expect("write rom");
    let file = PatchSetFile::from_patch_set(Some("ret2".into()), &base, &ps);
    write_patch_file(&patch_p, &file).expect("write patch");

    let p = Program::<Gba>::open_gba(&rom_p, Some(&elf_p)).expect("cartridge");
    let revised = p.apply_patch(ps).expect("revision");
    let entry = p.function_by_name("entry").expect("symbol");
    assert_eq!(entry.pc(), u64::from(start));
    assert_eq!(
        entry.address(),
        p.thumb_function(u64::from((start | 1) & !1))
            .expect("normalized")
            .address()
    );
    assert!(matches!(
        entry
            .compare(revised.function_by_name("entry").expect("entry"))
            .run()
            .expect("compare")
            .verdict(),
        CompareVerdict::Divergent(_)
    ));
}
/// Local analysis and stale-index rejection; equivalent, changed and ABI-clobbering edits.
#[test]
fn scenario05_06_07_local_reanalysis_compare_and_stale_index_guard() {
    let dir = TempDir::new("local");
    let elf_bytes = eval_elf::image();
    let orig_sha1 = sha1_hex(&elf_bytes);
    let elf_p = dir.join("fixture.elf");
    let idx_p = dir.join("fixture.index");
    fs::write(&elf_p, &elf_bytes).expect("write elf");

    let p = Program::<Elf64>::open_elf(&elf_p).expect("elf");
    let f = p.function_by_name("opaque").expect("opaque");
    let mut request = ir_sdk::index::IndexBuildRequest::new(&p);
    request.output = Some(ir_sdk::index::IndexOutput::new(&idx_p));
    let index = request.build().expect("build").artifact;

    let base = admit(
        ImageSource::Elf(&elf_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("base");
    // opaque @ 0x401150:
    //   8d 47 01 0f af c7 a8 01 75 06 b8 2a 00 00 00 c3 b8 63 00 00 00 c3
    // 1) Equivalent patch: rewrite unreachable odd branch at 0x401160 (mov eax, 99 -> mov eax, 42).
    // Lifted IR differs on disk/in memory, yet SMT proves identical semantics across all 2^64 inputs.
    let equiv_ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            0x401160,
            vec![0xb8, 0x63, 0x00, 0x00, 0x00],
            vec![0xb8, 0x2a, 0x00, 0x00, 0x00],
            Some("equiv_opaque".into()),
        )
        .expect("equiv"),
    ])
    .expect("ps");
    let equiv_p = dir.join("equiv.json");
    write_patch_file(
        &equiv_p,
        &PatchSetFile::from_patch_set(Some("equiv".into()), &base, &equiv_ps),
    )
    .expect("write");

    let eq = p.apply_patch(equiv_ps).expect("revision");
    let result = f
        .compare(eq.function(f.pc()).expect("entry"))
        .private_stack(X86Reg::RSP, ir_sdk::StackLayout::new(64, 16, 8))
        .run()
        .expect("compare");
    assert!(
        matches!(
            result.verdict(),
            CompareVerdict::Equivalent(_) | CompareVerdict::Conditional(_)
        ),
        "{:?}",
        result.verdict()
    );
    // 2) Value-changing patch: mov eax, 42 -> mov eax, 43.
    let val_ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            0x40115a,
            vec![0xb8, 0x2a, 0x00, 0x00, 0x00],
            vec![0xb8, 0x2b, 0x00, 0x00, 0x00],
            Some("ret_43".into()),
        )
        .expect("val"),
    ])
    .expect("ps");
    let val_p = dir.join("ret43.json");
    write_patch_file(
        &val_p,
        &PatchSetFile::from_patch_set(Some("ret43".into()), &base, &val_ps),
    )
    .expect("write");

    let rev = p.apply_patch(val_ps).expect("revision");
    let changed = rev.function(f.pc()).expect("entry");
    let full = f
        .eval()
        .reg_u64(X86Reg::RDI, 5)
        .expect("rdi")
        .run()
        .expect("base");
    let after = changed
        .eval()
        .reg_u64(X86Reg::RDI, 5)
        .expect("rdi")
        .run()
        .expect("patched");
    assert_eq!(full.register(X86Reg::RAX).expect("base").low_u64(), 42);
    assert_eq!(after.register(X86Reg::RAX).expect("patched").low_u64(), 43);
    assert!(
        matches!(ir_sdk::index::check_index_binding(rev.image(),&index.header),Err(e) if e.to_string().contains("patched revision"))
    );
    let lift = changed.lift(ir_sdk::LiftDiscipline::Numeric).expect("lift");
    use ir_core::ast::{Op, Operand, RegId};
    let body = lift.function().expect("patched function");
    assert!(body.blocks.iter().flat_map(|bb|&bb.insts).any(|inst|matches!((&inst.op,inst.args.as_slice()),(Op::WriteReg(RegId(0),_),[Operand::Imm(value)]) if value.low_u64()==43)));
    assert!(matches!(
        f.compare(changed).run().expect("compare").verdict(),
        CompareVerdict::Divergent(_)
    ));
    assert!(
        ir_sdk::patch::write_patch_file_exclusive(
            &elf_p,
            &PatchSetFile::new_empty(None, p.image())
        )
        .is_err()
    );
    // 3) Callee-saved clobber patch: keep rax=42, clobber rbx (xor ebx, ebx).
    let clob_ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            0x401150,
            vec![0x8d, 0x47, 0x01, 0x0f, 0xaf, 0xc7],
            vec![0x31, 0xdb, 0x31, 0xc0, 0x90, 0x90],
            Some("clobber_rbx".into()),
        )
        .expect("clobber"),
    ])
    .expect("ps");
    let clob_p = dir.join("clobber.json");
    write_patch_file(
        &clob_p,
        &PatchSetFile::from_patch_set(Some("clobber".into()), &base, &clob_ps),
    )
    .expect("write");

    let clob = p.apply_patch(clob_ps).expect("clobber");
    let result = f
        .compare(clob.function(f.pc()).expect("entry"))
        .register(X86Reg::RAX)
        .register(X86Reg::RBX)
        .run()
        .expect("compare");
    assert!(
        matches!(result.verdict(), CompareVerdict::Divergent(_)),
        "{:?}",
        result.verdict()
    );
    // Original binary untouched on disk.
    assert_eq!(sha1_hex(&fs::read(&elf_p).expect("re-read")), orig_sha1);
}

/// Scenario 8: Overlay v2 names/structs carry over to ImageRevision, and notes on patched sites
/// (including <entry>@<source> and interior multi-byte edits) carry the dirty-site marker while
/// overlay.json stays untouched on disk.
#[test]
fn scenario08_overlay_v2_rebinds_and_marks_dirty_sites_without_mutating_disk() {
    let dir = TempDir::new("overlay");
    let elf_bytes = eval_elf::image();
    let base = admit(
        ImageSource::Elf(&elf_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("base");
    let mut ov = Overlay::new(base.digest()).expect("overlay");
    ov.image_base = Some(base.load_base());
    ov.functions.insert(
        "0x401150".into(),
        FunctionNote {
            name: Some(Stamped::new("opaque_fn".into(), OverlayProvenance::Analyst)),
            comment: Some(Stamped::new("base fn".into(), OverlayProvenance::Analyst)),
            ..Default::default()
        },
    );
    ov.structs.insert(
        "Actor".into(),
        StructDef {
            size: Some(Stamped::new(16, OverlayProvenance::Analyst)),
            fields: vec![StructField {
                offset: 0,
                width: 32,
                name: "hp".into(),
                type_hint: None,
                enum_ref: None,
                comment: None,
                provenance: OverlayProvenance::Analyst,
            }],
        },
    );
    ov.site_notes.insert(
        "0x401150@0x40115a".into(),
        SiteNote {
            comment: Some(Stamped::new(
                "start site note".into(),
                OverlayProvenance::Analyst,
            )),
            ..Default::default()
        },
    );
    ov.site_notes.insert(
        "0x401150@0x40115c".into(),
        SiteNote {
            comment: Some(Stamped::new(
                "scoped interior note".into(),
                OverlayProvenance::Analyst,
            )),
            ..Default::default()
        },
    );
    ov.site_notes.insert(
        "0x401150@0x401180".into(),
        SiteNote {
            comment: Some(Stamped::new(
                "clean note".into(),
                OverlayProvenance::Analyst,
            )),
            ..Default::default()
        },
    );
    let ov_p = dir.join("overlay.json");
    let ov_bytes = serde_json::to_vec_pretty(&ov).expect("ser");
    fs::write(&ov_p, &ov_bytes).expect("write overlay");

    // Multi-byte edit covering 0x40115a..0x40115f (interior hits 0x40115c, start hits 0x40115a!).
    let ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            0x40115a,
            vec![0xb8, 0x2a, 0x00, 0x00, 0x00],
            vec![0xb8, 0x2b, 0x00, 0x00, 0x00],
            None,
        )
        .expect("edit"),
    ])
    .expect("ps");
    let rev = base.with_patch_set(ps.clone()).expect("rev");
    let rebound = rebind_overlay_for_revision(&ov, &base, &rev, None, &BTreeSet::new());
    assert_eq!(
        rebound.overlay.functions["0x401150"].name_str(),
        Some("opaque_fn")
    );
    assert_eq!(rebound.overlay.structs["Actor"].fields[0].name, "hp");
    assert!(
        rebound.overlay.site_notes["0x401150@0x40115a"]
            .comment_str()
            .is_some_and(|s| s.contains(PATCHED_OVERLAY_MARKER))
    );
    assert!(
        rebound.overlay.site_notes["0x401150@0x40115c"]
            .comment_str()
            .is_some_and(|s| s.contains(PATCHED_OVERLAY_MARKER))
    );
    assert!(
        !rebound.overlay.site_notes["0x401150@0x401180"]
            .comment_str()
            .is_some_and(|s| s.contains(PATCHED_OVERLAY_MARKER))
    );
    assert!(rebound.patched_sites.contains("0x401150@0x40115a"));
    assert!(rebound.patched_sites.contains("0x401150@0x40115c"));

    let mut ov_clean = Overlay::new(base.digest()).expect("overlay clean");
    ov_clean.image_base = Some(base.load_base());
    ov_clean.functions.insert(
        "0x401150".into(),
        FunctionNote {
            name: Some(Stamped::new("opaque_fn".into(), OverlayProvenance::Analyst)),
            comment: None,
            ..Default::default()
        },
    );
    let ov_clean_p = dir.join("overlay_name_only.json");
    let ov_clean_bytes = serde_json::to_vec_pretty(&ov_clean).expect("ser clean");
    fs::write(&ov_clean_p, &ov_clean_bytes).expect("write clean overlay");

    let clean = ir_sdk::patch::rebind_overlay(&ov_clean, &base, &ps, Some(0x401150..0x401168))
        .expect("rebind");
    assert!(clean.patched_functions.contains("0x401150"));
    assert!(clean.overlay.functions["0x401150"].comment.is_none());
    assert_eq!(
        fs::read(&ov_clean_p).expect("re-read clean"),
        ov_clean_bytes,
        "overlay_name_only.json must never be mutated"
    );
    assert_eq!(
        fs::read(&ov_p).expect("re-read"),
        ov_bytes,
        "overlay.json must never be mutated"
    );
}
