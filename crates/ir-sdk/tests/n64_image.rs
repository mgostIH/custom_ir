use arch_common::registers::mips::MIPS;
use ir_core::provenance::Address;
use ir_sdk::{EvalResult, GuestEvalSpec, MipsReg, N64, Program, eval_image_ir};
#[path = "index_support/n64.rs"]
mod boot;
use boot::*;

fn addr(pc: u64) -> Address {
    Address { pc, context: MIPS }
}

fn spec() -> GuestEvalSpec {
    GuestEvalSpec {
        entry: addr(ENTRY),
        ..Default::default()
    }
}
fn v0(r: &EvalResult) -> u64 {
    assert!(r.stop.is_returned(), "{:?}", r.stop);
    r.register(MipsReg::V0).expect("v0").low_u64()
}

#[test]
fn check_cannot_project_away_the_alignment_precondition() -> Result<(), Box<dyn std::error::Error>>
{
    let mut image = rom(HEADER_PC, BOOT + 16);
    word(&mut image, BOOT, 0x8c03_0001); // lw $v1,1($zero), result unused
    word(&mut image, BOOT + 4, ADDIU);
    word(&mut image, BOOT + 8, 0x03e0_0008); // jr $ra; nop

    let p = Program::<N64>::from_n64_bytes(image)?;
    assert!(
        matches!(p.fr0_function(ENTRY)?.check().assume_aligned_loads().bounds("bb0","$v0").run(),Err(e) if e.to_string().contains("alignment"))
    );
    Ok(())
}

#[test]
fn boot_index_and_native_delayed_call_agree_on_payload_span_and_byte_order()
-> Result<(), Box<dyn std::error::Error>> {
    let mut image = rom(HEADER_PC, BOOT + 36);
    // Save ra in t0, load the word in the call delay slot, then return
    // via t0. The leaf increments v0 before resuming at the caller's jr.
    for (i, code) in [
        0x03e0_4021,
        JAL + 1,
        0x8c82_0000,
        0x0100_0008,
        0,
        0x2442_0001,
        0x03e0_0008,
        0,
        0x1234_5678,
    ]
    .into_iter()
    .enumerate()
    {
        word(&mut image, BOOT + i * 4, code);
    }

    let p = Program::<N64>::from_n64_bytes(image)?;
    let mut request = ir_sdk::index::IndexBuildRequest::new(&p);
    request.options.n64_immutable_payload = true;
    let index = request.build()?.artifact;
    assert_eq!(
        index.header.semantic_contract.boot_rodata,
        [(ENTRY, ENTRY + 36)]
    );
    let f = p.fr0_function(ENTRY)?;
    let native = f
        .eval()
        .include_initial_data()
        .reg_u64(MipsReg::A0, ENTRY + 32)?
        .run()?;
    assert_eq!(v0(&native), 0x12345679);
    // The delay-slot load is part of the call; a bare L1 listing cannot invent its call-site metadata.
    let listing = f.lift(ir_sdk::LiftDiscipline::Numeric)?.ir_listing()?;
    assert!(
        matches!(eval_image_ir(p.image(),spec(),&listing.text,Default::default()),Err(e) if e.to_string().contains("missing call-site metadata"))
    );
    Ok(())
}
#[test]
fn word_abi_opaque_identity_and_delayed_tail_replay() -> Result<(), Box<dyn std::error::Error>> {
    let mut image = rom(HEADER_PC, BOOT + 28);
    // daddu t0,s0,zero; jr ra; nop
    word(&mut image, BOOT, 0x0200_402d);
    word(&mut image, BOOT + 4, 0x03e0_0008);

    let p = Program::<N64>::from_n64_bytes(image.clone())?;
    let f = p.fr0_function(ENTRY)?;
    let native = f.eval().run()?;
    assert!(matches!(
        native.stop,
        ir_sdk::EvalStop::UnmodeledEvent { .. }
    ));
    let concrete = f.eval().reg_u64(MipsReg::S0, 0x55)?.run()?;
    assert!(concrete.stop.is_returned());
    // j 0x80004210; addiu v0,zero,0x1234; ...; jr ra; nop
    word(&mut image, BOOT, 0x0800_1084);
    word(&mut image, BOOT + 4, ADDIU);
    word(&mut image, BOOT + 16, 0x03e0_0008);
    let body = "// call-site bb0 0xffffffff80004200/ctx0
        fn @tail() -> () { entry:
        write_reg[2, bv64] 0x1234:bv64
        call 0:bv32, 0xffffffff80004210:bv64, next
        next: ret }";

    let p = Program::<N64>::from_n64_bytes(image.clone())?;
    assert_eq!(
        v0(&eval_image_ir(p.image(), spec(), body, Default::default())?),
        0x1234
    );
    assert!(
        eval_image_ir(
            p.image(),
            spec(),
            &body.replace("80004210", "80004214"),
            Default::default()
        )
        .is_err()
    );
    // The slot's alignment check owns block zero, not the transfer.
    word(&mut image, BOOT + 4, 0x8c82_0000); // lw v0,0(a0)
    let load = body.replace(
        "write_reg[2, bv64] 0x1234:bv64",
        "%addr: bv64 = read_reg[4, bv64]
        %word: bv32 = read_mem[bv32, be, align=4] %addr
        %v: bv64 = sext[bv64] %word
        write_reg[2, bv64] %v",
    );

    let p = Program::<N64>::from_n64_bytes(image.clone())?;
    let data = vec![0, 0, 0x56, 0x78];
    let native = p
        .fr0_function(ENTRY)?
        .eval()
        .buffer_bytes(MipsReg::A0, data.clone())?
        .run()?;
    assert_eq!(v0(&native), 0x5678);
    let buffers = vec![ir_sdk::EvalBufferSpec {
        reg: ir_core::ast::RegId(4),
        name: "argument".into(),
        initial_bytes: data,
        size: 4,
        uninitialized: false,
    }];
    assert_eq!(
        v0(&eval_image_ir(
            p.image(),
            GuestEvalSpec { buffers, ..spec() },
            &load,
            Default::default()
        )?),
        0x5678
    );
    word(&mut image, BOOT, 0x0000_0008);
    word(&mut image, BOOT + 4, 0);
    let p = Program::<N64>::from_n64_bytes(image)?;
    assert!(
        matches!(eval_image_ir(p.image(),spec(),body,Default::default()),Err(e) if e.to_string().contains("matching tail jump"))
    );
    Ok(())
}
#[test]
fn replay_accepts_only_the_live_exit_of_a_constant_delayed_branch()
-> Result<(), Box<dyn std::error::Error>> {
    let mut image = rom(HEADER_PC, BOOT + 24);
    // Both destinations are valid functions. Only the predicate rules one out.
    for offset in [8, 16] {
        word(&mut image, BOOT + offset, 0x03e0_0008); // jr ra
        word(&mut image, BOOT + offset + 4, 0x2402_0000 | offset as u32); // addiu v0,zero,offset
    }

    for (branch, live, dead) in [(0x1400_0003, 8, 16), (0x1000_0003, 16, 8)] {
        word(&mut image, BOOT, branch);
        let p = Program::<N64>::from_n64_bytes(image.clone())?;
        let run = |offset: u64| {
            eval_image_ir(
                p.image(),
                spec(),
                &format!(
                    "// call-site bb0 {ENTRY:#x}/ctx0\nfn @tail() -> () {{ entry: call 0:bv32, {:#x}:bv64, next\n next: ret }}",
                    ENTRY + offset
                ),
                Default::default(),
            )
        };
        assert!(matches!(run(dead),Err(e) if e.to_string().contains("matching tail jump")));
        assert_eq!(v0(&run(live)?), live);
    }
    word(&mut image, BOOT, 0x0410_0003);
    word(&mut image, BOOT + 4, 0x2402_0001);
    let p = Program::<N64>::from_n64_bytes(image)?;
    let text = format!(
        "// call-site bb0 {ENTRY:#x}/ctx0\nfn @dead() -> () {{ entry: call 0:bv32, {:#x}:bv64, next\n next: ret }}",
        ENTRY + 16
    );
    assert!(
        matches!(eval_image_ir(p.image(),spec(),&text,Default::default()),Err(e) if e.to_string().contains("infeasible machine call"))
    );
    Ok(())
}

use std::{
    error::Error,
    fs,
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};
struct Scratch(PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("n64-boot-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => return Err(error),
            }
        }
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

use ir_image::n64 as image;
use ir_index::Index;
use ir_sdk::index::n64::fixture;

#[test]
fn fixture_index_roundtrips_and_queries_without_rom() -> Result<(), Box<dyn std::error::Error>> {
    use ir_index::{BootMemory, ImagePlacement, Index};
    use ir_sdk::index::{EmbeddedFixture, IndexBuildRequest};
    let scratch = Scratch::new()?;
    let path = scratch.0.join("fixture.index");
    let profile = scratch.0.join("profile.json");
    let mut request = IndexBuildRequest::fixture(EmbeddedFixture::N64);
    let mut output = ir_sdk::index::IndexOutput::new(&path);
    output.profile = Some(profile.clone());
    request.output = Some(output);
    request.build()?;
    let first = fs::read(&path)?;
    let stats: serde_json::Value = serde_json::from_slice(&fs::read(&profile)?)?;
    assert!(stats["driver"]["decode_us"].is_u64() && stats["serialization_us"].is_u64());
    request.build()?;
    assert_eq!(first, fs::read(&path)?);
    let snapshot = Index::read(first.as_slice())?;
    assert_eq!(
        (
            snapshot.header.semantic_contract.isa.as_str(),
            snapshot.header.semantic_contract.abi.as_str()
        ),
        ("mips", "o32")
    );
    assert!(matches!(
        snapshot.header.semantic_contract.placement,
        ImagePlacement::MappedBoot {
            memory: BootMemory::ImmutableRanges { .. },
            ..
        }
    ));
    assert!(
        snapshot
            .header
            .semantic_contract
            .admission
            .readonly_sha256
            .is_some()
    );
    let mut contradictory = snapshot.clone();
    contradictory
        .header
        .semantic_contract
        .admission
        .readonly_sha256 = None;
    assert!(
        contradictory
            .write(Vec::new())
            .expect_err("missing readonly admission")
            .contains("boot memory policy disagrees")
    );
    assert_eq!(snapshot.functions.len(), 2);
    assert!(snapshot.functions.iter().all(|f| f.failure().is_none()));

    let mut session = ir_sdk::index::open_index(&path)?;
    let mut text = Vec::new();
    for (flag, s) in [
        ("--stats", None),
        ("--callers", Some("0x80001100")),
        ("--callees", Some("entry")),
        ("--who-touches", Some("0x80001200")),
        ("--global-struct", Some("0x80001200")),
        ("--top-globals", Some("2")),
    ] {
        session.query(flag, s, &mut text)?;
    }
    let out = String::from_utf8(text)?;
    assert!(out.contains("functions: 2"), "{out}");
    assert!(out.contains("entry@0xffffffff80001000/ctx0"), "{out}");
    assert!(out.contains("helper@0xffffffff80001100/ctx0"), "{out}");
    assert!(out.contains("0xffffffff80001014/ctx0"), "{out}");

    Ok(())
}
#[test]
fn immutable_boot_table_is_conditional_and_has_distinct_reuse_identity()
-> Result<(), Box<dyn Error>> {
    let scratch = Scratch::new()?;
    let root = fixture::CODE;
    let mut rom = vec![0; image::BOOT_START];
    rom[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    rom[8..12].copy_from_slice(&(root as u32).to_be_bytes());
    let words = [
        0x2c81_0002,
        0x1020_0007,
        0,
        0x0004_5080,
        0x3c01_8000,
        0x002a_0821,
        0x8c2a_103c,
        0x0140_0008,
        0,
        0x03e0_0008,
        0,
        0x03e0_0008,
        0,
        0x03e0_0008,
        0,
        (root + 44) as u32,
        (root + 52) as u32,
    ];
    rom.extend(words.into_iter().flat_map(u32::to_be_bytes));
    let path = scratch.0.join("switch.z64");
    let out = scratch.0.join("switch.index");
    fs::write(&path, rom)?;

    let build = |ro: Option<std::ops::Range<u64>>| -> Result<ir_index::Index, Box<dyn Error>> {
        let p = Program::<N64>::open_n64(&path)?;
        let mut request = ir_sdk::index::IndexBuildRequest::new(&p);
        request.options.replay = ir_sdk::index::Replay::Record;
        request.options.n64_immutable_rodata.extend(ro);
        request.output = Some(ir_sdk::index::IndexOutput::new(&out));
        Ok(request.build()?.artifact)
    };
    let mutable = build(None)?;
    let assumed = build(Some(root + 60..root + 68))?;
    assert_ne!(
        mutable.reuse.as_ref().ok_or("mutable reuse")?.fingerprint,
        assumed.reuse.as_ref().ok_or("immutable reuse")?.fingerprint
    );
    let placement = mutable.header.semantic_contract.placement;
    let numeric = |index: &Index, placement| {
        ir_index::AdmissionCapabilities::numeric(
            index,
            placement,
            false,
            ir_index::MxcsrAssumption::Checked,
            || Ok(index.header.semantic_contract.admission),
        )
        .token()
        .is_some()
    };
    assert!(numeric(&mutable, placement));
    assert!(!numeric(&mutable, ir_index::ImagePlacement::Unmapped));
    assert!(!numeric(&assumed, placement));
    assert!(mutable.header.semantic_contract.boot_rodata.is_empty());
    assert_eq!(
        assumed.header.semantic_contract.boot_rodata,
        [(root + 60, root + 68)]
    );
    let raw = &mutable.functions[0]
        .joined()
        .indirect_sites
        .as_ref()
        .ok_or("mutable jump")?[0];
    assert!(raw.targets.is_empty() && raw.evidence.boot_memory.is_none());
    let jump = &assumed.functions[0]
        .joined()
        .indirect_sites
        .as_ref()
        .ok_or("immutable jump")?[0];
    assert_eq!(
        jump.targets.iter().map(|pc| pc.1).collect::<Vec<_>>(),
        [root + 44, root + 52],
        "{jump:?}"
    );
    assert_eq!(jump.completeness, ir_index::Completeness::Corroborated);
    assert!(jump.evidence.boot_memory.is_some());
    assert!(build(Some(root + 0x3c..root + 0x48)).is_err());
    for (shift, transfer) in [
        (0x0004_50c0, 0x0140_0008),
        (0x0004_5080, 0x0140_f809),
        (0x0004_50c0, 0x0140_f809),
    ] {
        let mut rom = fs::read(&path)?;
        rom.truncate(image::BOOT_START);
        let mut data = words.to_vec();
        data[3] = shift;
        data[7] = transfer;
        if shift == 0x0004_50c0 {
            data.insert(16, 0);
        }
        data.push(0x8000_2000);
        rom.extend(data.into_iter().flat_map(u32::to_be_bytes));
        fs::write(&path, rom)?;
        let idx = build(Some(root + 0x3c..root + 0x48))?;
        let s = idx.functions[0]
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .find(|s| s.source == Some(ir_analysis::Pc(0, root + 28)))
            .ok_or("computed site")?;
        assert_eq!(s.targets.len(), 2, "{s:?}");
        assert_eq!(
            s.completeness,
            ir_index::Completeness::Corroborated,
            "{s:?}"
        );
        assert_eq!(s.evidence.load_source, Some(ir_analysis::Pc(0, root + 24)));
        assert!(s.evidence.boot_memory.is_some(), "{s:?}");
    }
    for transfer in [0x0140_0008, 0x0140_f809] {
        // Folding the load leaves an indexed expression, not an immediate.
        // The evaluator itself no longer observes a single image byte.
        let mut rom = fs::read(&path)?;
        rom.truncate(image::BOOT_START);
        let mut data = words;
        data[..9].copy_from_slice(&[
            0x3c01_8000,
            0x8c2a_103c,
            0x308b_0001,
            0x000b_58c0,
            0x014b_5021,
            transfer,
            0,
            0x03e0_0008,
            0,
        ]);
        rom.extend(data.into_iter().flat_map(u32::to_be_bytes));
        fs::write(&path, rom)?;
        let idx = build(Some(root + 0x3c..root + 0x44))?;
        let site = idx.functions[0]
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .find(|s| s.source == Some(ir_analysis::Pc(0, root + 20)))
            .ok_or("partial fold")?;
        assert_eq!(
            site.targets.iter().map(|t| t.1).collect::<Vec<_>>(),
            [root + 44, root + 52],
            "{site:?}"
        );
        assert_eq!(site.completeness, ir_index::Completeness::Corroborated);
        assert!(site.evidence.boot_memory.is_some());
    }
    // A boot word controls a diamond, not the operands of either assignment.
    // Both constants meet at the same jalr after the delay slots.
    for (flag, offset) in [(0, 60), (1, 52)] {
        let mut rom = fs::read(&path)?;
        rom.truncate(image::BOOT_START);
        let code = [
            0x3c01_8000,
            0x8c2b_1044,
            0x1160_0004,
            0,
            0x242a_1034,
            0x1000_0003,
            0,
            0x242a_103c,
            0,
            0x0140_f809,
            0,
            0x03e0_0008,
            0,
            0x03e0_0008,
            0,
            0x03e0_0008,
            0,
            flag,
        ];
        rom.extend(code.into_iter().flat_map(u32::to_be_bytes));
        fs::write(&path, rom)?;
        let idx = build(Some(root + 0x44..root + 0x48))?;
        let site = idx.functions[0]
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .find(|s| s.source == Some(ir_analysis::Pc(0, root + 36)))
            .ok_or("diamond transfer")?;
        assert_eq!(
            site.targets,
            [ir_analysis::Pc(0, root + offset)],
            "{site:?}"
        );
        assert_eq!(
            site.completeness,
            ir_index::Completeness::Corroborated,
            "{site:?}"
        );
        assert!(site.evidence.boot_memory.is_some());
    }
    for (op, dependent) in [(0x8c2a_103c, true), (0x242a_102c, false)] {
        let mut rom = fs::read(&path)?;
        rom.truncate(image::BOOT_START);
        let mut data = words;
        data[..6].copy_from_slice(&[0x3c01_8000, op, 0x0140_f809, 0, 0x03e0_0008, 0]);
        rom.extend(data.into_iter().flat_map(u32::to_be_bytes));
        fs::write(&path, rom)?;
        let idx = build(Some(root + 0x3c..root + 0x44))?;
        let s = idx.functions[0]
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .find(|s| s.source == Some(ir_analysis::Pc(0, root + 8)))
            .ok_or("folded site")?;
        assert_eq!(s.evidence.boot_memory.is_some(), dependent, "{s:?}");
        assert_eq!(
            s.completeness == ir_index::Completeness::Corroborated,
            dependent,
            "{s:?}"
        );
    }
    Ok(())
}
