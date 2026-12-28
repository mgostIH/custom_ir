//! Round 69 Phase 69.3 — 4-format patch matrix (always-run synthetic ELF, PE,
//! GBA, N64 + env-gated real-binary checks for PE, matched Emerald, and SM64 N64).
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use arch_common::image_sha1;
use ir_image::{
    AdmissionPolicy, ImageSource, PatchEdit, PatchSet, PlacementRequest, admit, hex_digest,
};
use ir_sdk::{
    CompareVerdict, Elf64, Gba, GbaReg, MipsReg, N64, Pe64, Program, X86Reg,
    index::{IndexBuildRequest, IndexOutput, check_index_binding},
};
use ir_workbench::workspace::patches::{PatchSetFile, write_patch_file};
fn build<T: ir_sdk::Target>(base: &Program<T>, path: &Path) -> ir_index::Header {
    let mut r = IndexBuildRequest::new(base);
    r.output = Some(IndexOutput::new(path));
    r.build().expect("build").artifact.header
}
fn changed<T: ir_sdk::Target>(
    base: &Program<T>,
    path: &Path,
    h: &ir_index::Header,
) -> ir_sdk::Revision<T> {
    let revision = ir_sdk::patch::load_and_bind(path, base.image()).expect("bound");
    let revised = base
        .apply_patch(revision.patches().clone())
        .expect("typed revision");
    assert!(check_index_binding(revised.image(), h).is_err());
    assert!(check_index_binding(base.image(), h).is_ok());
    revised
}
fn assert_change<T: ir_sdk::Target>(
    entry: ir_sdk::FuncRef<'_, T, ir_sdk::Base>,
    after: ir_sdk::FuncRef<'_, T, ir_sdk::Patched>,
    expected: u64,
    reg: T::Reg,
) {
    let r = after.eval().run().expect("reanalysis");
    assert_eq!(
        r.register(reg).expect("patched register").low_u64(),
        expected
    );
    let saved = ir_sdk::callee_saved_gprs(entry.code().image().abi()).expect("saved registers");
    let expected_saved = if entry.code().image().target() == arch_common::MachineTarget::GBA {
        4
    } else {
        6
    };
    assert!(saved.into_iter().any(|r| r.0 == expected_saved));
    let cmp = entry
        .compare(after)
        .observe_callee_saved_gprs()
        .run()
        .expect("compare");
    assert!(
        matches!(cmp.verdict(), CompareVerdict::Divergent(_)),
        "{:?}",
        cmp.verdict()
    );
}

#[path = "../../ir-image/tests/support/cartridge.rs"]
mod cartridge;
#[allow(dead_code)]
#[path = "index_support/eval_elf.rs"]
mod eval_elf;
#[allow(dead_code)]
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

static NEXT: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "sdk-patch-matrix-{tag}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).expect("mkdir");
        Self(p)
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

fn file_sha1(path: &Path) -> String {
    sha1_hex(&fs::read(path).expect("read file for sha1"))
}

#[test]
fn synthetic_four_format_patch_matrix_elf_pe_gba_n64() {
    let dir = TempDir::new("synth");

    // --- 1. ELF (x86-64 SysV) ---
    let elf_bytes = eval_elf::image();
    let elf_orig_sha = sha1_hex(&elf_bytes);
    let elf_p = dir.join("m.elf");
    let elf_idx = dir.join("m.index");
    let elf_patch = dir.join("elf.json");
    fs::write(&elf_p, &elf_bytes).expect("write elf");
    let base = Program::<Elf64>::open_elf(&elf_p).expect("elf");
    let header = build(&base, &elf_idx);

    let elf_base = admit(
        ImageSource::Elf(&elf_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("admit elf");
    let elf_ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            0x40115a,
            vec![0xb8, 0x2a, 0x00, 0x00, 0x00],
            vec![0xb8, 0x2b, 0x00, 0x00, 0x00],
            Some("ret43".into()),
        )
        .expect("edit"),
    ])
    .expect("ps");
    write_patch_file(
        &elf_patch,
        &PatchSetFile::from_patch_set(Some("elf43".into()), &elf_base, &elf_ps),
    )
    .expect("write patch");

    let patched = changed(&base, &elf_patch, &header);
    let f = patched.function(0x401150).expect("opaque");
    let r = f
        .eval()
        .reg_u64(X86Reg::RDI, 0)
        .expect("rdi")
        .run()
        .expect("eval");
    assert_eq!(r.register(X86Reg::RAX).expect("rax").low_u64(), 43);
    let cmp = base
        .function(0x401150)
        .expect("opaque")
        .compare(f)
        .observe_callee_saved_gprs()
        .run()
        .expect("compare");
    assert!(matches!(cmp.verdict(), CompareVerdict::Divergent(_)));
    assert_eq!(file_sha1(&elf_p), elf_orig_sha);

    // --- 2. PE (x86-64 Win64) ---
    let mut pe = pe_fixture::PeBuilder::new(true);
    pe.entry = pe_fixture::ENTRY_RVA;
    let pe_code = vec![0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 7; ret
    pe.section(
        ".text",
        pe_fixture::ENTRY_RVA,
        0x200,
        pe_fixture::CODE,
        pe_code.clone(),
    );
    let pe_bytes = pe.build();
    let pe_orig_sha = sha1_hex(&pe_bytes);
    let pe_p = dir.join("m.exe");
    let pe_idx = dir.join("m.pe.index");
    let pe_patch = dir.join("pe.json");
    fs::write(&pe_p, &pe_bytes).expect("write pe");
    let pe_base = admit(
        ImageSource::Pe(&pe_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("admit pe");
    let pe_va = pe_base.load_base() + u64::from(pe_fixture::ENTRY_RVA);
    let base = Program::<Pe64>::open_pe(&pe_p).expect("pe");
    let header = build(&base, &pe_idx);

    let pe_ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            pe_va,
            vec![0xb8, 0x07, 0x00, 0x00, 0x00],
            vec![0xb8, 0x08, 0x00, 0x00, 0x00],
            None,
        )
        .expect("pe edit"),
    ])
    .expect("pe ps");
    write_patch_file(
        &pe_patch,
        &PatchSetFile::from_patch_set(Some("pe8".into()), &pe_base, &pe_ps),
    )
    .expect("write pe patch");

    let patched = changed(&base, &pe_patch, &header);
    assert_change(
        base.function(pe_va).expect("entry"),
        patched.function(pe_va).expect("revision"),
        8,
        X86Reg::RAX,
    );
    assert_eq!(file_sha1(&pe_p), pe_orig_sha);

    // --- 3. GBA (matched ROM + ELF) ---
    let gba_start = gba_image::FOLDABLE_START as u32;
    let gba_code = [0x01u8, 0x20, 0x70, 0x47]; // movs r0, #1; bx lr
    let (gba_elf, gba_rom) = cartridge::cartridge(
        &gba_code,
        &[("$t", gba_start, 0, 0), ("ret_one", gba_start | 1, 4, 0x12)],
    );
    let gba_rom_sha = sha1_hex(&gba_rom);
    let gba_elf_sha = sha1_hex(&gba_elf);
    let gba_rom_p = dir.join("pokeemerald.gba");
    let gba_elf_p = dir.join("pokeemerald.elf");
    let gba_idx = dir.join("gba.index");
    let gba_patch = dir.join("gba.json");
    fs::write(&gba_rom_p, &gba_rom).expect("write rom");
    fs::write(&gba_elf_p, &gba_elf).expect("write elf");
    let base = Program::<Gba>::open_gba(&gba_rom_p, Some(&gba_elf_p)).expect("gba");
    let header = build(&base, &gba_idx);

    let gba_base = admit(
        ImageSource::Gba {
            rom: &gba_rom,
            symbols: Some(&gba_elf),
        },
        PlacementRequest::default(),
        AdmissionPolicy::RequireMatchedCartridge,
    )
    .expect("admit gba");
    let gba_ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            u64::from(gba_start),
            vec![0x01, 0x20],
            vec![0x02, 0x20],
            None,
        )
        .expect("gba edit"),
    ])
    .expect("gba ps");
    write_patch_file(
        &gba_patch,
        &PatchSetFile::from_patch_set(Some("gba2".into()), &gba_base, &gba_ps),
    )
    .expect("write gba patch");

    let patched = changed(&base, &gba_patch, &header);
    assert_change(
        base.function_by_name("ret_one").expect("entry"),
        patched.function_by_name("ret_one").expect("revision"),
        2,
        GbaReg::R0,
    );
    assert_eq!(file_sha1(&gba_rom_p), gba_rom_sha);
    assert_eq!(file_sha1(&gba_elf_p), gba_elf_sha);

    // --- 4. N64 (MIPS O32 big-endian) ---
    let mut n64_bytes = vec![0u8; 0x2000];
    n64_bytes[0..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]); // .z64 big-endian header
    n64_bytes[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    // Boot code @ 0x1000 (VA 0x8000_0400): addiu $v0, $zero, 1; jr $ra; nop
    let insns: [u32; 3] = [0x2402_0001, 0x03e0_0008, 0x0000_0000];
    for (i, w) in insns.iter().enumerate() {
        n64_bytes[0x1000 + i * 4..0x1000 + i * 4 + 4].copy_from_slice(&w.to_be_bytes());
    }
    let n64_orig_sha = sha1_hex(&n64_bytes);
    let n64_p = dir.join("m.z64");
    let n64_idx = dir.join("n64.index");
    let n64_patch = dir.join("n64.json");
    fs::write(&n64_p, &n64_bytes).expect("write n64");
    let base = Program::<N64>::open_n64(&n64_p).expect("n64");
    let header = build(&base, &n64_idx);
    let n64_base = admit(
        ImageSource::N64(n64_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    )
    .expect("admit n64");
    let n64_ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            0xffff_ffff_8000_0400,
            0x2402_0001u32.to_be_bytes().to_vec(),
            0x2402_0002u32.to_be_bytes().to_vec(),
            None,
        )
        .expect("n64 edit"),
    ])
    .expect("n64 ps");
    write_patch_file(
        &n64_patch,
        &PatchSetFile::from_patch_set(Some("n64_2".into()), &n64_base, &n64_ps),
    )
    .expect("write n64 patch");

    let patched = changed(&base, &n64_patch, &header);
    let entry = 0xffff_ffff_8000_0400;
    assert_eq!(
        patched
            .fr0_function(entry)
            .expect("entry")
            .eval()
            .run()
            .expect("eval")
            .register(MipsReg::V0)
            .expect("v0")
            .low_u64(),
        2
    );
    let result = base
        .fr0_function(entry)
        .expect("base")
        .compare(patched.fr0_function(entry).expect("revision"))
        .observe_callee_saved_gprs()
        .run();
    let CompareVerdict::Divergent(diff) = result.expect("O32 comparison").into_verdict() else {
        panic!("expected an O32 counterexample");
    };
    let replay = diff.replay().expect("replayed O32 patch");
    let v0 = ir_core::ast::RegId(2);
    assert_eq!(replay.left.registers[&v0].low_u64(), 1);
    assert_eq!(replay.right.registers[&v0].low_u64(), 2);
    assert_eq!(file_sha1(&n64_p), n64_orig_sha);
}

fn read_va(base: &ir_image::AdmittedImage, raw: &[u8], va: u64, len: usize) -> Vec<u8> {
    if let ir_image::ImageBytes::N64(img) = base.bytes() {
        for m in base.mapping().file_mappings() {
            let s = m.guest.pc;
            if va >= s && va + len as u64 <= s + m.len {
                let off = (m.file_offset + (va - s)) as usize;
                return img.normalized[off..off + len].to_vec();
            }
        }
        panic!("N64 VA {va:#x} (len {len}) not in file mappings");
    }
    for m in base.mapping().file_mappings() {
        let s = m.guest.pc;
        if va >= s && va + len as u64 <= s + m.len {
            let off = (m.file_offset + (va - s)) as usize;
            return raw[off..off + len].to_vec();
        }
    }
    panic!("VA {va:#x} (len {len}) not in file mappings");
}

#[test]
fn real_binary_patch_matrix_env_gated() {
    let dir = TempDir::new("real");

    // 0. Real ELF: ir_benchmarks/bin/c_sys_easy.elf (gated on IR_BENCHMARKS_DIR).
    if let Some(bench_dir) = std::env::var_os("IR_BENCHMARKS_DIR").map(PathBuf::from) {
        let elf_p = bench_dir.join("bin").join("c_sys_easy.elf");
        assert!(
            elf_p.is_file(),
            "IR_BENCHMARKS_DIR set but missing {}",
            elf_p.display()
        );
        let before = file_sha1(&elf_p);
        let bytes = fs::read(&elf_p).expect("read c_sys_easy.elf");
        let base = admit(
            ImageSource::Elf(&bytes),
            PlacementRequest::default(),
            AdmissionPolicy::default(),
        )
        .expect("admit c_sys_easy");
        let (&addr, (sym, sz)) = base
            .symbols()
            .functions()
            .iter()
            .find(|(_, (n, _))| n == "step_global_fsm")
            .expect("step_global_fsm symbol");
        assert!(*sz >= 6, "step_global_fsm too small: {sz}");
        let orig = read_va(&base, &bytes, addr.pc, 6);
        let repl = vec![0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 42; ret
        let (repl, exp) = if orig == repl {
            (vec![0xb8, 0x2b, 0x00, 0x00, 0x00, 0xc3], "0x2b")
        } else {
            (repl, "0x2a")
        };
        let pfile = dir.join("c_sys_easy.json");
        let ps = PatchSet::from_edits(vec![
            PatchEdit::new(addr.pc, orig, repl, None).expect("elf edit"),
        ])
        .expect("elf ps");
        write_patch_file(
            &pfile,
            &PatchSetFile::from_patch_set(Some("elf_real".into()), &base, &ps),
        )
        .expect("write");
        let p = Program::<Elf64>::open_elf(&elf_p)
            .expect("elf")
            .apply_patch(ps)
            .expect("patch");
        let f = p.function_by_name(sym).expect("symbol");
        let ev = f
            .eval()
            .reg_u64(X86Reg::RDI, 0)
            .expect("rdi")
            .run()
            .expect("eval");
        assert_eq!(
            format!("{:#x}", ev.register(X86Reg::RAX).expect("rax").low_u64()),
            exp
        );
        assert_eq!(
            file_sha1(&elf_p),
            before,
            "c_sys_easy.elf must stay byte-identical"
        );
    }

    // 1. Real PE: sqlite3.dll & GeometryDash.exe (gated on CUSTOM_IR_PE_DIR).
    if let Some(pe_dir) = std::env::var_os("CUSTOM_IR_PE_DIR").map(PathBuf::from) {
        let sqlite = pe_dir.join("sqlite3.dll");
        assert!(
            sqlite.is_file(),
            "CUSTOM_IR_PE_DIR set but missing {}",
            sqlite.display()
        );
        {
            let before = file_sha1(&sqlite);
            let bytes = fs::read(&sqlite).expect("read sqlite3.dll");
            let base = admit(
                ImageSource::Pe(&bytes),
                PlacementRequest::default(),
                AdmissionPolicy::default(),
            )
            .expect("admit sqlite3");
            let (&addr, (sym, sz)) = base
                .symbols()
                .functions()
                .iter()
                .find(|(_, (n, sz))| *sz >= 6 && n == "sqlite3_libversion_number")
                .or_else(|| {
                    base.symbols()
                        .functions()
                        .iter()
                        .find(|(_, (_, sz))| *sz >= 6)
                })
                .expect("sqlite3 export");
            assert!(*sz >= 6);
            let raw_fn = read_va(&base, &bytes, addr.pc, 6);
            let pfile = dir.join("sqlite.json");
            let repl = vec![0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 42; ret
            let (repl, exp) = if raw_fn == repl {
                (vec![0xb8, 0x2b, 0x00, 0x00, 0x00, 0xc3], "0x2b")
            } else {
                (repl, "0x2a")
            };
            let ps = PatchSet::from_edits(vec![
                PatchEdit::new(addr.pc, raw_fn, repl, None).expect("edit"),
            ])
            .expect("ps");
            write_patch_file(
                &pfile,
                &PatchSetFile::from_patch_set(Some("sq".into()), &base, &ps),
            )
            .expect("write");
            let p = Program::<Pe64>::open_pe(&sqlite)
                .expect("pe")
                .apply_patch(ps)
                .expect("edit");
            let ev = p
                .function_by_name(sym)
                .expect("symbol")
                .eval()
                .run()
                .expect("eval");
            assert_eq!(
                format!("{:#x}", ev.register(X86Reg::RAX).expect("rax").low_u64()),
                exp
            );
            assert_eq!(
                file_sha1(&sqlite),
                before,
                "sqlite3.dll must stay byte-identical"
            );
        }
        let gd = pe_dir.join("GeometryDash.exe");
        assert!(
            gd.is_file(),
            "CUSTOM_IR_PE_DIR set but missing {}",
            gd.display()
        );
        {
            let before = file_sha1(&gd);
            let bytes = fs::read(&gd).expect("read gd");
            let base = admit(
                ImageSource::Pe(&bytes),
                PlacementRequest::default(),
                AdmissionPolicy::default(),
            )
            .expect("admit gd");
            let target_va = 0x1404_70d30u64;
            let orig = read_va(&base, &bytes, target_va, 1);
            let repl = if orig == [0x90] {
                vec![0xcc]
            } else {
                vec![0x90]
            };
            let pfile = dir.join("gd.json");
            let ps = PatchSet::from_edits(vec![
                PatchEdit::new(target_va, orig, repl, None).expect("gd edit"),
            ])
            .expect("gd ps");
            write_patch_file(
                &pfile,
                &PatchSetFile::from_patch_set(Some("gd".into()), &base, &ps),
            )
            .expect("write gd patch");
            let p = Program::<Pe64>::open_pe(&gd).expect("pe");
            let revised = p.apply_patch(ps).expect("revision");
            let cmp = p
                .function(target_va)
                .expect("entry")
                .compare(revised.function(target_va).expect("revised"))
                .run()
                .expect("compare");
            assert!(matches!(
                cmp.verdict(),
                CompareVerdict::Inconclusive(ir_sdk::CompareBlocker::OpenControl(_))
            ));
            assert_eq!(
                file_sha1(&gd),
                before,
                "GeometryDash.exe must stay byte-identical"
            );
        }
    }

    // 2. Real matched Emerald GBA (gated on POKEEMERALD_DIR).
    if let Some(em_dir) = std::env::var_os("POKEEMERALD_DIR").map(PathBuf::from) {
        let rom_p = em_dir.join("pokeemerald.gba");
        let elf_p = em_dir.join("pokeemerald.elf");
        assert!(
            rom_p.is_file(),
            "POKEEMERALD_DIR set but missing {}",
            rom_p.display()
        );
        assert!(
            elf_p.is_file(),
            "POKEEMERALD_DIR set but missing {}",
            elf_p.display()
        );
        {
            let rom_before = file_sha1(&rom_p);
            let elf_before = file_sha1(&elf_p);
            let rom = fs::read(&rom_p).expect("read rom");
            let elf = fs::read(&elf_p).expect("read elf");
            let base = admit(
                ImageSource::Gba {
                    rom: &rom,
                    symbols: Some(&elf),
                },
                PlacementRequest::default(),
                AdmissionPolicy::RequireMatchedCartridge,
            )
            .expect("admit emerald");
            let (&addr, (_, sz)) = base
                .symbols()
                .functions()
                .iter()
                .find(|(_, (n, _))| n == "SanitizeItemId")
                .expect("SanitizeItemId");
            assert!(*sz >= 4, "SanitizeItemId too small: {sz}");
            let orig = read_va(&base, &rom, addr.pc, 4);
            let pfile = dir.join("emerald.json");
            let ps = PatchSet::from_edits(vec![
                PatchEdit::new(addr.pc, orig, vec![0x2a, 0x20, 0x70, 0x47], None)
                    .expect("movs r0,#42; bx lr"),
            ])
            .expect("ps");
            write_patch_file(
                &pfile,
                &PatchSetFile::from_patch_set(Some("em".into()), &base, &ps),
            )
            .expect("write");
            let p = Program::<Gba>::open_gba(&rom_p, Some(&elf_p))
                .expect("gba")
                .apply_patch(ps)
                .expect("patch");
            let ev = p
                .function_by_name("SanitizeItemId")
                .expect("symbol")
                .eval()
                .run()
                .expect("eval");
            assert_eq!(ev.register(GbaReg::R0).expect("r0").low_u64(), 42);
            assert_eq!(file_sha1(&rom_p), rom_before);
            assert_eq!(file_sha1(&elf_p), elf_before);
        }
    }

    // 3. Real N64 ROM (gated on CUSTOM_IR_SM64_ROM).
    if let Some(n64_p) = std::env::var_os("CUSTOM_IR_SM64_ROM").map(PathBuf::from) {
        assert!(
            n64_p.is_file(),
            "CUSTOM_IR_SM64_ROM set but missing {}",
            n64_p.display()
        );
        let before = file_sha1(&n64_p);
        let bytes = fs::read(&n64_p).expect("read n64");
        let base = admit(
            ImageSource::N64(bytes),
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )
        .expect("admit n64");
        let entry = match base.bytes() {
            ir_image::ImageBytes::N64(img) => img.entry.pc,
            ir_image::ImageBytes::Elf(_)
            | ir_image::ImageBytes::Pe(_)
            | ir_image::ImageBytes::Gba { .. } => unreachable!(),
        };
        let orig = read_va(&base, &[], entry, 12);
        // addiu $v0, $zero, 42; jr $ra; nop
        let mut repl = Vec::with_capacity(12);
        repl.extend_from_slice(&0x2402_002au32.to_be_bytes());
        repl.extend_from_slice(&0x03e0_0008u32.to_be_bytes());
        repl.extend_from_slice(&0x0000_0000u32.to_be_bytes());
        let (repl, exp) = if orig == repl {
            let mut alt = Vec::with_capacity(12);
            alt.extend_from_slice(&0x2402_002bu32.to_be_bytes());
            alt.extend_from_slice(&0x03e0_0008u32.to_be_bytes());
            alt.extend_from_slice(&0x0000_0000u32.to_be_bytes());
            (alt, "0x2b")
        } else {
            (repl, "0x2a")
        };
        let pfile = dir.join("sm64.json");
        let ps = PatchSet::from_edits(vec![PatchEdit::new(entry, orig, repl, None).expect("edit")])
            .expect("ps");
        write_patch_file(
            &pfile,
            &PatchSetFile::from_patch_set(Some("sm64".into()), &base, &ps),
        )
        .expect("write");
        let p = Program::<N64>::open_n64(&n64_p)
            .expect("n64")
            .apply_patch(ps)
            .expect("patch");
        let ev = p
            .fr0_function(entry)
            .expect("symbol")
            .eval()
            .max_steps(8)
            .expect("budget")
            .run()
            .expect("eval");
        assert_eq!(
            format!("{:#x}", ev.register(MipsReg::V0).expect("v0").low_u64()),
            exp
        );
        assert_eq!(
            file_sha1(&n64_p),
            before,
            "SM64 ROM must stay byte-identical"
        );
    }
}
