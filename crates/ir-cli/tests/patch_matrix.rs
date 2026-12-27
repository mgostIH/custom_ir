//! Round 69 Phase 69.3 — 4-format patch matrix (always-run synthetic ELF, PE,
//! GBA, N64 + env-gated real-binary checks for PE, matched Emerald, and SM64 N64).
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};

use arch_common::image_sha1;
use ir_image::{AdmissionPolicy, ImageSource, PatchEdit, PatchSet, PlacementRequest, admit, hex_digest};
use ir_workbench::workspace::patches::{PatchSetFile, write_patch_file};
use serde_json::{Value, json};

#[allow(dead_code)]
#[path = "support/eval_elf.rs"]
mod eval_elf;
#[path = "../../ir-image/tests/support/cartridge.rs"]
mod cartridge;
#[allow(dead_code)]
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

static NEXT: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "ir-cli-patch-matrix-{tag}-{}-{}",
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

fn pstr(p: &Path) -> &str {
    p.to_str().expect("utf-8 path")
}

fn sha1_hex(bytes: &[u8]) -> String {
    hex_digest(image_sha1(bytes))
}

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(args)
        .output()
        .expect("run custom-ir")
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
    assert!(cli(&["inspect", "--elf", pstr(&elf_p), "--index-all", "--index-out", pstr(&elf_idx)]).status.success());

    let elf_base = admit(ImageSource::Elf(&elf_bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("admit elf");
    let elf_ps = PatchSet::from_edits(vec![
        PatchEdit::new(0x40115a, vec![0xb8, 0x2a, 0x00, 0x00, 0x00], vec![0xb8, 0x2b, 0x00, 0x00, 0x00], Some("ret43".into())).expect("edit"),
    ]).expect("ps");
    write_patch_file(&elf_patch, &PatchSetFile::from_patch_set(Some("elf43".into()), &elf_base, &elf_ps)).expect("write patch");

    let elf_ins = cli(&["inspect", "--elf", pstr(&elf_p), "--index", pstr(&elf_idx), "--patch", pstr(&elf_patch), "--entry", "0x401150", "--format", "pseudo"]);
    assert!(elf_ins.status.success(), "{}", String::from_utf8_lossy(&elf_ins.stderr));
    let elf_ins_txt = String::from_utf8_lossy(&elf_ins.stdout);
    assert!(elf_ins_txt.contains("Unavailable") && elf_ins_txt.contains("0x2b"), "{elf_ins_txt}");

    let elf_eval = cli(&["eval", "--elf", pstr(&elf_p), "--patch", pstr(&elf_patch), "--entry", "0x401150", "--reg", "rdi=0", "--format", "json"]);
    assert!(elf_eval.status.success(), "{}", String::from_utf8_lossy(&elf_eval.stderr));
    let elf_eval_doc: Value = serde_json::from_slice(&elf_eval.stdout).expect("json");
    assert_eq!(elf_eval_doc["final_regs"]["rax"], "0x2b", "{elf_eval_doc}");

    let elf_cmp = cli(&["compare", "--base-vs-patch", "--elf", pstr(&elf_p), "--patch", pstr(&elf_patch), "--entry", "0x401150", "--check-callee-saved", "--format", "json"]);
    assert_eq!(elf_cmp.status.code(), Some(1), "stderr={}", String::from_utf8_lossy(&elf_cmp.stderr));
    let elf_cmp_doc: Value = serde_json::from_slice(&elf_cmp.stdout).expect("cmp json");
    assert_eq!(elf_cmp_doc["verdict"], "Divergent");
    let elf_regs = elf_cmp_doc["contract"]["registers"].as_array().expect("regs");
    assert!(elf_regs.iter().any(|r| r == 0) && elf_regs.iter().any(|r| r == 3), "{elf_cmp_doc}");
    assert_eq!(file_sha1(&elf_p), elf_orig_sha);

    // --- 2. PE (x86-64 Win64) ---
    let mut pe = pe_fixture::PeBuilder::new(true);
    pe.entry = pe_fixture::ENTRY_RVA;
    let pe_code = vec![0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 7; ret
    pe.section(".text", pe_fixture::ENTRY_RVA, 0x200, pe_fixture::CODE, pe_code.clone());
    let pe_bytes = pe.build();
    let pe_orig_sha = sha1_hex(&pe_bytes);
    let pe_p = dir.join("m.exe");
    let pe_idx = dir.join("m.pe.index");
    let pe_patch = dir.join("pe.json");
    fs::write(&pe_p, &pe_bytes).expect("write pe");
    let pe_base = admit(ImageSource::Pe(&pe_bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("admit pe");
    let pe_va = pe_base.load_base() + u64::from(pe_fixture::ENTRY_RVA);
    assert!(cli(&["inspect", "--pe", pstr(&pe_p), "--index-all", "--index-out", pstr(&pe_idx)]).status.success());

    let pe_ps = PatchSet::from_edits(vec![
        PatchEdit::new(pe_va, vec![0xb8, 0x07, 0x00, 0x00, 0x00], vec![0xb8, 0x08, 0x00, 0x00, 0x00], None).expect("pe edit"),
    ]).expect("pe ps");
    write_patch_file(&pe_patch, &PatchSetFile::from_patch_set(Some("pe8".into()), &pe_base, &pe_ps)).expect("write pe patch");

    let pe_ins = cli(&["inspect", "--pe", pstr(&pe_p), "--index", pstr(&pe_idx), "--patch", pstr(&pe_patch), "--entry", &format!("{pe_va:#x}"), "--format", "pseudo"]);
    assert!(pe_ins.status.success(), "{}", String::from_utf8_lossy(&pe_ins.stderr));
    let pe_ins_txt = String::from_utf8_lossy(&pe_ins.stdout);
    assert!(pe_ins_txt.contains("Unavailable") && pe_ins_txt.contains("0x8"), "{pe_ins_txt}");

    let pe_eval = cli(&["eval", "--pe", pstr(&pe_p), "--patch", pstr(&pe_patch), "--entry", &format!("{pe_va:#x}"), "--format", "json"]);
    assert!(pe_eval.status.success(), "{}", String::from_utf8_lossy(&pe_eval.stderr));
    assert_eq!(serde_json::from_slice::<Value>(&pe_eval.stdout).expect("pe eval")["final_regs"]["rax"], "0x8");

    let pe_cmp = cli(&["compare", "--base-vs-patch", "--pe", pstr(&pe_p), "--patch", pstr(&pe_patch), "--entry", &format!("{pe_va:#x}"), "--check-callee-saved", "--format", "json"]);
    assert_eq!(pe_cmp.status.code(), Some(1), "stderr={}", String::from_utf8_lossy(&pe_cmp.stderr));
    let pe_cmp_doc: Value = serde_json::from_slice(&pe_cmp.stdout).expect("pe cmp");
    assert_eq!(pe_cmp_doc["verdict"], "Divergent");
    assert!(pe_cmp_doc["contract"]["registers"].as_array().expect("regs").iter().any(|r| r == 6), "Win64 callee-saved rsi (6) expected: {pe_cmp_doc}");
    assert_eq!(file_sha1(&pe_p), pe_orig_sha);

    // --- 3. GBA (matched ROM + ELF) ---
    let gba_start = gba_image::FOLDABLE_START as u32;
    let gba_code = [0x01u8, 0x20, 0x70, 0x47]; // movs r0, #1; bx lr
    let (gba_elf, gba_rom) = cartridge::cartridge(&gba_code, &[
        ("$t", gba_start, 0, 0),
        ("ret_one", gba_start | 1, 4, 0x12),
    ]);
    let gba_rom_sha = sha1_hex(&gba_rom);
    let gba_elf_sha = sha1_hex(&gba_elf);
    let gba_rom_p = dir.join("pokeemerald.gba");
    let gba_elf_p = dir.join("pokeemerald.elf");
    let gba_idx = dir.join("gba.index");
    let gba_patch = dir.join("gba.json");
    fs::write(&gba_rom_p, &gba_rom).expect("write rom");
    fs::write(&gba_elf_p, &gba_elf).expect("write elf");
    assert!(cli(&["inspect", "--real", pstr(&dir.0), "--index-all", "--index-out", pstr(&gba_idx)]).status.success());

    let gba_base = admit(ImageSource::Gba { rom: &gba_rom, symbols: Some(&gba_elf) }, PlacementRequest::default(), AdmissionPolicy::RequireMatchedCartridge).expect("admit gba");
    let gba_ps = PatchSet::from_edits(vec![
        PatchEdit::new(u64::from(gba_start), vec![0x01, 0x20], vec![0x02, 0x20], None).expect("gba edit"),
    ]).expect("gba ps");
    write_patch_file(&gba_patch, &PatchSetFile::from_patch_set(Some("gba2".into()), &gba_base, &gba_ps)).expect("write gba patch");

    let gba_ins = cli(&["inspect", "--real", pstr(&dir.0), "--index", pstr(&gba_idx), "--patch", pstr(&gba_patch), "--symbol", "ret_one", "--format", "pseudo"]);
    assert!(gba_ins.status.success(), "{}", String::from_utf8_lossy(&gba_ins.stderr));
    let gba_ins_txt = String::from_utf8_lossy(&gba_ins.stdout);
    assert!(gba_ins_txt.contains("Unavailable") && gba_ins_txt.contains("0x2"), "{gba_ins_txt}");

    let gba_eval = cli(&["eval", "--real", pstr(&dir.0), "--patch", pstr(&gba_patch), "--symbol", "ret_one", "--format", "json"]);
    assert!(gba_eval.status.success(), "{}", String::from_utf8_lossy(&gba_eval.stderr));
    assert_eq!(serde_json::from_slice::<Value>(&gba_eval.stdout).expect("gba eval")["final_regs"]["r0"], "0x2");

    let gba_cmp = cli(&["compare", "--base-vs-patch", "--gba-elf", pstr(&gba_elf_p), "--gba-rom", pstr(&gba_rom_p), "--patch", pstr(&gba_patch), "--symbol", "ret_one", "--check-callee-saved", "--format", "json"]);
    assert_eq!(gba_cmp.status.code(), Some(1), "stderr={}", String::from_utf8_lossy(&gba_cmp.stderr));
    let gba_cmp_doc: Value = serde_json::from_slice(&gba_cmp.stdout).expect("gba cmp");
    assert_eq!(gba_cmp_doc["verdict"], "Divergent");
    assert!(gba_cmp_doc["contract"]["registers"].as_array().expect("regs").iter().any(|r| r == 4), "AAPCS callee-saved r4 expected: {gba_cmp_doc}");
    assert_eq!(file_sha1(&gba_rom_p), gba_rom_sha);
    assert_eq!(file_sha1(&gba_elf_p), gba_elf_sha);

    // --- 4. N64 (MIPS O32 big-endian; compare cleanly refuses) ---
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
    assert!(
        cli(&["inspect", "--n64", pstr(&n64_p), "--entry", "0xffffffff80000400", "--index-all", "--index-out", pstr(&n64_idx)]).status.success(),
        "build n64 base index"
    );
    let n64_base = admit(ImageSource::N64(n64_bytes), PlacementRequest::default(), AdmissionPolicy::AllowRawCartridge).expect("admit n64");
    let n64_ps = PatchSet::from_edits(vec![
        PatchEdit::new(0xffff_ffff_8000_0400, 0x2402_0001u32.to_be_bytes().to_vec(), 0x2402_0002u32.to_be_bytes().to_vec(), None).expect("n64 edit"),
    ]).expect("n64 ps");
    write_patch_file(&n64_patch, &PatchSetFile::from_patch_set(Some("n64_2".into()), &n64_base, &n64_ps)).expect("write n64 patch");

    let n64_ins = cli(&["inspect", "--n64", pstr(&n64_p), "--index", pstr(&n64_idx), "--patch", pstr(&n64_patch), "--entry", "0xffffffff80000400", "--format", "pseudo"]);
    assert!(n64_ins.status.success(), "{}", String::from_utf8_lossy(&n64_ins.stderr));
    let n64_ins_txt = String::from_utf8_lossy(&n64_ins.stdout);
    let (n64_hdr, n64_body): (Vec<&str>, Vec<&str>) = n64_ins_txt
        .lines()
        .partition(|line| line.starts_with("# "));
    let n64_hdr_txt = n64_hdr.join("\n");
    let n64_body_txt = n64_body.join("\n");
    assert!(n64_hdr_txt.contains("Unavailable"), "stale N64 base index must be marked Unavailable: {n64_hdr_txt}");
    assert!(n64_body_txt.contains("0x2"), "expected patched constant 0x2 in pseudo body:\n{n64_body_txt}");

    let n64_eval = cli(&["eval", "--n64", pstr(&n64_p), "--patch", pstr(&n64_patch), "--entry", "0xffffffff80000400", "--format", "json"]);
    assert!(n64_eval.status.success(), "{}", String::from_utf8_lossy(&n64_eval.stderr));
    let n64_eval_doc: Value = serde_json::from_slice(&n64_eval.stdout).expect("n64 eval");
    assert_eq!(n64_eval_doc["final_regs"]["$v0"], "0x2", "{n64_eval_doc}");

    let n64_cmp = cli(&["compare", "--base-vs-patch", "--n64", pstr(&n64_p), "--patch", pstr(&n64_patch), "--entry", "0xffffffff80000400"]);
    assert!(!n64_cmp.status.success(), "compare --base-vs-patch must cleanly refuse N64");
    let n64_cmp_err = String::from_utf8_lossy(&n64_cmp.stderr);
    assert!(
        n64_cmp_err.contains("unknown option --n64"),
        "expected exact CLI rejection for --n64, got: {n64_cmp_err:?}"
    );
    // Test O32 check_callee_saved refusal directly via revisioned MCP compare.
    {
        struct KillOnDrop(std::process::Child);
        impl Drop for KillOnDrop {
            fn drop(&mut self) {
                let _ = self.0.kill();
                let _ = self.0.wait();
            }
        }
        let mut child = KillOnDrop(
            Command::new(env!("CARGO_BIN_EXE_custom-ir"))
                .args(["mcp", "--n64", pstr(&n64_p)])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .expect("spawn n64 mcp"),
        );
        let mut stdin = child.0.stdin.take().expect("stdin");
        let mut stdout = BufReader::new(child.0.stdout.take().expect("stdout"));
        let mut call = |id: u64, name: &str, args: Value, expect_err: bool| -> Value {
            let msg = json!({"jsonrpc": "2.0", "id": id, "method": "tools/call", "params": {"name": name, "arguments": args}});
            writeln!(stdin, "{msg}").expect("write");
            stdin.flush().expect("flush");
            let mut line = String::new();
            assert_ne!(stdout.read_line(&mut line).expect("read"), 0, "EOF from n64 mcp");
            let resp: Value = serde_json::from_str(&line).expect("json-rpc");
            assert_eq!(resp["result"]["isError"].as_bool(), Some(expect_err), "{name}: {resp}");
            serde_json::from_str(resp["result"]["content"][0]["text"].as_str().expect("text")).expect("payload")
        };
        let created = call(1, "patch", json!({
            "action": "create",
            "edits": [{
                "addr": "0xffffffff80000400",
                "original_hex": "24020001",
                "replacement_hex": "24020002"
            }]
        }), false);
        let rev_id = serde_json::from_str::<Value>(created["output"].as_str().expect("out"))
            .expect("rev json")["revision_id"].as_str().expect("rev id").to_owned();
        let o32_err = call(2, "compare", json!({
            "left": {"entry": "0xffffffff80000400"},
            "right": {"entry": "0xffffffff80000400"},
            "revision_id": rev_id,
            "options": {"check_callee_saved": true}
        }), true);
        let o32_msg = o32_err["output"].as_str().expect("err text");
        assert!(
            o32_msg.contains("--check-callee-saved is not supported for ABI \"o32\""),
            "expected exact O32 callee-saved refusal, got: {o32_err}"
        );
        drop(stdin);
        let _ = child.0.wait();
    }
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
        assert!(elf_p.is_file(), "IR_BENCHMARKS_DIR set but missing {}", elf_p.display());
        let before = file_sha1(&elf_p);
        let bytes = fs::read(&elf_p).expect("read c_sys_easy.elf");
        let base = admit(ImageSource::Elf(&bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("admit c_sys_easy");
        let (&addr, (sym, sz)) = base
            .symbols()
            .functions()
            .iter()
            .find(|(_, (n, _))| n == "step_global_fsm")
            .expect("step_global_fsm symbol");
        assert!(*sz >= 6, "step_global_fsm too small: {sz}");
        let orig = read_va(&base, &bytes, addr.pc, 6);
        let repl = vec![0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 42; ret
        let (repl, exp) = if orig == repl { (vec![0xb8, 0x2b, 0x00, 0x00, 0x00, 0xc3], "0x2b") } else { (repl, "0x2a") };
        let pfile = dir.join("c_sys_easy.json");
        let ps = PatchSet::from_edits(vec![
            PatchEdit::new(addr.pc, orig, repl, None).expect("elf edit"),
        ]).expect("elf ps");
        write_patch_file(&pfile, &PatchSetFile::from_patch_set(Some("elf_real".into()), &base, &ps)).expect("write");
        let ins = cli(&["inspect", "--elf", pstr(&elf_p), "--patch", pstr(&pfile), "--symbol", sym, "--format", "pseudo"]);
        assert!(ins.status.success(), "{}", String::from_utf8_lossy(&ins.stderr));
        assert!(String::from_utf8_lossy(&ins.stdout).contains(exp), "{}", String::from_utf8_lossy(&ins.stdout));
        let ev = cli(&["eval", "--elf", pstr(&elf_p), "--patch", pstr(&pfile), "--symbol", sym, "--reg", "rdi=0", "--format", "json"]);
        assert!(ev.status.success(), "{}", String::from_utf8_lossy(&ev.stderr));
        let ev_doc: Value = serde_json::from_slice(&ev.stdout).expect("elf eval json");
        assert_eq!(ev_doc["final_regs"]["rax"], exp, "{ev_doc}");
        assert_eq!(file_sha1(&elf_p), before, "c_sys_easy.elf must stay byte-identical");
    }

    // 1. Real PE: sqlite3.dll & GeometryDash.exe (gated on CUSTOM_IR_PE_DIR).
    if let Some(pe_dir) = std::env::var_os("CUSTOM_IR_PE_DIR").map(PathBuf::from) {
        let sqlite = pe_dir.join("sqlite3.dll");
        assert!(sqlite.is_file(), "CUSTOM_IR_PE_DIR set but missing {}", sqlite.display());
        {
            let before = file_sha1(&sqlite);
            let bytes = fs::read(&sqlite).expect("read sqlite3.dll");
            let base = admit(ImageSource::Pe(&bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("admit sqlite3");
            let (&addr, (sym, sz)) = base
                .symbols()
                .functions()
                .iter()
                .find(|(_, (n, sz))| *sz >= 6 && n == "sqlite3_libversion_number")
                .or_else(|| base.symbols().functions().iter().find(|(_, (_, sz))| *sz >= 6))
                .expect("sqlite3 export");
            assert!(*sz >= 6);
            let raw_fn = read_va(&base, &bytes, addr.pc, 6);
            let pfile = dir.join("sqlite.json");
            let repl = vec![0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 42; ret
            let (repl, exp) = if raw_fn == repl { (vec![0xb8, 0x2b, 0x00, 0x00, 0x00, 0xc3], "0x2b") } else { (repl, "0x2a") };
            let ps = PatchSet::from_edits(vec![
                PatchEdit::new(addr.pc, raw_fn, repl, None).expect("edit"),
            ]).expect("ps");
            write_patch_file(&pfile, &PatchSetFile::from_patch_set(Some("sq".into()), &base, &ps)).expect("write");
            let ins = cli(&["inspect", "--pe", pstr(&sqlite), "--patch", pstr(&pfile), "--symbol", sym, "--format", "pseudo"]);
            assert!(ins.status.success(), "{}", String::from_utf8_lossy(&ins.stderr));
            assert!(String::from_utf8_lossy(&ins.stdout).contains(exp), "{}", String::from_utf8_lossy(&ins.stdout));
            let ev = cli(&["eval", "--pe", pstr(&sqlite), "--patch", pstr(&pfile), "--symbol", sym, "--format", "json"]);
            assert!(ev.status.success(), "{}", String::from_utf8_lossy(&ev.stderr));
            let ev_doc: Value = serde_json::from_slice(&ev.stdout).expect("sqlite eval json");
            assert_eq!(ev_doc["final_regs"]["rax"], exp, "{ev_doc}");
            assert_eq!(file_sha1(&sqlite), before, "sqlite3.dll must stay byte-identical");
        }
        let gd = pe_dir.join("GeometryDash.exe");
        assert!(gd.is_file(), "CUSTOM_IR_PE_DIR set but missing {}", gd.display());
        {
            let before = file_sha1(&gd);
            let bytes = fs::read(&gd).expect("read gd");
            let base = admit(ImageSource::Pe(&bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("admit gd");
            let target_va = 0x1404_70d30u64;
            let orig = read_va(&base, &bytes, target_va, 1);
            let repl = if orig == [0x90] { vec![0xcc] } else { vec![0x90] };
            let pfile = dir.join("gd.json");
            let ps = PatchSet::from_edits(vec![
                PatchEdit::new(target_va, orig, repl, None).expect("gd edit"),
            ]).expect("gd ps");
            write_patch_file(&pfile, &PatchSetFile::from_patch_set(Some("gd".into()), &base, &ps)).expect("write gd patch");
            let cmp = cli(&["compare", "--base-vs-patch", "--pe", pstr(&gd), "--patch", pstr(&pfile), "--entry", "0x140470d30", "--format", "json"]);
            assert_eq!(cmp.status.code(), Some(2), "GD open CFG must honestly return UNKNOWN (exit 2): stderr={} stdout={}", String::from_utf8_lossy(&cmp.stderr), String::from_utf8_lossy(&cmp.stdout));
            let doc: Value = serde_json::from_slice(&cmp.stdout).expect("gd cmp json");
            assert_eq!(doc["verdict"], "Unknown", "{doc}");
            assert_eq!(doc["blocker"]["kind"], "open_cfg", "{doc}");
            assert_eq!(file_sha1(&gd), before, "GeometryDash.exe must stay byte-identical");
        }
    }

    // 2. Real matched Emerald GBA (gated on POKEEMERALD_DIR).
    if let Some(em_dir) = std::env::var_os("POKEEMERALD_DIR").map(PathBuf::from) {
        let rom_p = em_dir.join("pokeemerald.gba");
        let elf_p = em_dir.join("pokeemerald.elf");
        assert!(rom_p.is_file(), "POKEEMERALD_DIR set but missing {}", rom_p.display());
        assert!(elf_p.is_file(), "POKEEMERALD_DIR set but missing {}", elf_p.display());
        {
            let rom_before = file_sha1(&rom_p);
            let elf_before = file_sha1(&elf_p);
            let rom = fs::read(&rom_p).expect("read rom");
            let elf = fs::read(&elf_p).expect("read elf");
            let base = admit(ImageSource::Gba { rom: &rom, symbols: Some(&elf) }, PlacementRequest::default(), AdmissionPolicy::RequireMatchedCartridge).expect("admit emerald");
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
                PatchEdit::new(addr.pc, orig, vec![0x2a, 0x20, 0x70, 0x47], None).expect("movs r0,#42; bx lr"),
            ]).expect("ps");
            write_patch_file(&pfile, &PatchSetFile::from_patch_set(Some("em".into()), &base, &ps)).expect("write");
            let ins = cli(&["inspect", "--real", pstr(&em_dir), "--patch", pstr(&pfile), "--symbol", "SanitizeItemId", "--format", "pseudo"]);
            assert!(ins.status.success(), "{}", String::from_utf8_lossy(&ins.stderr));
            assert!(String::from_utf8_lossy(&ins.stdout).contains("0x2a"), "{}", String::from_utf8_lossy(&ins.stdout));
            let ev = cli(&["eval", "--real", pstr(&em_dir), "--patch", pstr(&pfile), "--symbol", "SanitizeItemId", "--format", "json"]);
            assert!(ev.status.success(), "{}", String::from_utf8_lossy(&ev.stderr));
            let ev_doc: Value = serde_json::from_slice(&ev.stdout).expect("emerald eval json");
            assert_eq!(ev_doc["final_regs"]["r0"], "0x2a", "{ev_doc}");
            assert_eq!(file_sha1(&rom_p), rom_before);
            assert_eq!(file_sha1(&elf_p), elf_before);
        }
    }

    // 3. Real N64 ROM (gated on CUSTOM_IR_SM64_ROM).
    if let Some(n64_p) = std::env::var_os("CUSTOM_IR_SM64_ROM").map(PathBuf::from) {
        assert!(n64_p.is_file(), "CUSTOM_IR_SM64_ROM set but missing {}", n64_p.display());
        let before = file_sha1(&n64_p);
        let bytes = fs::read(&n64_p).expect("read n64");
        let base = admit(ImageSource::N64(bytes), PlacementRequest::default(), AdmissionPolicy::AllowRawCartridge).expect("admit n64");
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
        let ps = PatchSet::from_edits(vec![
            PatchEdit::new(entry, orig, repl, None).expect("edit"),
        ]).expect("ps");
        write_patch_file(&pfile, &PatchSetFile::from_patch_set(Some("sm64".into()), &base, &ps)).expect("write");
        let ins = cli(&["inspect", "--n64", pstr(&n64_p), "--patch", pstr(&pfile), "--entry", &format!("{entry:#x}"), "--format", "pseudo"]);
        assert!(ins.status.success(), "{}", String::from_utf8_lossy(&ins.stderr));
        assert!(String::from_utf8_lossy(&ins.stdout).contains(exp), "{}", String::from_utf8_lossy(&ins.stdout));
        let ev = cli(&["eval", "--n64", pstr(&n64_p), "--patch", pstr(&pfile), "--entry", &format!("{entry:#x}"), "--max-steps", "8", "--format", "json"]);
        assert!(ev.status.success(), "{}", String::from_utf8_lossy(&ev.stderr));
        let ev_doc: Value = serde_json::from_slice(&ev.stdout).expect("sm64 eval json");
        assert_eq!(ev_doc["final_regs"]["$v0"], exp, "{ev_doc}");
        assert_eq!(file_sha1(&n64_p), before, "SM64 ROM must stay byte-identical");
    }
}
