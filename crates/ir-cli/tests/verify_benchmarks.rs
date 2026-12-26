#![cfg(unix)]
//! Real-binary prover, ISA dispatch-safety, callback recovery, and patch
//! verification benchmark suite. Gated on `CUSTOM_IR_BENCHMARKS_DIR`
//! (strictly required when `CUSTOM_IR_REQUIRE_LIVE=1`).
//! Zero guest source files are read; only compiled ELF binaries are inspected.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::Instant,
};

use ir_image::{AdmissionPolicy, ImageSource, PatchEdit, PatchSet, PlacementRequest};
use ir_index::{Index, PublishedSummary};
use ir_workbench::workspace::patches::{PatchSetFile, write_patch_file};
use object::{Object, ObjectSymbol};
use serde_json::Value;

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");
const DEFAULT_PIE_BASE: u64 = 0x5555_5555_4000;
static NONCE: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "ir_verify_bench_{tag}_{}_{}",
            std::process::id(),
            NONCE.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn require_live() -> bool {
    std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1")
}

fn benchmarks_dir() -> Option<PathBuf> {
    match std::env::var_os("CUSTOM_IR_BENCHMARKS_DIR") {
        Some(dir) => Some(PathBuf::from(dir)),
        None => {
            assert!(
                !require_live(),
                "CUSTOM_IR_REQUIRE_LIVE=1 requires CUSTOM_IR_BENCHMARKS_DIR to be set"
            );
            eprintln!("skipping verify_benchmarks: CUSTOM_IR_BENCHMARKS_DIR unset");
            None
        }
    }
}

fn run_json(args: &[&str]) -> (Option<i32>, Value, String, u128) {
    let start = Instant::now();
    let out = Command::new(CLI).args(args).output().expect("run custom-ir");
    let ms = start.elapsed().as_millis();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let json: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON from custom-ir {args:?}: {e}\nstdout={}\nstderr={stderr}",
            String::from_utf8_lossy(&out.stdout)
        )
    });
    (out.status.code(), json, stderr, ms)
}

fn elf_sym_addr(elf_bytes: &[u8], name: &str) -> u64 {
    object::File::parse(elf_bytes)
        .expect("parse ELF")
        .symbols()
        .find(|s| s.name() == Ok(name))
        .unwrap_or_else(|| panic!("missing symbol {name}"))
        .address()
}

fn row_at(index: &Index, pc: u64) -> Option<&PublishedSummary> {
    index.functions.iter().find(|row| row.entry.1 == pc)
}

fn callback_notes(row: &PublishedSummary) -> Vec<&str> {
    row.diagnostics()
        .iter()
        .map(String::as_str)
        .filter(|s| s.starts_with("import-callback:"))
        .collect()
}

#[test]
fn verify_medium_isa_safety_dispatchers() {
    let Some(root) = benchmarks_dir() else {
        return;
    };
    let elf = root.join("verify/bin/verify_medium.elf");
    assert!(elf.is_file(), "missing {}", elf.display());
    let elf_s = elf.to_str().expect("utf8");

    for sym in [
        "dispatch_crc32_safe",
        "dispatch_pclmul_safe",
        "dispatch_pmaddubsw_safe",
        "dispatch_avx2_safe",
    ] {
        let (rc, doc, stderr, ms) = run_json(&[
            "check", "--isa-safety", "--elf", elf_s, "--symbol", sym, "--format", "json",
        ]);
        assert_eq!(rc, Some(0), "{sym}: stderr={stderr} doc={doc}");
        assert_eq!(doc["verdict"], "safe", "{sym}: {doc}");
        assert_eq!(doc["guarded_sites"], 1, "{sym}: {doc}");
        assert_eq!(doc["reachable_guarded_sites"], 1, "{sym}: {doc}");
        assert_eq!(doc["violations"].as_array().map(Vec::len), Some(0), "{sym}: {doc}");
        eprintln!(
            "verify_medium {sym}: verdict=safe rc=0 guarded=1/1 solver_calls={} solver_ticks={} ({ms}ms)",
            doc["solver_calls"], doc["solver_ticks"]
        );
    }

    for (sym, expected_kinds) in [
        ("dispatch_avx2_missing_osxsave", vec!["missing_osxsave", "missing_xsave"]),
        ("dispatch_avx2_missing_xcr0", vec!["missing_xcr0_avx_state"]),
        ("dispatch_crc32_bypass", vec!["missing_sse4_2"]),
    ] {
        let (rc, doc, stderr, ms) = run_json(&[
            "check", "--isa-safety", "--elf", elf_s, "--symbol", sym, "--format", "json",
        ]);
        assert_eq!(rc, Some(1), "{sym}: stderr={stderr} doc={doc}");
        assert_eq!(doc["verdict"], "violation", "{sym}: {doc}");
        let violations = doc["violations"].as_array().expect("violations array");
        assert!(!violations.is_empty(), "{sym}: expected violations");
        assert!(
            violations.iter().all(|v| v["replay_verified"] == true),
            "{sym}: all violations must be replay_verified: {doc}"
        );
        let kinds: Vec<&str> = violations
            .iter()
            .filter_map(|v| v["kind"].as_str())
            .collect();
        assert_eq!(kinds, expected_kinds, "{sym}: unexpected violation kinds: {doc}");
        eprintln!(
            "verify_medium {sym}: verdict=violation rc=1 kinds={kinds:?} replay_verified=true solver_calls={} solver_ticks={} ({ms}ms)",
            doc["solver_calls"], doc["solver_ticks"]
        );
    }
}

#[test]
fn verify_easy_stripped_callbacks_and_loop_compare() {
    let Some(root) = benchmarks_dir() else {
        return;
    };
    let elf = root.join("verify/bin/verify_easy.elf");
    let stripped = root.join("verify/bin/verify_easy.stripped.elf");
    assert!(elf.is_file() && stripped.is_file(), "missing verify_easy binaries");
    let elf_s = elf.to_str().expect("utf8");
    let stripped_s = stripped.to_str().expect("utf8");
    let elf_bytes = fs::read(&elf).expect("read verify_easy.elf");
    let cmp_pc = DEFAULT_PIE_BASE + elf_sym_addr(&elf_bytes, "cmp_u32_desc");

    let tmp = TempDirGuard::new("verify_easy");
    let idx_default_path = tmp.path().join("default.index");
    let idx_cb_path = tmp.path().join("callbacks.index");

    let out_def = Command::new(CLI)
        .args(["elf", stripped_s, "--index-all", "--index-out", idx_default_path.to_str().expect("utf8")])
        .output()
        .expect("index default");
    assert!(out_def.status.success(), "{}", String::from_utf8_lossy(&out_def.stderr));

    let out_cb = Command::new(CLI)
        .args([
            "elf", stripped_s, "--index-all", "--index-import-callbacks",
            "--index-out", idx_cb_path.to_str().expect("utf8"),
        ])
        .output()
        .expect("index callbacks");
    assert!(out_cb.status.success(), "{}", String::from_utf8_lossy(&out_cb.stderr));

    let idx_def = Index::read(fs::read(&idx_default_path).expect("read default index").as_slice()).expect("parse default");
    let idx_cb = Index::read(fs::read(&idx_cb_path).expect("read cb index").as_slice()).expect("parse cb");
    assert!(!idx_def.header.contracts.iter().any(|c| c.starts_with("import-callbacks:")));
    assert!(idx_cb.header.contracts.iter().any(|c| c.starts_with("import-callbacks:")));

    if let Some(def_row) = row_at(&idx_def, cmp_pc) {
        assert!(callback_notes(def_row).is_empty(), "default mode must not emit import-callback notes");
    }
    let cb_row = row_at(&idx_cb, cmp_pc).expect("cmp_u32_desc must be present in callback index");
    assert!(cb_row.failure().is_none(), "cmp_u32_desc analysis failure: {:?}", cb_row.failure());
    let notes = callback_notes(cb_row);
    assert_eq!(notes.len(), 1, "expected qsort comparator note on cmp_u32_desc: {notes:?}");
    assert!(
        notes[0].contains("import=qsort")
            && notes[0].contains("role=qsort.comparator")
            && notes[0].contains(&format!("target={cmp_pc:#x}")),
        "unexpected callback note: {}",
        notes[0]
    );
    eprintln!("verify_easy.stripped callback note: {}", notes[0]);

    // Negative control: CRC32C 1b vs buggy-tail 2b must be refuted with a replayed counterexample.
    let (rc_bug, doc_bug, stderr_bug, ms_bug) = run_json(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "crc32c_loop_1b",
        "--right-elf", elf_s, "--right-symbol", "crc32c_loop_2b_bug_tail",
        "--canonical-inputs", "--format", "json",
    ]);
    assert_eq!(rc_bug, Some(1), "stderr={stderr_bug} doc={doc_bug}");
    assert_eq!(doc_bug["verdict"], "Divergent", "{doc_bug}");
    assert_eq!(doc_bug["counterexample_kind"], "ReplayedCounterexample", "{doc_bug}");
    eprintln!(
        "verify_easy crc32c_loop_1b vs crc32c_loop_2b_bug_tail: verdict=Divergent rc=1 cex={} ({ms_bug}ms)",
        doc_bug["counterexample_kind"]
    );

    // Honest loop-equivalence probes: never assert false equivalence; allow Equivalent or Unknown.
    for (lhs, rhs) in [
        ("sum_bytes_1b", "sum_bytes_2b"),
        ("crc32c_loop_1b", "crc32c_loop_2b"),
    ] {
        let (rc, doc, stderr, ms) = run_json(&[
            "compare",
            "--left-elf", elf_s, "--left-symbol", lhs,
            "--right-elf", elf_s, "--right-symbol", rhs,
            "--canonical-inputs", "--format", "json",
        ]);
        let verdict = doc["verdict"].as_str().unwrap_or("<missing>");
        assert!(
            matches!((verdict, rc), ("Equivalent", Some(0)) | ("Unknown", Some(2))),
            "{lhs} vs {rhs}: unexpected verdict/rc ({verdict:?}, {rc:?}) stderr={stderr} doc={doc}"
        );
        eprintln!(
            "verify_easy {lhs} vs {rhs}: verdict={verdict} rc={rc:?} blocker={} ({ms}ms)",
            doc["blocker"]
        );
    }
}

#[test]
fn verify_hard_pclmul_pmaddubsw_and_patch_callee_saved() {
    let Some(root) = benchmarks_dir() else {
        return;
    };
    let elf = root.join("verify/bin/verify_hard.elf");
    assert!(elf.is_file(), "missing {}", elf.display());
    let elf_s = elf.to_str().expect("utf8");
    let elf_bytes = fs::read(&elf).expect("read verify_hard.elf");

    // 1. PCLMULQDQ selector mismatch must be caught on xmm0 (and self-compare is Equivalent).
    let (rc_diff, doc_diff, stderr_diff, ms_diff) = run_json(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "pclmul_fold_const",
        "--right-elf", elf_s, "--right-symbol", "pclmul_fold_bug_sel",
        "--register", "xmm0", "--canonical-inputs", "--format", "json",
    ]);
    assert_eq!(rc_diff, Some(1), "stderr={stderr_diff} doc={doc_diff}");
    assert_eq!(doc_diff["verdict"], "Divergent", "{doc_diff}");
    assert_eq!(doc_diff["counterexample_kind"], "ReplayedCounterexample", "{doc_diff}");
    assert_eq!(doc_diff["first_difference"], "exit.reg32", "{doc_diff}");
    eprintln!("verify_hard pclmul_fold_const vs bug_sel: verdict=Divergent rc=1 ({ms_diff}ms)");

    let (rc_eq, doc_eq, stderr_eq, ms_eq) = run_json(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "pclmul_fold_const",
        "--right-elf", elf_s, "--right-symbol", "pclmul_fold_const",
        "--register", "xmm0", "--canonical-inputs", "--format", "json",
    ]);
    assert_eq!(rc_eq, Some(0), "stderr={stderr_eq} doc={doc_eq}");
    assert_eq!(doc_eq["verdict"], "Equivalent", "{doc_eq}");
    eprintln!("verify_hard pclmul_fold_const self: verdict=Equivalent rc=0 ({ms_eq}ms)");

    // 2. Concrete eval sanity on legacy PMADDUBSW (32767) and AVX2 VPMADDUBSW (-32768).
    let (rc_leg, doc_leg, stderr_leg, ms_leg) = run_json(&[
        "eval", "--elf", elf_s, "--symbol", "pmaddubsw_legacy",
        "--reg", "xmm0=0xffffffffffffffffffffffffffffffff",
        "--reg", "xmm1=0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f",
        "--format", "json",
    ]);
    assert_eq!(rc_leg, Some(0), "stderr={stderr_leg} doc={doc_leg}");
    assert_eq!(doc_leg["verdict"]["kind"], "Returned", "{doc_leg}");
    assert_eq!(
        doc_leg["final_regs"]["xmm0"],
        "0x7fff7fff7fff7fff7fff7fff7fff7fff",
        "{doc_leg}"
    );
    eprintln!("verify_hard pmaddubsw_legacy eval: xmm0=0x7fff..7fff rc=0 ({ms_leg}ms)");

    let (rc_avx, doc_avx, stderr_avx, ms_avx) = run_json(&[
        "eval", "--elf", elf_s, "--symbol", "vpmaddubsw_avx2",
        "--reg", "ymm0=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "--reg", "ymm1=0x8080808080808080808080808080808080808080808080808080808080808080",
        "--format", "json",
    ]);
    assert_eq!(rc_avx, Some(0), "stderr={stderr_avx} doc={doc_avx}");
    assert_eq!(doc_avx["verdict"]["kind"], "Returned", "{doc_avx}");
    assert_eq!(
        doc_avx["final_regs"]["xmm0"],
        "0x80008000800080008000800080008000",
        "{doc_avx}"
    );
    assert_eq!(
        doc_avx["final_regs"]["ymm0h"],
        "0x80008000800080008000800080008000",
        "{doc_avx}"
    );
    eprintln!("verify_hard vpmaddubsw_avx2 eval: ymm0=0x8000..8000 rc=0 ({ms_avx}ms)");

    // 3. `compare --base-vs-patch --check-callee-saved` on `patch_target_fn`.
    let base_img = ir_image::admit(
        ImageSource::Elf(&elf_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("admit verify_hard.elf");
    let fn_addr = elf_sym_addr(&elf_bytes, "patch_target_fn");
    let tmp = TempDirGuard::new("verify_hard_patch");

    // Equivalent patch: swap `mov rcx, rdx` (48 89 d1) and `xor rdi, rax` (48 31 c7) at +0x0a.
    let eq_edit = PatchEdit::new(
        fn_addr + 0x0a,
        vec![0x48, 0x89, 0xd1, 0x48, 0x31, 0xc7],
        vec![0x48, 0x31, 0xc7, 0x48, 0x89, 0xd1],
        Some("reorder-independent".into()),
    )
    .expect("eq edit");
    let eq_file = PatchSetFile::from_patch_set(
        Some("eq".into()),
        &base_img,
        &PatchSet::from_edits(vec![eq_edit]).expect("eq patchset"),
    );
    let eq_path = tmp.path().join("eq.json");
    write_patch_file(&eq_path, &eq_file).expect("write eq patch");

    // `compare --base-vs-patch` uses `--private-stack rsp:64:16:8` so the return slot
    // cannot alias the patched instruction bytes inside immutable `.text`.
    let (rc_peq, doc_peq, stderr_peq, ms_peq) = run_json(&[
        "compare", "--base-vs-patch", "--check-callee-saved", "--canonical-inputs",
        "--private-stack", "rsp:64:16:8",
        "--patch", eq_path.to_str().expect("utf8"),
        "--elf", elf_s, "--symbol", "patch_target_fn",
        "--format", "json",
    ]);
    assert_eq!(rc_peq, Some(0), "stderr={stderr_peq} doc={doc_peq}");
    assert_eq!(doc_peq["verdict"], "Equivalent", "{doc_peq}");
    eprintln!("verify_hard patch_target_fn eq reorder: verdict=Equivalent rc=0 ({ms_peq}ms)");

    // Callee-saved clobber patch at +0x35: `ret; nop...` (c3 66 2e 0f 1f) -> `lea rbx, [rbx+1]; ret` (48 8d 5b 01 c3).
    // Preserves `rax` and all flags identically while clobbering callee-saved `rbx`.
    let clob_edit = PatchEdit::new(
        fn_addr + 0x35,
        vec![0xc3, 0x66, 0x2e, 0x0f, 0x1f],
        vec![0x48, 0x8d, 0x5b, 0x01, 0xc3],
        Some("clobber-rbx".into()),
    )
    .expect("clobber edit");
    let clob_file = PatchSetFile::from_patch_set(
        Some("clobber_rbx".into()),
        &base_img,
        &PatchSet::from_edits(vec![clob_edit]).expect("clobber patchset"),
    );
    let clob_path = tmp.path().join("clobber.json");
    write_patch_file(&clob_path, &clob_file).expect("write clobber patch");

    // Without `--check-callee-saved`, `rax` is unchanged so base vs patch is Equivalent.
    let (rc_no_cc, doc_no_cc, stderr_no_cc, ms_no_cc) = run_json(&[
        "compare", "--base-vs-patch", "--canonical-inputs",
        "--private-stack", "rsp:64:16:8",
        "--patch", clob_path.to_str().expect("utf8"),
        "--elf", elf_s, "--symbol", "patch_target_fn",
        "--format", "json",
    ]);
    assert_eq!(rc_no_cc, Some(0), "stderr={stderr_no_cc} doc={doc_no_cc}");
    assert_eq!(doc_no_cc["verdict"], "Equivalent", "{doc_no_cc}");
    eprintln!("verify_hard patch_target_fn clobber-rbx (rax only): verdict=Equivalent rc=0 ({ms_no_cc}ms)");

    // With `--check-callee-saved`, `rbx` clobber MUST be refuted with a replayed counterexample.
    let (rc_cc, doc_cc, stderr_cc, ms_cc) = run_json(&[
        "compare", "--base-vs-patch", "--check-callee-saved", "--canonical-inputs",
        "--private-stack", "rsp:64:16:8",
        "--patch", clob_path.to_str().expect("utf8"),
        "--elf", elf_s, "--symbol", "patch_target_fn",
        "--format", "json",
    ]);
    assert_eq!(rc_cc, Some(1), "stderr={stderr_cc} doc={doc_cc}");
    assert_eq!(doc_cc["verdict"], "Divergent", "{doc_cc}");
    assert_eq!(doc_cc["counterexample_kind"], "ReplayedCounterexample", "{doc_cc}");
    assert_eq!(doc_cc["first_difference"], "exit.reg3", "{doc_cc}");
    eprintln!(
        "verify_hard patch_target_fn clobber-rbx (--check-callee-saved): verdict=Divergent rc=1 first_diff={} ({ms_cc}ms)",
        doc_cc["first_difference"]
    );
}

#[test]
fn existing_benchmarks_csys_callback_auth_and_x64_avx2_fma_eval() {
    let Some(root) = benchmarks_dir() else {
        return;
    };
    let csys_elf = root.join("bin/c_sys_medium.elf");
    let csys_stripped = root.join("bin/c_sys_medium.stripped.elf");
    let avx2_elf = root.join("x64_modern/bin/x64_avx2_fma.elf");
    assert!(
        csys_elf.is_file() && csys_stripped.is_file() && avx2_elf.is_file(),
        "missing existing benchmark ELFs"
    );

    // 1. `c_sys_medium.stripped.elf` is linked without DF_BIND_NOW (lazy PLT qsort@plt),
    //    so `--index-import-callbacks` must fail closed and emit zero import-callback notes.
    let tmp = TempDirGuard::new("existing_bench");
    let csys_idx_path = tmp.path().join("csys_cb.index");
    let csys_out = Command::new(CLI)
        .args([
            "elf", csys_stripped.to_str().expect("utf8"),
            "--index-all", "--index-import-callbacks",
            "--index-out", csys_idx_path.to_str().expect("utf8"),
        ])
        .output()
        .expect("index c_sys_medium.stripped.elf");
    assert!(csys_out.status.success(), "{}", String::from_utf8_lossy(&csys_out.stderr));
    let csys_idx = Index::read(fs::read(&csys_idx_path).expect("read csys index").as_slice()).expect("parse csys index");
    assert!(csys_idx.header.contracts.iter().any(|c| c.starts_with("import-callbacks:")));
    let csys_bytes = fs::read(&csys_elf).expect("read c_sys_medium.elf");
    let cmp_asc_pc = elf_sym_addr(&csys_bytes, "cmp_u32_asc");
    let cmp_asc_row = row_at(&csys_idx, cmp_asc_pc).expect("cmp_u32_asc present");
    assert!(cmp_asc_row.failure().is_none(), "cmp_u32_asc analysis failure: {:?}", cmp_asc_row.failure());
    assert!(
        callback_notes(cmp_asc_row).is_empty(),
        "lazy PLT without DF_BIND_NOW must not emit authenticated import-callback note: {:?}",
        callback_notes(cmp_asc_row)
    );
    eprintln!(
        "c_sys_medium.stripped: fail-closed verified (no DF_BIND_NOW -> 0 import-callback notes on cmp_u32_asc@{cmp_asc_pc:#x})"
    );

    // 2. `x64_avx2_fma.elf` inspect + concrete eval sanity on `avx2_memchr_kernel`.
    let avx2_s = avx2_elf.to_str().expect("utf8");
    let insp = Command::new(CLI)
        .args(["inspect", "--elf", avx2_s, "--symbol", "avx2_memchr_kernel", "--format", "brief"])
        .output()
        .expect("inspect avx2_memchr_kernel");
    assert!(insp.status.success(), "{}", String::from_utf8_lossy(&insp.stderr));

    let (rc_hit, doc_hit, stderr_hit, ms_hit) = run_json(&[
        "eval", "--elf", avx2_s, "--symbol", "avx2_memchr_kernel",
        "--buf-hex", "rdi=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff",
        "--reg", "rsi=32", "--reg", "rdx=0x55",
        "--format", "json",
    ]);
    assert_eq!(rc_hit, Some(0), "stderr={stderr_hit} doc={doc_hit}");
    assert_eq!(doc_hit["verdict"]["kind"], "Returned", "{doc_hit}");
    assert_eq!(doc_hit["final_regs"]["rax"], "0x5", "{doc_hit}");
    eprintln!("x64_avx2_fma avx2_memchr_kernel(hit 0x55): rax=0x5 rc=0 ({ms_hit}ms)");

    let (rc_miss, doc_miss, stderr_miss, ms_miss) = run_json(&[
        "eval", "--elf", avx2_s, "--symbol", "avx2_memchr_kernel",
        "--buf-hex", "rdi=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff",
        "--reg", "rsi=32", "--reg", "rdx=0x42",
        "--format", "json",
    ]);
    assert_eq!(rc_miss, Some(0), "stderr={stderr_miss} doc={doc_miss}");
    assert_eq!(doc_miss["verdict"]["kind"], "Returned", "{doc_miss}");
    assert_eq!(doc_miss["final_regs"]["rax"], "0xffffffff", "{doc_miss}");
    eprintln!("x64_avx2_fma avx2_memchr_kernel(miss 0x42): rax=0xffffffff rc=0 ({ms_miss}ms)");
}
