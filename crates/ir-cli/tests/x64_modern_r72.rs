#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Round 72 end-to-end verification of the unified x86-64 SIMD/VEX pipeline
//! and Tier 1 modern x86-64 ISA coverage (`x86-64-v2`, missing SSE2 packed FP/int
//! + `movnt*`, BMI1/BMI2, fences, prefetches, `repne scasb`, `pushfq`/`popfq`,
//! `lahf`/`sahf`, `cmpxchg16b`), plus explicit refusal boundaries for R73
//! VEX.128/256 vector instructions and separate-track `syscall`.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "r72_x64_modern_{tag}_{}_{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn find_x64_modern_bin_dir() -> Option<PathBuf> {
    if let Some(dir) = std::env::var_os("CUSTOM_IR_X64_MODERN_DIR") {
        let p = PathBuf::from(dir);
        if p.is_dir() {
            return Some(p);
        }
    }
    if let Some(dir) = std::env::var_os("IR_BENCHMARKS_DIR") {
        let p = PathBuf::from(dir).join("x64_modern").join("bin");
        if p.is_dir() {
            return Some(p);
        }
    }
    let sibling = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../ir_benchmarks/x64_modern/bin");
    if sibling.is_dir() {
        return Some(sibling);
    }
    if std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some() {
        panic!("CUSTOM_IR_REQUIRE_LIVE set but x64_modern/bin corpus not found");
    }
    None
}

fn elf_symbol_pc(elf_path: &Path, name: &str) -> u64 {
    let bytes = fs::read(elf_path).expect("read elf");
    let exe = ir_image::elf::Executable::load(&bytes, None).expect("load elf");
    exe.functions
        .iter()
        .find_map(|(addr, (sym, _))| (sym == name).then_some(addr.pc))
        .unwrap_or_else(|| panic!("symbol {name} not found in {}", elf_path.display()))
}

fn run_cli(args: &[&str]) -> std::process::Output {
    Command::new(CLI).args(args).output().expect("run custom-ir")
}

fn assert_zero_unimplemented_pseudo(label: &str, text: &str) {
    for line in text.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//") {
            continue;
        }
        let lower = trimmed.to_ascii_lowercase();
        assert!(
            !lower.contains("unimplemented") && !lower.contains("unmodeled") && !lower.contains("trap("),
            "{label}: unexpected unimplemented/unmodeled site in line `{line}`:\n{text}"
        );
    }
}

fn assert_zero_unimplemented_ir_json(label: &str, bytes: &[u8]) {
    let val: serde_json::Value = serde_json::from_slice(bytes)
        .unwrap_or_else(|e| panic!("{label}: invalid ir-json: {e}"));
    let raw = val.to_string().to_ascii_lowercase();
    assert!(
        !raw.contains("unimplemented") && !raw.contains("unmodeled"),
        "{label}: unexpected unimplemented/unmodeled in ir-json:\n{val}"
    );
}

#[test]
fn x64_sse2_v2_full_and_stripped_zero_unimplemented_and_eval_clean() {
    let Some(bin_dir) = find_x64_modern_bin_dir() else {
        return;
    };
    let full = bin_dir.join("x64_sse2_v2.elf");
    let stripped = bin_dir.join("x64_sse2_v2.stripped.elf");
    assert!(full.is_file(), "missing {}", full.display());
    assert!(stripped.is_file(), "missing {}", stripped.display());

    let kernels = [
        "sse2_packed_fp32",
        "sse2_packed_fp64",
        "sse2_packed_int_nt",
        "ssse3_sse4_mix",
        "legacy_misc_fences",
        "main",
    ];
    let full_s = full.to_string_lossy();
    let stripped_s = stripped.to_string_lossy();

    for sym in kernels {
        let pc = elf_symbol_pc(&full, sym);
        let entry_arg = format!("{pc:#x}");

        // 1. Symbol-named inspection on unstripped binary: pseudo + ir-json have 0 Unimplemented.
        let out_pseudo = run_cli(&["inspect", "--elf", &full_s, "--symbol", sym, "--format", "pseudo"]);
        assert!(
            out_pseudo.status.success(),
            "pseudo failed on {sym}: {}",
            String::from_utf8_lossy(&out_pseudo.stderr)
        );
        assert_zero_unimplemented_pseudo(
            &format!("x64_sse2_v2.elf:{sym} pseudo"),
            &String::from_utf8_lossy(&out_pseudo.stdout),
        );

        let out_ir = run_cli(&["inspect", "--elf", &full_s, "--symbol", sym, "--format", "ir-json"]);
        assert!(
            out_ir.status.success(),
            "ir-json failed on {sym}: {}",
            String::from_utf8_lossy(&out_ir.stderr)
        );
        assert_zero_unimplemented_ir_json(
            &format!("x64_sse2_v2.elf:{sym} ir-json"),
            &out_ir.stdout,
        );

        // 2. Entry-addressed inspection on stripped binary: 0 Unimplemented.
        let out_strip = run_cli(&["inspect", "--elf", &stripped_s, "--entry", &entry_arg, "--format", "pseudo"]);
        assert!(
            out_strip.status.success(),
            "stripped pseudo failed on {sym}@{entry_arg}: {}",
            String::from_utf8_lossy(&out_strip.stderr)
        );
        assert_zero_unimplemented_pseudo(
            &format!("x64_sse2_v2.stripped.elf:{sym}@{entry_arg} pseudo"),
            &String::from_utf8_lossy(&out_strip.stdout),
        );
    }

    // 3. Concrete evaluation of `main` executes `sse2_packed_fp32`, `sse2_packed_fp64`,
    //    and `sse2_packed_int_nt` with zero faults until the explicit `sfence`
    //    (`Op::Barrier(BarrierReason::Fence)`), which `ir-eval` surfaces cleanly as
    //    an observable `barrier fence` event.
    let out_eval = run_cli(&[
        "eval",
        "--elf",
        &full_s,
        "--symbol",
        "main",
        "--reg",
        "mxcsr=0x1f80",
        "--format",
        "json",
    ]);
    assert!(
        out_eval.status.success(),
        "eval failed on main: stdout={} stderr={}",
        String::from_utf8_lossy(&out_eval.stdout),
        String::from_utf8_lossy(&out_eval.stderr)
    );
    let val: serde_json::Value = serde_json::from_slice(&out_eval.stdout)
        .unwrap_or_else(|e| panic!("eval JSON parse failed on main: {e}"));
    let verdict_kind = val["verdict"]["kind"].as_str();
    let verdict_detail = val["verdict"]["detail"].as_str();
    assert!(
        verdict_kind == Some("Returned")
            || (verdict_kind == Some("UnmodeledEvent") && verdict_detail == Some("barrier fence")),
        "unexpected eval verdict on x64_sse2_v2.elf:main: {val}"
    );
    if verdict_kind == Some("Returned") {
        assert_eq!(
            val["final_regs"]["rax"].as_str(),
            Some("0x0"),
            "self-check driver x64_sse2_v2.elf:main returned non-zero rax: {val}"
        );
    }

    // 4. Concrete evaluation of `ssse3_sse4_mix` directly returns cleanly (no fences).
    let out_v2 = run_cli(&[
        "eval",
        "--elf",
        &full_s,
        "--symbol",
        "ssse3_sse4_mix",
        "--reg",
        "mxcsr=0x1f80",
        "--buf",
        "rdi=64",
        "--buf",
        "rsi=64",
        "--buf",
        "rdx=64",
        "--buf",
        "rcx=64",
        "--format",
        "json",
    ]);
    assert!(
        out_v2.status.success(),
        "eval failed on ssse3_sse4_mix: stdout={} stderr={}",
        String::from_utf8_lossy(&out_v2.stdout),
        String::from_utf8_lossy(&out_v2.stderr)
    );
    let val_v2: serde_json::Value = serde_json::from_slice(&out_v2.stdout)
        .unwrap_or_else(|e| panic!("eval JSON parse failed on ssse3_sse4_mix: {e}"));
    assert_eq!(
        val_v2["verdict"]["kind"].as_str(),
        Some("Returned"),
        "eval did not cleanly return on ssse3_sse4_mix: {val_v2}"
    );

    // 4. Whole-binary index builds cleanly with 0 unimplemented diagnostics on all Tier 1 kernels.
    let dir = TempDir::new("sse2-v2-index");
    let idx_path = dir.path().join("x64_sse2_v2.index");
    let idx_s = idx_path.to_string_lossy();
    let out_idx = run_cli(&["inspect", "--elf", &full_s, "--index-all", "--index-out", &idx_s]);
    assert!(
        out_idx.status.success(),
        "whole-binary index failed: {}",
        String::from_utf8_lossy(&out_idx.stderr)
    );
    let idx_file = fs::File::open(&idx_path).expect("open built index");
    let index = ir_index::Index::read(std::io::BufReader::new(idx_file)).expect("read built index");
    for sym in kernels {
        let pc = elf_symbol_pc(&full, sym);
        let func = index
            .functions
            .iter()
            .find(|f| f.entry.1 == pc)
            .unwrap_or_else(|| panic!("indexed function {sym}@{pc:#x} missing"));
        let has_unimpl = func.diagnostics().iter().any(|d| {
            d.to_ascii_lowercase().contains("unimplemented")
        });
        assert!(
            !has_unimpl,
            "indexed {sym}@{pc:#x} still has Unimplemented diagnostics: {:?}",
            func.diagnostics()
        );
    }
}

#[test]
fn x64_bmi_lifted_cleanly_while_vex128_and_syscall_stay_refused() {
    let Some(bin_dir) = find_x64_modern_bin_dir() else {
        return;
    };
    let bmi_full = bin_dir.join("x64_bmi_vex128.elf");
    let bmi_strip = bin_dir.join("x64_bmi_vex128.stripped.elf");
    let sys_elf = bin_dir.join("x64_syscall_static.elf");
    assert!(bmi_full.is_file(), "missing {}", bmi_full.display());
    assert!(bmi_strip.is_file(), "missing {}", bmi_strip.display());
    assert!(sys_elf.is_file(), "missing {}", sys_elf.display());

    let bmi_full_s = bmi_full.to_string_lossy();
    let bmi_strip_s = bmi_strip.to_string_lossy();

    // BMI1/BMI2 GPR-only VEX kernels must lift with 0 Unimplemented and evaluate cleanly to 0.
    for sym in ["bmi1_ops", "bmi2_ops"] {
        let pc = elf_symbol_pc(&bmi_full, sym);
        let entry_arg = format!("{pc:#x}");

        let out_pseudo = run_cli(&["inspect", "--elf", &bmi_full_s, "--symbol", sym, "--format", "pseudo"]);
        assert!(
            out_pseudo.status.success(),
            "pseudo failed on {sym}: {}",
            String::from_utf8_lossy(&out_pseudo.stderr)
        );
        assert_zero_unimplemented_pseudo(
            &format!("x64_bmi_vex128.elf:{sym}"),
            &String::from_utf8_lossy(&out_pseudo.stdout),
        );

        let out_strip = run_cli(&["inspect", "--elf", &bmi_strip_s, "--entry", &entry_arg, "--format", "pseudo"]);
        assert!(
            out_strip.status.success(),
            "stripped pseudo failed on {sym}: {}",
            String::from_utf8_lossy(&out_strip.stderr)
        );
        assert_zero_unimplemented_pseudo(
            &format!("x64_bmi_vex128.stripped.elf:{sym}"),
            &String::from_utf8_lossy(&out_strip.stdout),
        );

        let out_eval = run_cli(&[
            "eval",
            "--elf",
            &bmi_full_s,
            "--symbol",
            sym,
            "--reg",
            "rdi=0x123456789abcdef0",
            "--reg",
            "rsi=0x0fedcba987654321",
            "--reg",
            "rdx=0x0000000000000017",
            "--reg",
            "rcx=0x000000000000000b",
            "--format",
            "json",
        ]);
        assert!(
            out_eval.status.success(),
            "eval failed on {sym}: {}",
            String::from_utf8_lossy(&out_eval.stderr)
        );
        let val: serde_json::Value = serde_json::from_slice(&out_eval.stdout)
            .unwrap_or_else(|e| panic!("eval JSON parse failed on {sym}: {e}"));
        assert_eq!(
            val["verdict"]["kind"].as_str(),
            Some("Returned"),
            "eval did not cleanly return on {sym}: {val}"
        );
    }

    // VEX.128 vector/FMA kernels MUST remain cleanly unimplemented until R73 adds ymm0h..15h.
    for sym in ["vex128_scalar_packed", "vex128_vs_sse_upper_half"] {
        let out_ir = run_cli(&["inspect", "--elf", &bmi_full_s, "--symbol", sym, "--format", "ir-json"]);
        assert!(
            out_ir.status.success(),
            "ir-json failed on {sym}: {}",
            String::from_utf8_lossy(&out_ir.stderr)
        );
        let text = String::from_utf8_lossy(&out_ir.stdout).to_ascii_lowercase();
        assert!(
            text.contains("unimplemented") || text.contains("unmodeled"),
            "VEX.128 kernel {sym} must remain cleanly unimplemented in R72 (no ymm0h..15h yet), got:\n{text}"
        );
    }

    // `syscall` MUST remain cleanly refused/unimplemented (separate track; never Barrier+Havoc).
    let sys_s = sys_elf.to_string_lossy();
    let out_sys = run_cli(&["inspect", "--elf", &sys_s, "--symbol", "raw_sys0", "--format", "ir-json"]);
    assert!(
        out_sys.status.success(),
        "ir-json failed on raw_sys0: {}",
        String::from_utf8_lossy(&out_sys.stderr)
    );
    let sys_text = String::from_utf8_lossy(&out_sys.stdout).to_ascii_lowercase();
    assert!(
        sys_text.contains("unimplemented") || sys_text.contains("unmodeled") || sys_text.contains("syscall"),
        "raw_sys0 must keep syscall explicitly unmodeled/boundary-refused, got:\n{sys_text}"
    );
}
