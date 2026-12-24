#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
//! Round 72 end-to-end verification of the unified x86-64 SIMD/VEX pipeline
//! and Tier 1 modern x86-64 ISA coverage (`x86-64-v2`, missing SSE2 packed FP/int,
//! `movnt*`, BMI1/BMI2, fences, prefetches, `repne scasb`, `pushfq`/`popfq`,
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
    let funcs = val["functions"]
        .as_array()
        .unwrap_or_else(|| panic!("{label}: missing functions array in ir-json"));
    assert!(!funcs.is_empty(), "{label}: empty functions array in ir-json");
    for f in funcs {
        let blocks = f["blocks"]
            .as_array()
            .unwrap_or_else(|| panic!("{label}: missing blocks array in ir-json"));
        for b in blocks {
            let term = &b["terminator"];
            assert!(
                !(term["op"].as_str() == Some("trap_exit")
                    && term["reason"].as_str() == Some("unimplemented")),
                "{label}: unexpected structural trap_exit(unimplemented) in block {:?}:\n{b}",
                b["id"]
            );
        }
    }
}

fn assert_has_structural_unimplemented_ir_json(label: &str, bytes: &[u8]) {
    let val: serde_json::Value = serde_json::from_slice(bytes)
        .unwrap_or_else(|e| panic!("{label}: invalid ir-json: {e}"));
    let funcs = val["functions"]
        .as_array()
        .unwrap_or_else(|| panic!("{label}: missing functions array in ir-json"));
    let has_unimpl = funcs.iter().any(|f| {
        f["blocks"].as_array().is_some_and(|blocks| {
            blocks.iter().any(|b| {
                b["terminator"]["op"].as_str() == Some("trap_exit")
                    && b["terminator"]["reason"].as_str() == Some("unimplemented")
            })
        })
    });
    assert!(
        has_unimpl,
        "{label}: expected structural trap_exit(unimplemented) in lifted IR body, got:\n{val}"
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

        // 1. Symbol-named inspection on unstripped binary: pseudo + ir-json.
        //    `legacy_misc_fences` contains `popfq`, which has a sound conditional
        //    guard refusing unmodeled CPL3 RFLAGS bits (`TF|AC|ID = 0x240100`)
        //    while lifting the modeled status/direction path cleanly.
        let out_pseudo = run_cli(&["inspect", "--elf", &full_s, "--symbol", sym, "--format", "pseudo"]);
        assert!(
            out_pseudo.status.success(),
            "pseudo failed on {sym}: {}",
            String::from_utf8_lossy(&out_pseudo.stderr)
        );
        let pseudo_text = String::from_utf8_lossy(&out_pseudo.stdout);
        let out_ir = run_cli(&["inspect", "--elf", &full_s, "--symbol", sym, "--format", "ir-json"]);
        assert!(
            out_ir.status.success(),
            "ir-json failed on {sym}: {}",
            String::from_utf8_lossy(&out_ir.stderr)
        );
        if sym == "legacy_misc_fences" || sym == "main" {
            // Confirm `popfq`'s conditional `0x244100` guard is the ONLY unimplemented trap
            // and has a live continuation (not an unlifted opcode).
            assert!(
                pseudo_text.contains("0x0000000000244100:bv64"),
                "expected popfq unmodeled-RFLAGS guard in {sym}:\n{pseudo_text}"
            );
            let ir_val: serde_json::Value = serde_json::from_slice(&out_ir.stdout).expect("ir-json");
            let unimpl_blocks: Vec<_> = ir_val["functions"]
                .as_array()
                .expect("functions")
                .iter()
                .flat_map(|f| f["blocks"].as_array().expect("blocks").iter())
                .filter(|b| {
                    b["terminator"]["op"].as_str() == Some("trap_exit")
                        && b["terminator"]["reason"].as_str() == Some("unimplemented")
                })
                .collect();
            assert_eq!(
                unimpl_blocks.len(),
                1,
                "expected only the single conditional popfq guard trap in {sym}: {unimpl_blocks:?}"
            );
        } else {
            assert_zero_unimplemented_pseudo(&format!("x64_sse2_v2.elf:{sym} pseudo"), &pseudo_text);
            assert_zero_unimplemented_ir_json(&format!("x64_sse2_v2.elf:{sym} ir-json"), &out_ir.stdout);
        }

        // 2. Entry-addressed inspection on stripped binary.
        let out_strip = run_cli(&["inspect", "--elf", &stripped_s, "--entry", &entry_arg, "--format", "pseudo"]);
        assert!(
            out_strip.status.success(),
            "stripped pseudo failed on {sym}@{entry_arg}: {}",
            String::from_utf8_lossy(&out_strip.stderr)
        );
        let stripped_text = String::from_utf8_lossy(&out_strip.stdout);
        if sym == "legacy_misc_fences" || sym == "main" {
            assert!(
                stripped_text.contains("0x0000000000244100:bv64"),
                "expected popfq unmodeled-RFLAGS guard in stripped {sym}@{entry_arg}:\n{stripped_text}"
            );
            let unimpl_lines: Vec<_> = stripped_text
                .lines()
                .filter(|l| !l.trim_start().starts_with("//") && l.contains("trap_exit[unimplemented]"))
                .collect();
            assert_eq!(
                unimpl_lines.len(),
                1,
                "expected only the single conditional popfq guard trap in stripped {sym}@{entry_arg}: {unimpl_lines:?}"
            );
        } else {
            assert_zero_unimplemented_pseudo(
                &format!("x64_sse2_v2.stripped.elf:{sym}@{entry_arg} pseudo"),
                &stripped_text,
            );
        }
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
    // In R73 `barrier[fence]` executes cleanly under sequential ordinary memory,
    // so `main` runs all the way to the external `printf@plt` GOT import slot (0x403000).
    let got_printf = val["verdict"]["address"].as_u64() == Some(0x403000);
    assert!(
        verdict_kind == Some("Returned") || (verdict_kind == Some("UnmappedRead") && got_printf),
        "unexpected eval verdict on x64_sse2_v2.elf:main: {val}"
    );
    if verdict_kind == Some("Returned") {
        assert_eq!(
            val["final_regs"]["rax"].as_str(),
            Some("0x0"),
            "self-check driver x64_sse2_v2.elf:main returned non-zero rax: {val}"
        );
    }

    // 4. Concrete evaluation of `ssse3_sse4_mix` directly returns cleanly and produces a concrete 64-bit rax.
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
    assert!(
        val_v2["final_regs"]["rax"].as_str().is_some_and(|s| s.starts_with("0x")),
        "missing concrete rax return value from ssse3_sse4_mix: {val_v2}"
    );

    // 5. Concrete evaluation of `sse2_packed_fp32` and `sse2_packed_fp64` directly returns cleanly.
    for fp_sym in ["sse2_packed_fp32", "sse2_packed_fp64"] {
        let out_fp = run_cli(&[
            "eval",
            "--elf",
            &full_s,
            "--symbol",
            fp_sym,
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
            out_fp.status.success(),
            "eval failed on {fp_sym}: stdout={} stderr={}",
            String::from_utf8_lossy(&out_fp.stdout),
            String::from_utf8_lossy(&out_fp.stderr)
        );
        let val_fp: serde_json::Value = serde_json::from_slice(&out_fp.stdout)
            .unwrap_or_else(|e| panic!("eval JSON parse failed on {fp_sym}: {e}"));
        assert_eq!(
            val_fp["verdict"]["kind"].as_str(),
            Some("Returned"),
            "eval did not cleanly return on {fp_sym}: {val_fp}"
        );
        assert!(
            val_fp["final_regs"]["rax"].as_str().is_some_and(|s| s.starts_with("0x")),
            "missing concrete rax return value from {fp_sym}: {val_fp}"
        );
    }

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

    // BMI1/BMI2 GPR-only VEX kernels must lift with 0 Unimplemented and return exact concrete rax values.
    let a: u64 = 0x1234_5678_9abc_def0;
    let b: u64 = 0x0fed_cba9_8765_4321;
    let c: u64 = 0x17;
    let d: u64 = 0x0b;
    let bmi1_expected = {
        let x = a | 0x8;
        let y = b | 0x10;
        let z = a | 0x20;
        let t = b | 0x40;
        let andn = (!a) & b;
        let blsmsk = (y.wrapping_sub(1)) ^ y;
        let blsi = x.isolate_lowest_one();
        let blsr = (z.wrapping_sub(1)) & z;
        let tz = u64::from(t.trailing_zeros());
        let bextr = (((a ^ b) >> 4) & 0xfff) << 3;
        format!("{:#x}", andn ^ blsmsk ^ blsi ^ blsr ^ tz ^ bextr)
    };
    let bmi2_expected = {
        let shrx = a >> (c & 63);
        let shlx = a << (c & 63);
        let sarx = ((a as i64) >> (c & 63)) as u64;
        let bzhi_idx = (d & 0xff).min(64);
        let bzhi = if bzhi_idx >= 64 { a ^ b } else { (a ^ b) & ((1u64 << bzhi_idx) - 1) };
        let prod = u128::from(a) * u128::from(b);
        let mul_lo = prod as u64;
        let mul_hi = (prod >> 64) as u64;
        let rorx = b.rotate_right(13);
        let mask: u64 = 0x0f0f_0f0f_0f0f_0f0f;
        let mut pdep = 0u64;
        let mut src_bit = 0u32;
        for bit in 0..64u32 {
            if ((mask >> bit) & 1) != 0 {
                if ((a >> src_bit) & 1) != 0 {
                    pdep |= 1u64 << bit;
                }
                src_bit += 1;
            }
        }
        let mut pext = 0u64;
        let mut dst_bit = 0u32;
        for bit in 0..64u32 {
            if ((mask >> bit) & 1) != 0 {
                if ((b >> bit) & 1) != 0 {
                    pext |= 1u64 << dst_bit;
                }
                dst_bit += 1;
            }
        }
        format!("{:#x}", mul_hi ^ mul_lo ^ shrx ^ shlx ^ sarx ^ bzhi ^ rorx ^ pdep ^ pext)
    };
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
        let got_rax = val["final_regs"]["rax"]
            .as_str()
            .unwrap_or_else(|| panic!("missing final_regs.rax for {sym}: {val}"));
        assert!(got_rax.starts_with("0x"), "non-hex rax for {sym}: {got_rax}");
        if sym == "bmi1_ops" {
            assert_eq!(got_rax, bmi1_expected, "bmi1_ops exact rax mismatch: {val}");
        } else if sym == "bmi2_ops" {
            assert_eq!(got_rax, bmi2_expected, "bmi2_ops exact rax mismatch: {val}");
        }
    }

    // VEX.128 vector/FMA kernels MUST lift cleanly in R73 (zero Unimplemented traps).
    for sym in ["vex128_scalar_packed", "vex128_vs_sse_upper_half"] {
        let out_ir = run_cli(&["inspect", "--elf", &bmi_full_s, "--symbol", sym, "--format", "ir-json"]);
        assert!(
            out_ir.status.success(),
            "ir-json failed on {sym}: {}",
            String::from_utf8_lossy(&out_ir.stderr)
        );
        let val: serde_json::Value = serde_json::from_slice(&out_ir.stdout).expect("parse ir-json");
        let text = val.to_string();
        assert!(
            !text.contains("unimplemented"),
            "R73 VEX.128 kernel {sym} must lift without unimplemented traps: {text}"
        );
    }

    // `syscall` MUST remain structurally refused/unimplemented (separate track; never Barrier+Havoc).
    let sys_s = sys_elf.to_string_lossy();
    let out_sys = run_cli(&["inspect", "--elf", &sys_s, "--symbol", "raw_sys0", "--format", "ir-json"]);
    assert!(
        out_sys.status.success(),
        "ir-json failed on raw_sys0: {}",
        String::from_utf8_lossy(&out_sys.stderr)
    );
    assert_has_structural_unimplemented_ir_json(
        "x64_syscall_static.elf:raw_sys0",
        &out_sys.stdout,
    );
}

#[test]
fn self_contained_vex_refusal_and_tier1_pipeline_invariants() {
    // Runs unconditionally even on clean checkouts without external `ir_benchmarks`.
    use arch_common::{Lifter, Window};
    use ir_core::{ast::Term, provenance::Address};

    let lifter = arch_x86::X86;
    let addr = Address { context: arch_common::registers::x86::LONG, pc: 0x401000 };

    // VEX.128 `vaddps xmm0, xmm1, xmm2` (C5 F0 58 C2) MUST lift cleanly and zero ymm0h (`RegId(48)`).
    let vex_vec = lifter
        .lift(Window { address: addr, bytes: &[0xc5, 0xf0, 0x58, 0xc2] })
        .expect("lift vaddps");
    assert!(
        !vex_vec.function.blocks.iter().any(|b| {
            matches!(b.term, Term::TrapExit(ir_core::ast::TrapReason::Unimplemented))
        }),
        "VEX.128 vaddps must lift cleanly in R73"
    );
    assert!(
        vex_vec.function.blocks.iter().flat_map(|b| &b.insts).any(|inst| {
            matches!(inst.op, ir_core::ast::Op::WriteReg(ir_core::ast::RegId(48), w) if w.bits() == 128)
        }),
        "VEX.128 vaddps targeting xmm0 must write ymm0h (RegId(48)) to zero upper half"
    );

    // BMI1 `andn rax, rcx, rdx` (C4 E2 F0 F2 C2) MUST lift cleanly (no Unimplemented).
    let bmi_andn = lifter
        .lift(Window { address: addr, bytes: &[0xc4, 0xe2, 0xf0, 0xf2, 0xc2] })
        .expect("lift andn");
    assert!(
        !bmi_andn.function.blocks.iter().any(|b| {
            matches!(b.term, Term::TrapExit(ir_core::ast::TrapReason::Unimplemented))
        }),
        "BMI1 andn must lift cleanly"
    );

    // `syscall` (0F 05) MUST remain strictly trap-only TrapExit(Unimplemented)
    // with ZERO Barrier or Havoc ops (separate track).
    let sys = lifter
        .lift(Window { address: addr, bytes: &[0x0f, 0x05] })
        .expect("lift syscall");
    assert_eq!(sys.function.blocks.len(), 1, "syscall must lift to a single trap block");
    assert!(
        matches!(sys.function.blocks[0].term, Term::TrapExit(ir_core::ast::TrapReason::Unimplemented)),
        "syscall must terminate in TrapExit(Unimplemented)"
    );
    assert!(
        sys.function.blocks[0].insts.iter().all(|inst| {
            !matches!(inst.op, ir_core::ast::Op::Barrier(_) | ir_core::ast::Op::Havoc(_))
        }),
        "syscall must not emit Barrier or Havoc ops"
    );

    // `prefetcht0 [r8]` (41 0F 18 08) MUST be a pure architectural no-op (zero ReadReg / ReadMem).
    let pref = lifter
        .lift(Window { address: addr, bytes: &[0x41, 0x0f, 0x18, 0x08] })
        .expect("lift prefetcht0");
    assert!(
        pref.function.blocks.iter().flat_map(|b| b.insts.iter()).all(|inst| {
            !matches!(inst.op, ir_core::ast::Op::ReadReg(..) | ir_core::ast::Op::ReadMem(_))
        }),
        "prefetcht0 must not read address registers or memory"
    );

    // `movss xmm0, xmm1` via 0F 11 reg-to-reg encoding (F3 0F 11 C8) MUST preserve upper 96 bits of xmm0!
    let movss_0f11 = lifter
        .lift(Window { address: addr, bytes: &[0xf3, 0x0f, 0x11, 0xc8] })
        .expect("lift movss 0F 11 reg-reg");
    let xmm0_id = ir_core::ast::RegId(32);
    assert!(
        movss_0f11.function.blocks.iter().flat_map(|b| b.insts.iter()).any(|inst| {
            matches!(inst.op, ir_core::ast::Op::ReadReg(r, _) if r == xmm0_id)
        }),
        "movss 0F 11 reg-to-reg must read destination xmm0 to preserve upper 96 bits"
    );

    // `popfq` (9D) MUST trap Unimplemented if unmodeled user-writable RFLAGS bits (ID/TF/AC) are set.
    let popfq = lifter
        .lift(Window { address: addr, bytes: &[0x9d] })
        .expect("lift popfq");
    assert!(
        popfq.function.blocks.iter().any(|b| {
            matches!(b.term, Term::TrapExit(ir_core::ast::TrapReason::Unimplemented))
        }),
        "popfq must guard unmodeled user-writable RFLAGS bits with TrapExit(Unimplemented)"
    );
}

#[test]
fn self_contained_r72_sol_soundness_edge_cases() {
    use arch_common::{Lifter, Window, registers::x86::{AF, CF, DF, LONG, OF, PF, RSP, SF, ZF}};
    use ir_core::{ast::{Bits, RegId, TrapReason, Width}, provenance::Address};
    use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
    use std::collections::BTreeMap;

    struct TinyHost {
        regs: BTreeMap<RegId, Bits>,
        mem: BTreeMap<u64, u8>,
    }
    impl TinyHost {
        fn new() -> Self {
            Self { regs: BTreeMap::new(), mem: BTreeMap::new() }
        }
        fn set_u64(&mut self, r: RegId, v: u64) {
            self.regs.insert(r, Bits::from_u64(Width::B64, v));
        }
        fn set_u128(&mut self, r: RegId, v: u128) {
            self.regs.insert(r, Bits::from_le_bytes(Width::new(128).expect("128"), &v.to_le_bytes()));
        }
        fn set_flag(&mut self, r: RegId, v: bool) {
            self.regs.insert(r, Bits::from_u64(Width::B1, u64::from(v)));
        }
        fn write_bytes(&mut self, addr: u64, bytes: &[u8]) {
            for (i, &b) in bytes.iter().enumerate() {
                self.mem.insert(addr + i as u64, b);
            }
        }
    }
    impl MachineEnv for TinyHost {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::ReadReg(id, width) => {
                    let v = self
                        .regs
                        .get(&id)
                        .cloned()
                        .ok_or_else(|| format!("missing reg {id:?}"))?;
                    assert_eq!(v.width(), width);
                    Ok(Some(v))
                }
                Event::WriteReg(id, val) => {
                    self.regs.insert(id, val.clone());
                    Ok(None)
                }
                Event::ReadMem(addr, access) => {
                    let n = usize::from(access.width.bits() / 8);
                    let mut buf = Vec::with_capacity(n);
                    for i in 0..n {
                        let Some(&b) = self.mem.get(&addr.wrapping_add(i as u64)) else {
                            return Err("unmapped read".into());
                        };
                        buf.push(b);
                    }
                    Ok(Some(Bits::from_le_bytes(access.width, &buf)))
                }
                Event::WriteMem(addr, access, val) => {
                    let n = usize::from(access.width.bits() / 8);
                    let bytes = val.to_le_bytes();
                    for (i, &b) in bytes.iter().take(n).enumerate() {
                        self.mem.insert(addr.wrapping_add(i as u64), b);
                    }
                    Ok(None)
                }
                Event::Trap(_) | Event::Barrier(_) => Ok(None),
                other @ (Event::ReadInput(..) | Event::DeviceRead(..) | Event::DeviceWrite(..)) => {
                    Err(format!("unexpected event {other:?}"))
                }
            }
        }
    }

    let run_fn = |func: &ir_core::ast::Function, host: &mut TinyHost| -> Result<Exit, String> {
        let compiled = Executable::new(func)?;
        let mut m = compiled.start(&[])?;
        for _ in 0..200 {
            match m.step(host)? {
                Step::Advanced(_) => {}
                Step::Exit(exit) => return Ok(exit),
            }
        }
        Err("step limit".into())
    };

    let lifter = arch_x86::X86;
    let addr = Address { context: LONG, pc: 0x401000 };

    // 1. `0F 11` reg-to-reg `movss xmm0, xmm1` & `movsd xmm0, xmm1` preserve upper XMM bits.
    let xmm0 = RegId(32);
    let xmm1 = RegId(33);
    for (bytes, mask_keep, expected) in [
        (
            &[0xf3u8, 0x0f, 0x11, 0xc8][..], // movss xmm0, xmm1 (0F 11)
            !0xffff_ffffu128,
            0xdead_beef_cafe_babe_1122_3344_aabb_ccdd_u128,
        ),
        (
            &[0xf2u8, 0x0f, 0x11, 0xc8][..], // movsd xmm0, xmm1 (0F 11)
            !0xffff_ffff_ffff_ffffu128,
            0xdead_beef_cafe_babe_5566_7788_aabb_ccdd_u128,
        ),
    ] {
        let lifted = lifter.lift(Window { address: addr, bytes }).expect("lift 0F 11 movs*");
        let mut host = TinyHost::new();
        host.set_u128(xmm0, 0xdead_beef_cafe_babe_1122_3344_9999_8888);
        host.set_u128(xmm1, 0x0000_0000_0000_0000_5566_7788_aabb_ccdd);
        let exit = run_fn(&lifted.function, &mut host).expect("eval 0F 11");
        assert!(matches!(exit, Exit::IndirectJump(_)), "unexpected exit: {exit:?}");
        let got = u128::from_le_bytes(host.regs[&xmm0].to_le_bytes().try_into().expect("16 bytes"));
        assert_eq!(got, expected, "upper bits clobbered (mask {mask_keep:#x})");
    }

    // 2. `popfq` with ID=1 (0x200202) or NT=1 (0x4202) traps Unimplemented BEFORE modifying
    //    RSP or flags; `popfq` with modeled bits (0x00000246) commits RSP and ZF=1/PF=1.
    let popfq = lifter.lift(Window { address: addr, bytes: &[0x9d] }).expect("lift popfq");
    for bad_rflags in [0x0020_0202u64, 0x0000_4202u64] {
        let mut host = TinyHost::new();
        host.set_u64(RSP, 0x7000);
        host.set_flag(ZF, false);
        host.write_bytes(0x7000, &bad_rflags.to_le_bytes());
        let exit = run_fn(&popfq.function, &mut host).expect("eval popfq unmodeled bit");
        assert_eq!(exit, Exit::Trap(TrapReason::Unimplemented), "expected trap for rflags={bad_rflags:#x}");
        assert_eq!(host.regs[&RSP].low_u64(), 0x7000, "RSP must stay uncommitted on trap");
        assert_eq!(host.regs[&ZF].low_u64(), 0, "ZF must stay uncommitted on trap");
    }
    {
        let mut host = TinyHost::new();
        host.set_u64(RSP, 0x7000);
        host.write_bytes(0x7000, &0x0000_0246u64.to_le_bytes()); // ZF=1, PF=1
        let exit = run_fn(&popfq.function, &mut host).expect("eval popfq ok");
        assert!(matches!(exit, Exit::IndirectJump(_)));
        assert_eq!(host.regs[&RSP].low_u64(), 0x7008);
        assert_eq!(host.regs[&ZF].low_u64(), 1);
        assert_eq!(host.regs[&PF].low_u64(), 1);
        assert_eq!(host.regs[&CF].low_u64(), 0);
        assert_eq!(host.regs[&AF].low_u64(), 0);
        assert_eq!(host.regs[&SF].low_u64(), 0);
        assert_eq!(host.regs[&DF].low_u64(), 0);
        assert_eq!(host.regs[&OF].low_u64(), 0);
    }

    // 3. `repe scasb` (F3 AE): byte 0 matches AL, byte 1 faults (unmapped).
    //    Per Intel SDM, RCX/RDI advance for iteration 0 while entry ZF=0 is preserved!
    let repe_scasb = lifter.lift(Window { address: addr, bytes: &[0xf3, 0xae] }).expect("lift repe scasb");
    {
        let mut host = TinyHost::new();
        host.set_u64(RegId(0), 0x41); // RAX/AL = 'A'
        host.set_u64(RegId(1), 2); // RCX = 2
        host.set_u64(RegId(7), 0x5000); // RDI = 0x5000
        host.set_flag(DF, false);
        host.set_flag(ZF, false); // Entry ZF = 0!
        host.write_bytes(0x5000, &[0x41]); // byte 0 matches 'A'; byte 1 (0x5001) is unmapped -> fault!
        let res = run_fn(&repe_scasb.function, &mut host);
        assert_eq!(res, Err("unmapped read".into()), "iteration 2 must fault");
        assert_eq!(host.regs[&RegId(1)].low_u64(), 1, "RCX must retain iteration 1 progress");
        assert_eq!(host.regs[&RegId(7)].low_u64(), 0x5001, "RDI must retain iteration 1 progress");
        assert_eq!(host.regs[&ZF].low_u64(), 0, "entry ZF=0 must remain untouched on mid-loop fault");
    }

    // 4. `prefetcht0 [r8]` with completely unseeded `r8` evaluates cleanly!
    let pref = lifter.lift(Window { address: addr, bytes: &[0x41, 0x0f, 0x18, 0x08] }).expect("lift prefetch");
    let mut host = TinyHost::new();
    let exit = run_fn(&pref.function, &mut host).expect("eval prefetch with unseeded r8");
    assert!(matches!(exit, Exit::IndirectJump(_)));

    // 5. `repne scasb` (F2 AE) with RCX = 0 and completely unseeded RAX, RDI, and DF
    //    must reach fallthrough cleanly without reading RAX or DF!
    let repne_scasb = lifter.lift(Window { address: addr, bytes: &[0xf2, 0xae] }).expect("lift repne scasb");
    let mut host = TinyHost::new();
    host.set_u64(RegId(1), 0); // RCX = 0 only; RAX, RDI, DF unseeded!
    let exit = run_fn(&repne_scasb.function, &mut host).expect("eval zero-count repne scasb");
    assert!(matches!(exit, Exit::IndirectJump(_)), "expected fallthrough: {exit:?}");
    assert_eq!(host.regs[&RegId(1)].low_u64(), 0);
}
