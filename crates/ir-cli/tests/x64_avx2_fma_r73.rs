//! Round 73 integration tests: AVX/AVX2/FMA3 stress ELFs, `--reg rflags`,
//! and `vex128_vs_sse_upper_half` Preserve-vs-ZeroUpper verification.

use std::path::PathBuf;
use std::process::Command;

use arch_common::{Lifter, Window};
use arch_common::registers::x86::LONG;
use ir_core::{ast::{Bits, Op, RegId, Term, Width}, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_custom-ir")
}

fn modern_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../ir_benchmarks/x64_modern/bin")
}

fn run_cli(args: &[&str]) -> std::process::Output {
    Command::new(bin()).args(args).output().expect("run custom-ir")
}

#[test]
fn self_contained_vex256_fma3_and_vzeroupper_semantics() {
    let lifter = arch_x86::X86;
    let addr = Address { context: LONG, pc: 0x401000 };
    let xmm_w = Width::new(128).expect("128");

    // vzeroupper (C5 F8 77) must write 0 to all 16 ymm0h..15h and touch zero xmm0..15.
    let vzu = lifter.lift(Window { address: addr, bytes: &[0xc5, 0xf8, 0x77] }).expect("vzeroupper");
    let vzu_writes: Vec<RegId> = vzu.function.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| {
        if let Op::WriteReg(r, _) = i.op { Some(r) } else { None }
    }).collect();
    assert!((48..64).all(|id| vzu_writes.contains(&RegId(id))));
    assert!(!(32..48).any(|id| vzu_writes.contains(&RegId(id))));

    // vzeroall (C5 FC 77) must write 0 to all 16 xmm0..15 AND all 16 ymm0h..15h.
    let vza = lifter.lift(Window { address: addr, bytes: &[0xc5, 0xfc, 0x77] }).expect("vzeroall");
    let vza_writes: Vec<RegId> = vza.function.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| {
        if let Op::WriteReg(r, _) = i.op { Some(r) } else { None }
    }).collect();
    assert!((32..64).all(|id| vza_writes.contains(&RegId(id))));

    // vfmadd231ps ymm0, ymm1, ymm2 (C4 E2 75 B8 C2) must emit FpKind::Fma (never Mul+Add).
    let fma = lifter.lift(Window { address: addr, bytes: &[0xc4, 0xe2, 0x75, 0xb8, 0xc2] }).expect("vfmadd231ps");
    let fma_count = fma.function.blocks.iter().flat_map(|b| &b.insts).filter(|i| {
        matches!(i.op, Op::Fp(fp) if fp.kind == ir_core::ast::FpKind::Fma)
    }).count();
    assert_eq!(fma_count, 8, "vfmadd231ps ymm must emit 8 fused Fma ops");

    // Legacy `paddd xmm0, xmm1` preserves ymm0h; VEX.128 `vpaddd xmm0, xmm1, xmm0` zeros ymm0h.
    struct Env(Ram);
    impl MachineEnv for Env {
        fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> { self.0.event(e) }
    }
    let sentinel = Bits::from_le_bytes(xmm_w, &[0xa5; 16]);
    let init_env = || {
        let mut ram = Ram::default();
        ram.regs.insert(RegId(32), Bits::from_u64(xmm_w, 1));
        ram.regs.insert(RegId(33), Bits::from_u64(xmm_w, 2));
        ram.regs.insert(RegId(48), sentinel.clone());
        ram.regs.insert(RegId(49), sentinel.clone());
        Env(ram)
    };
    let sse = lifter.lift(Window { address: addr, bytes: &[0x66, 0x0f, 0xfe, 0xc1] }).expect("paddd");
    let mut env1 = init_env();
    let sse_exec = Executable::new(&sse.function).expect("sse exec");
    let mut sse_state = sse_exec.start(&[]).expect("sse start");
    assert!(matches!(sse_state.run(&mut env1, 64).expect("sse run"), Exit::IndirectJump(_)));
    assert_eq!(env1.0.regs[&RegId(48)], sentinel, "legacy SSE paddd must preserve ymm0h");

    let vex = lifter.lift(Window { address: addr, bytes: &[0xc5, 0xf1, 0xfe, 0xc0] }).expect("vpaddd");
    assert!(!vex.function.blocks.iter().any(|b| matches!(b.term, Term::TrapExit(ir_core::ast::TrapReason::Unimplemented))));
    let mut env2 = init_env();
    let vex_exec = Executable::new(&vex.function).expect("vex exec");
    let mut vex_state = vex_exec.start(&[]).expect("vex start");
    assert!(matches!(vex_state.run(&mut env2, 64).expect("vex run"), Exit::IndirectJump(_)));
    assert_eq!(env2.0.regs[&RegId(48)], Bits::from_u64(xmm_w, 0), "VEX.128 vpaddd must zero ymm0h");

    // vinserti128 ymm0, ymm1, xmm2, 1 (C4 E3 75 38 C2 01) must NOT read unused ymm1h (RegId(49)).
    let vins = lifter.lift(Window { address: addr, bytes: &[0xc4, 0xe3, 0x75, 0x38, 0xc2, 0x01] }).expect("vinserti128");
    let vins_reads: Vec<RegId> = vins.function.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| {
        if let Op::ReadReg(r, _) = i.op { Some(r) } else { None }
    }).collect();
    assert!(vins_reads.contains(&RegId(33)), "vinserti128 imm=1 must read xmm1");
    assert!(vins_reads.contains(&RegId(34)), "vinserti128 imm=1 must read xmm2");
    assert!(!vins_reads.contains(&RegId(49)), "vinserti128 imm=1 must NOT read unused ymm1h");

    let read_regs = |bytes: &[u8]| -> Vec<RegId> {
        let lifted = lifter.lift(Window { address: addr, bytes }).expect("lift");
        lifted.function.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| {
            if let Op::ReadReg(r, _) = i.op { Some(r) } else { None }
        }).collect()
    };
    // vperm2i128 ymm0, ymm1, ymm2, 0x20 -> only xmm1 (33) and xmm2 (34).
    let vp2 = read_regs(&[0xc4, 0xe3, 0x75, 0x46, 0xc2, 0x20]);
    assert!(vp2.contains(&RegId(33)) && vp2.contains(&RegId(34)));
    assert!(!vp2.contains(&RegId(49)) && !vp2.contains(&RegId(50)));
    // vpermq ymm0, ymm1, 0x00 -> only xmm1 (33).
    let vpq = read_regs(&[0xc4, 0xe3, 0xfd, 0x00, 0xc1, 0x00]);
    assert!(vpq.contains(&RegId(33)) && !vpq.contains(&RegId(49)));
    // vpblendd ymm0, ymm1, ymm2, 0xf0 -> only xmm1 (33) and ymm2h (50).
    let vpbd = read_regs(&[0xc4, 0xe3, 0x75, 0x02, 0xc2, 0xf0]);
    assert!(vpbd.contains(&RegId(33)) && vpbd.contains(&RegId(50)));
    assert!(!vpbd.contains(&RegId(49)) && !vpbd.contains(&RegId(34)));
    // vblendps ymm0, ymm1, ymm2, 0xf0 -> only xmm1 (33) and ymm2h (50).
    let vbps = read_regs(&[0xc4, 0xe3, 0x75, 0x0c, 0xc2, 0xf0]);
    assert!(vbps.contains(&RegId(33)) && vbps.contains(&RegId(50)));
    assert!(!vbps.contains(&RegId(49)) && !vbps.contains(&RegId(34)));
}

#[test]
fn eval_rflags_validation_and_conflict_checks() {
    let bmi = modern_dir().join("x64_bmi_vex128.elf");
    if !bmi.is_file() {
        eprintln!("skipping external x64_modern rflags test: missing {}", bmi.display());
        return;
    }
    let bmi_s = bmi.to_string_lossy();
    let ok = run_cli(&["eval", "--elf", &bmi_s, "--symbol", "bmi1_ops", "--reg", "rdi=0x1234", "--reg", "rsi=0x5678", "--reg", "rflags=0x0246", "--format", "json"]);
    assert!(ok.status.success(), "valid --reg rflags failed: {}", String::from_utf8_lossy(&ok.stderr));

    let bad_bits = run_cli(&["eval", "--elf", &bmi_s, "--symbol", "bmi1_ops", "--reg", "rflags=0x0000", "--format", "json"]);
    assert!(!bad_bits.status.success(), "invalid reserved RFLAGS bits must be rejected");

    let conflict = run_cli(&["eval", "--elf", &bmi_s, "--symbol", "bmi1_ops", "--reg", "rflags=0x0246", "--reg", "zf=0", "--format", "json"]);
    assert!(!conflict.status.success(), "conflicting --reg rflags and --reg zf must be rejected");
}

#[test]
fn x64_bmi_vex128_and_avx2_fma_lift_cleanly() {
    let dir = modern_dir();
    let bmi = dir.join("x64_bmi_vex128.elf");
    let avx2 = dir.join("x64_avx2_fma.elf");
    if !bmi.is_file() || !avx2.is_file() {
        eprintln!("skipping external x64_modern AVX2/FMA test: fixtures absent");
        return;
    }
    let bmi_s = bmi.to_string_lossy();
    for sym in ["vex128_scalar_packed", "vex128_vs_sse_upper_half"] {
        let out = run_cli(&["inspect", "--elf", &bmi_s, "--symbol", sym, "--format", "ir-json"]);
        assert!(out.status.success(), "inspect failed on {sym}: {}", String::from_utf8_lossy(&out.stderr));
        let txt = String::from_utf8_lossy(&out.stdout);
        assert!(!txt.contains("unimplemented"), "unexpected unimplemented in {sym}");
    }
    let avx2_s = avx2.to_string_lossy();
    let idx_out = run_cli(&["inspect", "--elf", &avx2_s, "--format", "brief"]);
    assert!(idx_out.status.success(), "brief failed on x64_avx2_fma.elf: {}", String::from_utf8_lossy(&idx_out.stderr));
    let sym = "avx2_memchr_kernel";
    let out = run_cli(&["inspect", "--elf", &avx2_s, "--symbol", sym, "--format", "pseudo"]);
    assert!(out.status.success(), "pseudo failed on {sym}: {}", String::from_utf8_lossy(&out.stderr));
    let txt = String::from_utf8_lossy(&out.stdout);
    assert!(!txt.contains("Unimplemented"), "unexpected Unimplemented in {sym}: {txt}");
    // End-to-end eval of both self-check drivers matches native stdout bit-for-bit up to printf@plt (0x403000).
    let e_avx2 = run_cli(&["eval", "--elf", &avx2_s, "--symbol", "main", "--reg", "mxcsr=0x1f80", "--max-steps", "50000", "--format", "json"]);
    assert!(e_avx2.status.success());
    let v_avx2: serde_json::Value = serde_json::from_slice(&e_avx2.stdout).expect("avx2 eval JSON");
    assert_eq!(v_avx2["verdict"]["address"].as_u64(), Some(0x403000), "{v_avx2}");
    assert_eq!(v_avx2["final_regs"]["rsi"].as_str(), Some("0x49"));
    assert_eq!(v_avx2["final_regs"]["rdx"].as_str(), Some("0x459454f77290d411"));

    let e_bmi = run_cli(&["eval", "--elf", &bmi_s, "--symbol", "main", "--reg", "mxcsr=0x1f80", "--max-steps", "50000", "--format", "json"]);
    assert!(e_bmi.status.success());
    let v_bmi: serde_json::Value = serde_json::from_slice(&e_bmi.stdout).expect("bmi eval JSON");
    assert_eq!(v_bmi["verdict"]["address"].as_u64(), Some(0x403000), "{v_bmi}");
    assert_eq!(v_bmi["final_regs"]["rsi"].as_str(), Some("0xfefcfef8fefc8883"));
    assert_eq!(v_bmi["final_regs"]["rdx"].as_str(), Some("0x759f99feb7af5978"));

    // Stripped binaries must also index cleanly without relying on symbol tables.
    for stripped in ["x64_bmi_vex128.stripped.elf", "x64_avx2_fma.stripped.elf"] {
        let p = dir.join(stripped);
        assert!(p.is_file(), "missing stripped fixture {}", p.display());
        let out = run_cli(&["inspect", "--elf", &p.to_string_lossy(), "--format", "brief"]);
        assert!(out.status.success(), "brief failed on {stripped}: {}", String::from_utf8_lossy(&out.stderr));
    }
}
