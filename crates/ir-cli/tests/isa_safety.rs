#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![allow(clippy::unwrap_used, reason = "integration test assertions")]
//! Round 83A — opt-in CPUID/XGETBV ISA-feature dispatch safety (`custom-ir check --isa-safety`).

#[allow(dead_code)] // The loader and link tests use the rest of the shared builder.
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

use pe_fixture::{CODE, Export, ExportTarget, PeBuilder, RuntimeFunction, Unwind};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");
static NEXT: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "r83a-{tag}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&p).expect("create tempdir");
        Self(p)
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

fn compile_elf(dir: &Path, name: &str, asm_src: &str) -> PathBuf {
    let asm = dir.join(format!("{name}.s"));
    let obj = dir.join(format!("{name}.o"));
    let elf = dir.join(format!("{name}.elf"));
    fs::write(&asm, asm_src).expect("write asm");
    let st = Command::new("cc")
        .args(["-c", "-x", "assembler", asm.to_str().unwrap(), "-o", obj.to_str().unwrap()])
        .status()
        .expect("cc assemble");
    assert!(st.success(), "assemble {name} failed");
    let st = Command::new("cc")
        .args(["-nostdlib", "-no-pie", "-Wl,-e,main_entry", obj.to_str().unwrap(), "-o", elf.to_str().unwrap()])
        .status()
        .expect("cc link");
    assert!(st.success(), "link {name} failed");
    elf
}

fn run(args: &[&str]) -> Output {
    Command::new(CLI).args(args).output().expect("run custom-ir")
}

fn run_json(elf: &Path, symbol: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let mut args = vec!["check", "--isa-safety", "--elf", elf.to_str().unwrap(), "--symbol", symbol, "--format", "json"];
    args.extend_from_slice(extra);
    let out = run(&args);
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid json ({e}) for {symbol}\nstatus={:?}\nstdout={}\nstderr={}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.code(), doc)
}

const SUITE_ASM: &str = r#"
.intel_syntax noprefix
.text
.globl main_entry
.type main_entry, @function
main_entry:
    ret

# Valid AVX2 dispatch guarding vpaddd ymm0, ymm0, ymm1 (fallback: SSE2 paddd xmm0, xmm1).
.globl valid_avx2_vpaddd
.type valid_avx2_vpaddd, @function
valid_avx2_vpaddd:
    push rbx
    xor eax, eax
    xor ecx, ecx
    cpuid
    cmp eax, 7
    jb .Lvalid_fb
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, 0x1c000000
    cmp ecx, 0x1c000000
    jne .Lvalid_fb
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne .Lvalid_fb
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz .Lvalid_fb
    vpaddd ymm0, ymm0, ymm1
    pop rbx
    ret
.Lvalid_fb:
    paddd xmm0, xmm1
    pop rbx
    ret

# Valid AVX1 dispatch guarding vpaddd xmm0, xmm0, xmm1.
.globl valid_avx_vpaddd_xmm
.type valid_avx_vpaddd_xmm, @function
valid_avx_vpaddd_xmm:
    push rbx
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, 0x1c000000
    cmp ecx, 0x1c000000
    jne .Lavx1_fb
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne .Lavx1_fb
    vpaddd xmm0, xmm0, xmm1
    pop rbx
    ret
.Lavx1_fb:
    paddd xmm0, xmm1
    pop rbx
    ret

# Valid SSE4.2 dispatch guarding crc32 eax, edi.
.globl valid_sse42_crc32
.type valid_sse42_crc32, @function
valid_sse42_crc32:
    push rbx
    mov eax, 1
    xor ecx, ecx
    cpuid
    test ecx, 0x00100000
    jz .Lcrc_fb
    xor eax, eax
    crc32 eax, edi
    pop rbx
    ret
.Lcrc_fb:
    mov eax, edi
    pop rbx
    ret

# Negative control 1: missing OSXSAVE check (checks XSAVE + AVX only).
.globl neg1_missing_osxsave
.type neg1_missing_osxsave, @function
neg1_missing_osxsave:
    push rbx
    xor eax, eax
    xor ecx, ecx
    cpuid
    cmp eax, 7
    jb .Ln1_fb
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, 0x14000000
    cmp ecx, 0x14000000
    jne .Ln1_fb
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne .Ln1_fb
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz .Ln1_fb
    vpaddd ymm0, ymm0, ymm1
    pop rbx
    ret
.Ln1_fb:
    paddd xmm0, xmm1
    pop rbx
    ret

# Negative control 2: missing XCR0[2:1] check.
.globl neg2_missing_xcr0
.type neg2_missing_xcr0, @function
neg2_missing_xcr0:
    push rbx
    xor eax, eax
    xor ecx, ecx
    cpuid
    cmp eax, 7
    jb .Ln2_fb
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, 0x1c000000
    cmp ecx, 0x1c000000
    jne .Ln2_fb
    xor ecx, ecx
    xgetbv
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz .Ln2_fb
    vpaddd ymm0, ymm0, ymm1
    pop rbx
    ret
.Ln2_fb:
    paddd xmm0, xmm1
    pop rbx
    ret

# Negative control 3: AVX-only CPU reaching AVX2 (omits CPUID.7.0:EBX[5] check).
.globl neg3_avx_only_to_avx2
.type neg3_avx_only_to_avx2, @function
neg3_avx_only_to_avx2:
    push rbx
    xor eax, eax
    xor ecx, ecx
    cpuid
    cmp eax, 7
    jb .Ln3_fb
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, 0x1c000000
    cmp ecx, 0x1c000000
    jne .Ln3_fb
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne .Ln3_fb
    mov eax, 7
    xor ecx, ecx
    cpuid
    vpaddd ymm0, ymm0, ymm1
    pop rbx
    ret
.Ln3_fb:
    paddd xmm0, xmm1
    pop rbx
    ret

# Negative control 4a: unsupported CPUID leaf (0x80000001).
.globl neg4a_unsupported_cpuid_leaf
.type neg4a_unsupported_cpuid_leaf, @function
neg4a_unsupported_cpuid_leaf:
    push rbx
    mov eax, 0x80000001
    xor ecx, ecx
    cpuid
    pop rbx
    ret

# Negative control 4b: unsupported XGETBV index (ecx = 1).
.globl neg4b_unsupported_xgetbv_index
.type neg4b_unsupported_xgetbv_index, @function
neg4b_unsupported_xgetbv_index:
    push rbx
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, 0x0c000000
    cmp ecx, 0x0c000000
    jne .Ln4b_fb
    mov ecx, 1
    xgetbv
.Ln4b_fb:
    pop rbx
    ret

# Negative control 4c: CPUID leaf 7.0 queried without checking CPUID.0:EAX >= 7.
.globl neg4c_leaf7_unchecked_max
.type neg4c_leaf7_unchecked_max, @function
neg4c_leaf7_unchecked_max:
    push rbx
    mov eax, 7
    xor ecx, ecx
    cpuid
    pop rbx
    ret

# Negative control 5: clobbered selector before CPUID.
.globl neg5_clobbered_selector
.type neg5_clobbered_selector, @function
neg5_clobbered_selector:
    push rbx
    mov eax, 1
    add eax, edi
    xor ecx, ecx
    cpuid
    pop rbx
    ret

# Negative control 6: branch bypassing the dispatch guard.
.globl neg6_bypass_guard
.type neg6_bypass_guard, @function
neg6_bypass_guard:
    push rbx
    test edi, edi
    jnz .Ln6_fast
    xor eax, eax
    xor ecx, ecx
    cpuid
    cmp eax, 7
    jb .Ln6_fb
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, 0x1c000000
    cmp ecx, 0x1c000000
    jne .Ln6_fb
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne .Ln6_fb
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz .Ln6_fb
.Ln6_fast:
    vpaddd ymm0, ymm0, ymm1
    pop rbx
    ret
.Ln6_fb:
    paddd xmm0, xmm1
    pop rbx
    ret

# Negative control 7: unguarded XGETBV.
.globl neg7_unguarded_xgetbv
.type neg7_unguarded_xgetbv, @function
neg7_unguarded_xgetbv:
    xor ecx, ecx
    xgetbv
    ret

# Negative control 8: unknown indirect exit (open CFG).
.globl neg8_open_cfg_indirect
.type neg8_open_cfg_indirect, @function
neg8_open_cfg_indirect:
    jmp rax

# Bonus refusal: unknown feature-bearing encoding (SHA).
.globl refuse_unknown_feature_sha
.type refuse_unknown_feature_sha, @function
refuse_unknown_feature_sha:
    .byte 0x0f, 0x38, 0xcc, 0xc1
    ret

# Valid guarded legacy PCLMULQDQ dispatch (modeled since Round 83B).
.globl valid_guarded_pclmulqdq
.type valid_guarded_pclmulqdq, @function
valid_guarded_pclmulqdq:
    push rbx
    mov eax, 1
    xor ecx, ecx
    cpuid
    test ecx, 2
    jz .Lpcl_fb
    .byte 0x66, 0x0f, 0x3a, 0x44, 0xc1, 0x00
.Lpcl_fb:
    pop rbx
    ret

# Bonus refusal: loop in CFG.
.globl refuse_loop
.type refuse_loop, @function
refuse_loop:
    mov eax, edi
.Lloop_hd:
    test eax, eax
    jz .Lloop_done
    dec eax
    jmp .Lloop_hd
.Lloop_done:
    ret

# Refusal: LAHF requires CPUID.80000001H:ECX[0] in 64-bit mode.
.globl refuse_lahf
.type refuse_lahf, @function
refuse_lahf:
    lahf
    ret

# Refusal: privileged HLT must not pass as BaselineSafe.
.globl refuse_hlt
.type refuse_hlt, @function
refuse_hlt:
    hlt
    ret

# Extra negative control: missing XSAVE check (checks OSXSAVE + AVX only).
.globl neg_missing_xsave
.type neg_missing_xsave, @function
neg_missing_xsave:
    push rbx
    xor eax, eax
    xor ecx, ecx
    cpuid
    cmp eax, 7
    jb .Lnxs_fb
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, 0x18000000
    cmp ecx, 0x18000000
    jne .Lnxs_fb
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne .Lnxs_fb
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz .Lnxs_fb
    vpaddd ymm0, ymm0, ymm1
    pop rbx
    ret
.Lnxs_fb:
    paddd xmm0, xmm1
    pop rbx
    ret

# Extra negative control: non-equality XCR0 check (tests != 0 instead of == 6).
.globl neg_xcr0_nonzero_only
.type neg_xcr0_nonzero_only, @function
neg_xcr0_nonzero_only:
    push rbx
    xor eax, eax
    xor ecx, ecx
    cpuid
    cmp eax, 7
    jb .Lnxn_fb
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, 0x1c000000
    cmp ecx, 0x1c000000
    jne .Lnxn_fb
    xor ecx, ecx
    xgetbv
    test eax, 6
    jz .Lnxn_fb
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz .Lnxn_fb
    vpaddd ymm0, ymm0, ymm1
    pop rbx
    ret
.Lnxn_fb:
    paddd xmm0, xmm1
    pop rbx
    ret

# Extra negative control: unguarded memory-operand CRC32 traps pre-effect before ReadMem/#GP.
.globl neg_mem_crc32_unguarded
.type neg_mem_crc32_unguarded, @function
neg_mem_crc32_unguarded:
    xor eax, eax
    crc32 eax, dword ptr [rdi]
    ret

# Extra refusal: vacuous guarded dispatch (guarded vpaddd is unreachable).
.globl refuse_vacuous_dispatch
.type refuse_vacuous_dispatch, @function
refuse_vacuous_dispatch:
    xor eax, eax
    test eax, eax
    jnz .Lvac_dead
    paddd xmm0, xmm1
    ret
.Lvac_dead:
    vpaddd ymm0, ymm0, ymm1
    ret

# Regression (Astra High #1): dead crc32 whose empty exit merges into shared `done`.
.globl vacuous_shared_done_crc32
.type vacuous_shared_done_crc32, @function
vacuous_shared_done_crc32:
    mov eax, 0
    test edi, edi
    jz .Lvsd_done
    jnz .Lvsd_done
    crc32 eax, eax
.Lvsd_done:
    mov eax, 0
    ret

# Regression (Astra Medium #3): dispatch gated on CPUID.0:EAX == 0 must be vacuous under leaf-1 premise.
.globl vacuous_cpuid0_zero_crc32
.type vacuous_cpuid0_zero_crc32, @function
vacuous_cpuid0_zero_crc32:
    push rbx
    xor eax, eax
    xor ecx, ecx
    cpuid
    test eax, eax
    jnz .Lvc0_skip
    mov eax, 1
    xor ecx, ecx
    cpuid
    test ecx, 0x00100000
    jz .Lvc0_skip
    xor eax, eax
    crc32 eax, edi
.Lvc0_skip:
    pop rbx
    ret
"#;

#[test]
fn valid_avx2_avx1_and_sse42_dispatches_prove_safe_and_non_vacuous() {
    let dir = TempDir::new("valid");
    let elf = compile_elf(dir.path(), "isa_suite", SUITE_ASM);

    // Valid AVX2 dispatch (JSON)
    let (code, doc) = run_json(&elf, "valid_avx2_vpaddd", &[]);
    assert_eq!(code, Some(0), "{doc}");
    assert_eq!(doc["format"], "custom-ir-isa-safety-v1");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 0, "{doc}");
    assert!(doc["violations"].as_array().unwrap().is_empty());
    let scope = doc["model_scope"].as_str().unwrap();
    assert!(scope.contains("declared CPUID/XGETBV feature model"), "{scope}");
    let feature_site = doc["covered_sites"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["kind"] == "feature")
        .expect("feature site");
    assert_eq!(feature_site["requirement"], "avx2");
    assert_eq!(feature_site["reachable"], true);
    assert_eq!(feature_site["reach_witness"]["decoded_flags"]["avx2"], true);
    assert_eq!(feature_site["reach_witness"]["decoded_flags"]["avx"], true);
    assert_eq!(feature_site["reach_witness"]["decoded_flags"]["osxsave"], true);
    assert_eq!(feature_site["reach_witness"]["decoded_flags"]["xsave"], true);
    assert_eq!(feature_site["reach_witness"]["decoded_flags"]["xcr0_xmm"], true);
    assert_eq!(feature_site["reach_witness"]["decoded_flags"]["xcr0_ymm"], true);
    assert!(feature_site["reach_witness"]["cpuid_0_eax"].as_u64().unwrap() >= 7);

    // Text output sanity check on valid AVX2 dispatch
    let txt_out = run(&["check", "--isa-safety", "--elf", elf.to_str().unwrap(), "--symbol", "valid_avx2_vpaddd"]);
    assert_eq!(txt_out.status.code(), Some(0));
    let txt = String::from_utf8_lossy(&txt_out.stdout);
    assert!(txt.contains("SAFE"), "{txt}");
    assert!(txt.contains("1 reachable guarded"), "{txt}");
    assert!(txt.contains("Declared premises:"), "{txt}");

    // Valid AVX1 and SSE4.2 dispatches
    let (code, doc) = run_json(&elf, "valid_avx_vpaddd_xmm", &[]);
    assert_eq!(code, Some(0), "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");

    let (code, doc) = run_json(&elf, "valid_sse42_crc32", &[]);
    assert_eq!(code, Some(0), "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");
}

#[test]
fn all_nine_negative_controls_fail_closed_with_replayed_evidence() {
    let dir = TempDir::new("neg");
    let elf = compile_elf(dir.path(), "isa_suite", SUITE_ASM);

    // 1. Missing OSXSAVE check
    let (code, doc) = run_json(&elf, "neg1_missing_osxsave", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["verdict"], "violation", "{doc}");
    let v = &doc["violations"][0];
    assert_eq!(v["kind"], "missing_osxsave", "{doc}");
    assert_eq!(v["replay_verified"], true);
    assert_eq!(v["cpu_env"]["decoded_flags"]["osxsave"], false, "{doc}");

    // 2. Missing XCR0[2:1] check
    let (code, doc) = run_json(&elf, "neg2_missing_xcr0", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["verdict"], "violation", "{doc}");
    let v = &doc["violations"][0];
    assert_eq!(v["kind"], "missing_xcr0_avx_state", "{doc}");
    assert_eq!(v["replay_verified"], true);
    let xcr0 = v["cpu_env"]["xcr0"].as_u64().expect("xcr0 in witness");
    assert_ne!((xcr0 >> 1) & 0b11, 0b11, "xcr0 witness must violate [2:1]==0b11: {doc}");

    // 3. AVX-only CPU reaching AVX2
    let (code, doc) = run_json(&elf, "neg3_avx_only_to_avx2", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["verdict"], "violation", "{doc}");
    let v = &doc["violations"][0];
    assert_eq!(v["kind"], "missing_avx2", "{doc}");
    assert_eq!(v["replay_verified"], true);
    assert_eq!(v["cpu_env"]["decoded_flags"]["avx2"], false, "{doc}");
    assert_eq!(v["cpu_env"]["decoded_flags"]["avx"], true, "{doc}");

    // 4a. Unsupported CPUID leaf (0x80000001)
    let (code, doc) = run_json(&elf, "neg4a_unsupported_cpuid_leaf", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "unsupported_cpuid_leaf", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);

    // 4b. Unsupported XGETBV index (ecx = 1)
    let (code, doc) = run_json(&elf, "neg4b_unsupported_xgetbv_index", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "unsupported_xgetbv_index", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);

    // 4c. CPUID leaf 7.0 without max basic leaf check
    let (code, doc) = run_json(&elf, "neg4c_leaf7_unchecked_max", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "cpuid_leaf7_exceeds_max_basic_leaf", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert!(doc["violations"][0]["cpu_env"]["cpuid_0_eax"].as_u64().unwrap() < 7, "{doc}");

    // 5. Clobbered selector before CPUID
    let (code, doc) = run_json(&elf, "neg5_clobbered_selector", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "unsupported_cpuid_leaf", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert!(doc["violations"][0]["cpu_env"]["entry_registers"].get("rdi").is_some(), "{doc}");

    // 6. Branch bypassing the guard (must blame the vpaddd site specifically, not cpuid/xgetbv).
    let (code, doc) = run_json(&elf, "neg6_bypass_guard", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["verdict"], "violation", "{doc}");
    let vpaddd_pc = doc["covered_sites"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["kind"] == "feature")
        .expect("vpaddd site")["pc"]
        .as_str()
        .unwrap();
    let v = &doc["violations"][0];
    assert_eq!(v["pc"].as_str(), Some(vpaddd_pc), "must report vpaddd site: {doc}");
    assert_eq!(v["kind"], "missing_osxsave", "{doc}");
    assert_eq!(v["replay_verified"], true);
    assert!(v["cpu_env"]["entry_registers"].get("rdi").is_some(), "{doc}");

    // Extra: missing XSAVE check (OSXSAVE + AVX checked)
    let (code, doc) = run_json(&elf, "neg_missing_xsave", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "missing_xsave", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert_eq!(doc["violations"][0]["cpu_env"]["decoded_flags"]["osxsave"], true, "{doc}");
    assert_eq!(doc["violations"][0]["cpu_env"]["decoded_flags"]["xsave"], false, "{doc}");

    // Extra: non-equality XCR0 check (xcr0 & 6 != 0 instead of == 6)
    let (code, doc) = run_json(&elf, "neg_xcr0_nonzero_only", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "missing_xcr0_avx_state", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    let xcr0 = doc["violations"][0]["cpu_env"]["xcr0"].as_u64().expect("xcr0 in witness");
    assert_ne!((xcr0 >> 1) & 0b11, 0, "witness should take the nonzero-but-incomplete branch: {doc}");
    assert_ne!((xcr0 >> 1) & 0b11, 0b11, "{doc}");

    // Extra: memory-operand guarded instruction traps pre-effect before ReadMem/#GP
    let (code, doc) = run_json(&elf, "neg_mem_crc32_unguarded", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "missing_sse4_2", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert_eq!(doc["violations"][0]["cpu_env"]["decoded_flags"]["sse4_2"], false, "{doc}");

    // 7. Unguarded XGETBV
    let (code, doc) = run_json(&elf, "neg7_unguarded_xgetbv", &[]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "missing_osxsave", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert_eq!(doc["violations"][0]["cpu_env"]["decoded_flags"]["osxsave"], false, "{doc}");
    assert!(
        doc["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v["kind"] == "missing_xsave" && v["replay_verified"] == true),
        "{doc}"
    );

    // 8. Unknown indirect exit (open CFG)
    let (code, doc) = run_json(&elf, "neg8_open_cfg_indirect", &[]);
    assert_eq!(code, Some(2), "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "open_cfg", "{doc}");
}

#[test]
fn refusals_help_and_budget_exhaustion_never_report_safe() {
    let dir = TempDir::new("refuse");
    let elf = compile_elf(dir.path(), "isa_suite", SUITE_ASM);

    // 9. Solver-budget exhaustion on a function whose traps require solving.
    let (code, doc) = run_json(&elf, "neg6_bypass_guard", &["--max-ticks", "1"]);
    assert_eq!(code, Some(2), "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "solver_unknown", "{doc}");
    let detail = doc["detail"].as_str().unwrap_or("");
    assert!(detail.contains("tick") || detail.contains("budget"), "expected budget-exhaustion detail: {doc}");

    // Unknown feature-bearing encoding (SHA)
    let (code, doc) = run_json(&elf, "refuse_unknown_feature_sha", &[]);
    assert_eq!(code, Some(2), "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "unsupported_feature_encoding", "{doc}");

    // LAHF (64-bit feature-gated) and HLT (privileged) must be refused, never BaselineSafe.
    let (code, doc) = run_json(&elf, "refuse_lahf", &[]);
    assert_eq!(code, Some(2), "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "unsupported_feature_encoding", "{doc}");

    let (code, doc) = run_json(&elf, "refuse_hlt", &[]);
    assert_eq!(code, Some(2), "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "unsupported_feature_encoding", "{doc}");

    // Vacuous guarded dispatch (0/1 reachable) must refuse as unknown/vacuous_dispatch, never safe.
    let (code, doc) = run_json(&elf, "refuse_vacuous_dispatch", &[]);
    assert_eq!(code, Some(2), "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "vacuous_dispatch", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 0, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 1, "{doc}");

    // Astra High #1 regression: shared `done` destination must NOT witness dead crc32.
    let (code, doc) = run_json(&elf, "vacuous_shared_done_crc32", &[]);
    assert_eq!(code, Some(2), "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "vacuous_dispatch", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 0, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 1, "{doc}");

    // Astra Medium #3 regression: CPUID.0:EAX == 0 path is inconsistent with declared leaf-1 premise.
    let (code, doc) = run_json(&elf, "vacuous_cpuid0_zero_crc32", &[]);
    assert_eq!(code, Some(2), "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "vacuous_dispatch", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 0, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 1, "{doc}");

    // Astra Low #5 regression: `check --isa-safety --help` exits 0 and prints usage.
    let isa_help = run(&["check", "--isa-safety", "--help"]);
    assert_eq!(isa_help.status.code(), Some(0), "{}", String::from_utf8_lossy(&isa_help.stderr));
    assert!(String::from_utf8_lossy(&isa_help.stdout).contains("--isa-safety"));

    // Flag-position check: `--elf --isa-safety` must NOT enter --isa-safety mode.
    let non_isa = run(&["check", "--elf", "--isa-safety"]);
    let non_isa_err = String::from_utf8_lossy(&non_isa.stderr);
    assert!(!non_isa_err.contains("cannot be used with --isa-safety"), "{non_isa_err}");
    assert_eq!(non_isa.status.code(), Some(2));

    // Merged Wave 4: Round 83B models legacy PCLMULQDQ, so the guarded dispatch
    // proves SAFE with the accelerated site confirmed reachable.
    let (code, doc) = run_json(&elf, "valid_guarded_pclmulqdq", &[]);
    assert_eq!(code, Some(0), "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");

    // Loop refused
    let (code, doc) = run_json(&elf, "refuse_loop", &[]);
    assert_eq!(code, Some(2), "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "loop_not_bounded", "{doc}");

    // Help mentions --isa-safety
    let help = run(&["check", "--help"]);
    assert_eq!(help.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&help.stdout).contains("--isa-safety"));

    // Incompatible flags rejected
    let bad = run(&["check", "--isa-safety", "--elf", elf.to_str().unwrap(), "--symbol", "valid_avx2_vpaddd", "--ram"]);
    assert_eq!(bad.status.code(), Some(2));
}

// Valid AVX2 CPUID/XGETBV dispatch guarding `vpaddd ymm0, ymm0, ymm1` with
// SSE2 `paddd xmm0, xmm1` fallback (Win64/SysV register-clean).
const PE_VALID_AVX2: &[u8] = &[
    0x53,                               // push rbx
    0x31, 0xc0,                         // xor eax, eax
    0x31, 0xc9,                         // xor ecx, ecx
    0x0f, 0xa2,                         // cpuid
    0x83, 0xf8, 0x07,                   // cmp eax, 7
    0x72, 0x3b,                         // jb fallback
    0xb8, 0x01, 0x00, 0x00, 0x00,       // mov eax, 1
    0x31, 0xc9,                         // xor ecx, ecx
    0x0f, 0xa2,                         // cpuid
    0x81, 0xe1, 0x00, 0x00, 0x00, 0x1c, // and ecx, 0x1c000000
    0x81, 0xf9, 0x00, 0x00, 0x00, 0x1c, // cmp ecx, 0x1c000000
    0x75, 0x24,                         // jne fallback
    0x31, 0xc9,                         // xor ecx, ecx
    0x0f, 0x01, 0xd0,                   // xgetbv
    0x83, 0xe0, 0x06,                   // and eax, 6
    0x83, 0xf8, 0x06,                   // cmp eax, 6
    0x75, 0x17,                         // jne fallback
    0xb8, 0x07, 0x00, 0x00, 0x00,       // mov eax, 7
    0x31, 0xc9,                         // xor ecx, ecx
    0x0f, 0xa2,                         // cpuid
    0xf7, 0xc3, 0x20, 0x00, 0x00, 0x00, // test ebx, 0x20
    0x74, 0x06,                         // je fallback
    0xc5, 0xfd, 0xfe, 0xc1,             // vpaddd ymm0, ymm0, ymm1
    0x5b,                               // pop rbx
    0xc3,                               // ret
    0x66, 0x0f, 0xfe, 0xc1,             // fallback: paddd xmm0, xmm1
    0x5b,                               // pop rbx
    0xc3,                               // ret
];

// Guard-bypass AVX2 dispatch keyed on Win64 first argument `ecx`.
const PE_BYPASS_AVX2: &[u8] = &[
    0x53,                               // push rbx
    0x85, 0xc9,                         // test ecx, ecx
    0x75, 0x40,                         // jne fast
    0x31, 0xc0,                         // xor eax, eax
    0x31, 0xc9,                         // xor ecx, ecx
    0x0f, 0xa2,                         // cpuid
    0x83, 0xf8, 0x07,                   // cmp eax, 7
    0x72, 0x3b,                         // jb fallback
    0xb8, 0x01, 0x00, 0x00, 0x00,       // mov eax, 1
    0x31, 0xc9,                         // xor ecx, ecx
    0x0f, 0xa2,                         // cpuid
    0x81, 0xe1, 0x00, 0x00, 0x00, 0x1c, // and ecx, 0x1c000000
    0x81, 0xf9, 0x00, 0x00, 0x00, 0x1c, // cmp ecx, 0x1c000000
    0x75, 0x24,                         // jne fallback
    0x31, 0xc9,                         // xor ecx, ecx
    0x0f, 0x01, 0xd0,                   // xgetbv
    0x83, 0xe0, 0x06,                   // and eax, 6
    0x83, 0xf8, 0x06,                   // cmp eax, 6
    0x75, 0x17,                         // jne fallback
    0xb8, 0x07, 0x00, 0x00, 0x00,       // mov eax, 7
    0x31, 0xc9,                         // xor ecx, ecx
    0x0f, 0xa2,                         // cpuid
    0xf7, 0xc3, 0x20, 0x00, 0x00, 0x00, // test ebx, 0x20
    0x74, 0x06,                         // je fallback
    0xc5, 0xfd, 0xfe, 0xc1,             // fast: vpaddd ymm0, ymm0, ymm1
    0x5b,                               // pop rbx
    0xc3,                               // ret
    0x66, 0x0f, 0xfe, 0xc1,             // fallback: paddd xmm0, xmm1
    0x5b,                               // pop rbx
    0xc3,                               // ret
];

fn build_pe_dispatch(dir: &Path) -> (PathBuf, u64, u64) {
    let valid_rva = 0x1000u32;
    let bypass_rva = 0x1060u32;
    let valid_end = valid_rva + PE_VALID_AVX2.len() as u32;
    let bypass_end = bypass_rva + PE_BYPASS_AVX2.len() as u32;
    let mut text = vec![0xccu8; (bypass_end - valid_rva) as usize];
    text[..PE_VALID_AVX2.len()].copy_from_slice(PE_VALID_AVX2);
    let bypass_off = (bypass_rva - valid_rva) as usize;
    text[bypass_off..bypass_off + PE_BYPASS_AVX2.len()].copy_from_slice(PE_BYPASS_AVX2);

    let mut pe = PeBuilder::new(false);
    pe.entry = valid_rva;
    pe.exports = vec![
        Export { name: Some("valid_avx2_vpaddd"), ordinal: 1, target: ExportTarget::Code(valid_rva) },
        Export { name: Some("bypass_avx2_vpaddd"), ordinal: 2, target: ExportTarget::Code(bypass_rva) },
    ];
    pe.runtime_functions = vec![
        RuntimeFunction { code: valid_rva..valid_end, unwind: Unwind::Info(&[1, 1, 1, 0, 1, 0x30, 0, 0]) },
        RuntimeFunction { code: bypass_rva..bypass_end, unwind: Unwind::Info(&[1, 1, 1, 0, 1, 0x30, 0, 0]) },
    ];
    pe.section(".text", valid_rva, 0x1000, CODE, text);

    let path = dir.join("isa_dispatch.exe");
    fs::write(&path, pe.build()).expect("write PE fixture");
    (path, pe_fixture::IMAGE_BASE + u64::from(valid_rva), pe_fixture::IMAGE_BASE + u64::from(bypass_rva))
}

fn run_json_args(args: &[&str]) -> (Option<i32>, Value) {
    let out = run(args);
    let doc: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid json ({e}) for {args:?}\nstatus={:?}\nstdout={}\nstderr={}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out.status.code(), doc)
}

#[test]
fn pe_dispatch_entry_and_emit_ir_smoke() {
    let dir = TempDir::new("pe");
    let (pe, valid_va, bypass_va) = build_pe_dispatch(dir.path());
    let pe_str = pe.to_str().unwrap();

    // Valid PE32+ AVX2 dispatch via --symbol.
    let (code, doc) = run_json_args(&["check", "--isa-safety", "--pe", pe_str, "--symbol", "valid_avx2_vpaddd", "--format", "json"]);
    assert_eq!(code, Some(0), "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 0, "{doc}");

    // Guard-bypass PE32+ AVX2 dispatch via --symbol with replayed Win64 rcx witness.
    let (code, doc) = run_json_args(&["check", "--isa-safety", "--pe", pe_str, "--symbol", "bypass_avx2_vpaddd", "--format", "json"]);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["verdict"], "violation", "{doc}");
    let v = &doc["violations"][0];
    assert_eq!(v["pc"], "0x1400010a5", "{doc}");
    assert_eq!(v["kind"], "missing_osxsave", "{doc}");
    assert_eq!(v["replay_verified"], true, "{doc}");
    assert!(v["cpu_env"]["entry_registers"].get("rcx").is_some(), "{doc}");

    // Address-selected --entry with --emit-ir (JSON) on valid PE32+ dispatch.
    let valid_entry = format!("{valid_va:#x}");
    let (code, doc) = run_json_args(&["check", "--isa-safety", "--pe", pe_str, "--entry", &valid_entry, "--emit-ir", "--format", "json"]);
    assert_eq!(code, Some(0), "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["entry_pc"], valid_entry, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");
    let ir = doc["lifted_ir"].as_str().expect("lifted_ir present with --emit-ir");
    assert!(
        ir.contains("bb0")
            && ir.contains("trap[4104]")
            && ir.contains("trap[4105]")
            && ir.contains(": bv256 = lane_map[bv32, add]"),
        "expected feature-guarded AVX2 IR: {ir}"
    );

    // Address-selected --entry with --emit-ir (text) on PE32+ bypass dispatch.
    let bypass_entry = format!("{bypass_va:#x}");
    let txt_out = run(&["check", "--isa-safety", "--pe", pe_str, "--entry", &bypass_entry, "--emit-ir"]);
    assert_eq!(txt_out.status.code(), Some(1));
    let txt = String::from_utf8_lossy(&txt_out.stdout);
    assert!(txt.contains("VIOLATION") && txt.contains("0x1400010a5"), "{txt}");
    assert!(
        txt.contains("bb0")
            && txt.contains("trap[4104]")
            && txt.contains("trap[4105]")
            && txt.contains(": bv256 = lane_map[bv32, add]"),
        "{txt}"
    );
}
