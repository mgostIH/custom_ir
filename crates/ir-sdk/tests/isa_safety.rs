#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![allow(clippy::unwrap_used, reason = "integration test assertions")]
//! Opt-in CPUID/XGETBV ISA-feature dispatch safety (typed SDK admission).

#[allow(dead_code)] // The loader and link tests use the rest of the shared builder.
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

use object::{Object, ObjectSection, ObjectSymbol};
use pe_fixture::{CODE, Export, ExportTarget, PeBuilder, RuntimeFunction, Unwind};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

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
        .args([
            "-c",
            "-x",
            "assembler",
            asm.to_str().unwrap(),
            "-o",
            obj.to_str().unwrap(),
        ])
        .status()
        .expect("cc assemble");
    assert!(st.success(), "assemble {name} failed");
    let st = Command::new("cc")
        .args([
            "-nostdlib",
            "-no-pie",
            "-Wl,-e,main_entry",
            obj.to_str().unwrap(),
            "-o",
            elf.to_str().unwrap(),
        ])
        .status()
        .expect("cc link");
    assert!(st.success(), "link {name} failed");
    elf
}
use ir_sdk::{
    Elf64, Pe64, Program,
    check::{
        IsaCheckOptions,
        Outcome::{self, *},
        check_isa_safety_image,
    },
    options::IsaEmitPolicy,
};
fn check(path: &Path, selector: Selector<'_>, opts: IsaCheckOptions) -> (Outcome, Value) {
    let policy = match selector {
        Selector::Symbol(_) => IsaEmitPolicy::OmitIr,
        Selector::Address(_) => IsaEmitPolicy::EmitIr,
    };
    fn selected<T: ir_sdk::target::Target>(
        p: &Program<T>,
        sel: Selector<'_>,
    ) -> ir_core::provenance::Address {
        match sel {
            Selector::Address(pc) => ir_core::provenance::Address {
                pc,
                context: arch_common::registers::x86::LONG,
            },
            Selector::Symbol(name) => p.function_by_name(name).expect("dispatcher").address(),
        }
    }
    let verdict = if path.extension().is_some_and(|e| e == "exe") {
        let program = Program::<Pe64>::open_pe(path).expect("PE");
        check_isa_safety_image(program.image(), selected(&program, selector), opts, policy)
    } else {
        let program = Program::<Elf64>::open_elf(path).expect("ELF");
        check_isa_safety_image(program.image(), selected(&program, selector), opts, policy)
    }
    .expect("bounded ISA analysis");
    (
        verdict.outcome(),
        serde_json::to_value(verdict.report()).expect("typed evidence"),
    )
}
#[derive(Clone, Copy)]
enum Selector<'a> {
    Symbol(&'a str),
    Address(u64),
}
fn inspect(path: &Path, name: &str) -> (Outcome, Value) {
    check(path, Selector::Symbol(name), IsaCheckOptions::default())
}
const SUITE_ASM: &str = r#"
.intel_syntax noprefix
.text
.globl main_entry
.type main_entry, @function
main_entry:
    ret

# Self-contained dispatch functions with a single saved nonvolatile register
# can be copied into a PE with the same unwind description.
.macro begin name
.globl \name
.type \name, @function
\name:
    push rbx
.endm
.macro finish name
9:
    pop rbx
    ret
    .size \name, .-\name
.endm
.macro avx mask=0x1c000000
    mov eax, 1
    xor ecx, ecx
    cpuid
    and ecx, \mask
    cmp ecx, \mask
    jne 9f
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    jne 9f
.endm
.macro leaf7 mask
    xor eax, eax
    cpuid
    cmp eax, 7
    jb 9f
    mov eax, 7
    xor ecx, ecx
    cpuid
    and ebx, \mask
    cmp ebx, \mask
    jne 9f
.endm

# SSE2 fallback. Optional bypass uses the ABI's first integer argument.
.macro avx2_dispatch name, bypass
    begin \name
.ifnb \bypass
    test \bypass, \bypass
    jnz 8f
.endif
    xor eax, eax
    xor ecx, ecx
    cpuid
    cmp eax, 7
    jb 9f
    avx
    mov eax, 7
    xor ecx, ecx
    cpuid
    test ebx, 0x20
    jz 9f
8:
\name\().vpaddd:
    vpaddd ymm0, ymm0, ymm1
    pop rbx
    ret
9:
    paddd xmm0, xmm1
    finish \name
.endm
avx2_dispatch valid_avx2_vpaddd
avx2_dispatch neg6_bypass_guard, edi
avx2_dispatch bypass_avx2_vpaddd, ecx

begin safe_avx
    avx
    vmovdqu ymm0, ymm1
    vxorps ymm0, ymm0, ymm2
    vzeroupper
    finish safe_avx

# Same VADDSD Code and complete AVX guard, but only L=0 is portable.
begin safe_scalar_avx
    avx
    .byte 0xc5, 0xfb, 0x58, 0xc0
    .byte 0xc4, 0xe1, 0x7b, 0x58, 0xc0
    finish safe_scalar_avx

begin refuse_scalar_c5
    avx
    .byte 0xc5, 0xff, 0x58, 0xc0
    finish refuse_scalar_c5

begin refuse_scalar_c4
    avx
    .byte 0xc4, 0xe1, 0x7f, 0x58, 0xc0
    finish refuse_scalar_c4

begin safe_avx2
    leaf7 0x20
    avx
    vmovdqu ymm0, ymmword ptr [rip + 8f]
    vpaddd ymm0, ymm0, ymm1
    vpblendd xmm0, xmm0, xmm2, 3
    vzeroupper
9:
    pop rbx
    ret
8:
    .long 1, 2, 3, 4, 5, 6, 7, 8
    .size safe_avx2, .-safe_avx2

begin safe_fma
    avx 0x1c001000
    vfmadd132ss xmm0, xmm1, xmm2
    vzeroupper
    finish safe_fma

begin safe_bmi
    leaf7 0x108
    andn eax, r8d, r9d
    shrx eax, eax, r10d
    tzcnt eax, eax
    finish safe_bmi

begin safe_sse41
    mov eax, 1
    cpuid
    test ecx, 0x80000
    jz 9f
    ptest xmm0, xmm1
    setne al
    finish safe_sse41

begin safe_sse3_popcnt
    mov eax, 1
    cpuid
    and ecx, 0x800001
    cmp ecx, 0x800001
    jne 9f
    movddup xmm0, xmm1
    popcnt eax, r8d
    finish safe_sse3_popcnt

begin missing_avx
    avx 0x0c000000
    vzeroupper
    finish missing_avx

begin missing_fma
    avx
    vfmadd132ss xmm0, xmm1, xmm2
    finish missing_fma

begin missing_bmi1
    leaf7 0x100
    andn eax, r8d, r9d
    finish missing_bmi1

begin missing_bmi2
    leaf7 0x08
    shrx eax, r8d, r9d
    finish missing_bmi2

begin missing_avx2_xmm
    leaf7 0x08
    avx
    vpblendd xmm0, xmm1, xmm2, 3
    finish missing_avx2_xmm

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
    .size neg1_missing_osxsave, .-neg1_missing_osxsave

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
    .size neg2_missing_xcr0, .-neg2_missing_xcr0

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

.globl refuse_evex
.type refuse_evex, @function
refuse_evex:
    vaddps zmm0, zmm1, zmm2
    ret

.globl refuse_lzcnt
.type refuse_lzcnt, @function
refuse_lzcnt:
    lzcnt eax, ecx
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
    let (code, doc) = inspect(&elf, "valid_avx2_vpaddd");
    assert_eq!(code, Holds, "{doc}");
    assert_eq!(doc["format"], "custom-ir-isa-safety-v1");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 0, "{doc}");
    assert!(doc["violations"].as_array().unwrap().is_empty());
    let scope = doc["model_scope"].as_str().unwrap();
    assert!(
        scope.contains("declared CPUID/XGETBV feature model"),
        "{scope}"
    );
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
    assert_eq!(
        feature_site["reach_witness"]["decoded_flags"]["osxsave"],
        true
    );
    assert_eq!(
        feature_site["reach_witness"]["decoded_flags"]["xsave"],
        true
    );
    assert_eq!(
        feature_site["reach_witness"]["decoded_flags"]["xcr0_xmm"],
        true
    );
    assert_eq!(
        feature_site["reach_witness"]["decoded_flags"]["xcr0_ymm"],
        true
    );
    assert!(
        feature_site["reach_witness"]["cpuid_0_eax"]
            .as_u64()
            .unwrap()
            >= 7
    );

    // Valid AVX1 and SSE4.2 dispatches
    let (code, doc) = inspect(&elf, "valid_avx_vpaddd_xmm");
    assert_eq!(code, Holds, "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");

    let (code, doc) = inspect(&elf, "valid_sse42_crc32");
    assert_eq!(code, Holds, "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");
}

#[test]
fn all_nine_negative_controls_fail_closed_with_replayed_evidence() {
    let dir = TempDir::new("neg");
    let elf = compile_elf(dir.path(), "isa_suite", SUITE_ASM);

    // 1. Missing OSXSAVE check
    let (code, doc) = inspect(&elf, "neg1_missing_osxsave");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(doc["verdict"], "violation", "{doc}");
    let v = &doc["violations"][0];
    assert_eq!(v["kind"], "missing_osxsave", "{doc}");
    assert_eq!(v["replay_verified"], true);
    assert_eq!(v["cpu_env"]["decoded_flags"]["osxsave"], false, "{doc}");

    // 2. Missing XCR0[2:1] check
    let (code, doc) = inspect(&elf, "neg2_missing_xcr0");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(doc["verdict"], "violation", "{doc}");
    let v = &doc["violations"][0];
    assert_eq!(v["kind"], "missing_xcr0_avx_state", "{doc}");
    assert_eq!(v["replay_verified"], true);
    let xcr0 = v["cpu_env"]["xcr0"].as_u64().expect("xcr0 in witness");
    assert_ne!(
        (xcr0 >> 1) & 0b11,
        0b11,
        "xcr0 witness must violate [2:1]==0b11: {doc}"
    );

    // 3. AVX-only CPU reaching AVX2
    let (code, doc) = inspect(&elf, "neg3_avx_only_to_avx2");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(doc["verdict"], "violation", "{doc}");
    let v = &doc["violations"][0];
    assert_eq!(v["kind"], "missing_avx2", "{doc}");
    assert_eq!(v["replay_verified"], true);
    assert_eq!(v["cpu_env"]["decoded_flags"]["avx2"], false, "{doc}");
    assert_eq!(v["cpu_env"]["decoded_flags"]["avx"], true, "{doc}");

    // 4a. Unsupported CPUID leaf (0x80000001)
    let (code, doc) = inspect(&elf, "neg4a_unsupported_cpuid_leaf");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(
        doc["violations"][0]["kind"], "unsupported_cpuid_leaf",
        "{doc}"
    );
    assert_eq!(doc["violations"][0]["replay_verified"], true);

    // 4b. Unsupported XGETBV index (ecx = 1)
    let (code, doc) = inspect(&elf, "neg4b_unsupported_xgetbv_index");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(
        doc["violations"][0]["kind"], "unsupported_xgetbv_index",
        "{doc}"
    );
    assert_eq!(doc["violations"][0]["replay_verified"], true);

    // 4c. CPUID leaf 7.0 without max basic leaf check
    let (code, doc) = inspect(&elf, "neg4c_leaf7_unchecked_max");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(
        doc["violations"][0]["kind"], "cpuid_leaf7_exceeds_max_basic_leaf",
        "{doc}"
    );
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert!(
        doc["violations"][0]["cpu_env"]["cpuid_0_eax"]
            .as_u64()
            .unwrap()
            < 7,
        "{doc}"
    );

    // 5. Clobbered selector before CPUID
    let (code, doc) = inspect(&elf, "neg5_clobbered_selector");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(
        doc["violations"][0]["kind"], "unsupported_cpuid_leaf",
        "{doc}"
    );
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert!(
        doc["violations"][0]["cpu_env"]["entry_registers"]
            .get("rdi")
            .is_some(),
        "{doc}"
    );

    // 6. Branch bypassing the guard (must blame the vpaddd site specifically, not cpuid/xgetbv).
    let (code, doc) = inspect(&elf, "neg6_bypass_guard");
    assert_eq!(code, Refuted, "{doc}");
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
    assert_eq!(
        v["pc"].as_str(),
        Some(vpaddd_pc),
        "must report vpaddd site: {doc}"
    );
    assert_eq!(v["kind"], "missing_osxsave", "{doc}");
    assert_eq!(v["replay_verified"], true);
    assert!(
        v["cpu_env"]["entry_registers"].get("rdi").is_some(),
        "{doc}"
    );

    // Extra: missing XSAVE check (OSXSAVE + AVX checked)
    let (code, doc) = inspect(&elf, "neg_missing_xsave");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "missing_xsave", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert_eq!(
        doc["violations"][0]["cpu_env"]["decoded_flags"]["osxsave"], true,
        "{doc}"
    );
    assert_eq!(
        doc["violations"][0]["cpu_env"]["decoded_flags"]["xsave"], false,
        "{doc}"
    );

    // Extra: non-equality XCR0 check (xcr0 & 6 != 0 instead of == 6)
    let (code, doc) = inspect(&elf, "neg_xcr0_nonzero_only");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(
        doc["violations"][0]["kind"], "missing_xcr0_avx_state",
        "{doc}"
    );
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    let xcr0 = doc["violations"][0]["cpu_env"]["xcr0"]
        .as_u64()
        .expect("xcr0 in witness");
    assert_ne!(
        (xcr0 >> 1) & 0b11,
        0,
        "witness should take the nonzero-but-incomplete branch: {doc}"
    );
    assert_ne!((xcr0 >> 1) & 0b11, 0b11, "{doc}");

    // Extra: memory-operand guarded instruction traps pre-effect before ReadMem/#GP
    let (code, doc) = inspect(&elf, "neg_mem_crc32_unguarded");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "missing_sse4_2", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert_eq!(
        doc["violations"][0]["cpu_env"]["decoded_flags"]["sse4_2"], false,
        "{doc}"
    );

    // 7. Unguarded XGETBV
    let (code, doc) = inspect(&elf, "neg7_unguarded_xgetbv");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(doc["violations"][0]["kind"], "missing_osxsave", "{doc}");
    assert_eq!(doc["violations"][0]["replay_verified"], true);
    assert_eq!(
        doc["violations"][0]["cpu_env"]["decoded_flags"]["osxsave"], false,
        "{doc}"
    );
    assert!(
        doc["violations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v["kind"] == "missing_xsave" && v["replay_verified"] == true),
        "{doc}"
    );

    // 8. Unknown indirect exit (open CFG)
    let (code, doc) = inspect(&elf, "neg8_open_cfg_indirect");
    assert_eq!(code, Unknown, "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "open_cfg", "{doc}");
}

#[test]
fn refusals_and_budget_exhaustion_never_report_safe() {
    let dir = TempDir::new("refuse");
    let elf = compile_elf(dir.path(), "isa_suite", SUITE_ASM);

    // 9. Solver-budget exhaustion on a function whose traps require solving.
    let (code, doc) = check(
        &elf,
        Selector::Symbol("neg6_bypass_guard"),
        IsaCheckOptions {
            limits: ir_sat::path::Limits {
                max_ticks: 1,
                ..Default::default()
            },
            ..Default::default()
        },
    );
    assert_eq!(code, Unknown, "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "solver_unknown", "{doc}");
    let detail = doc["detail"].as_str().unwrap_or("");
    assert!(
        detail.contains("tick") || detail.contains("budget"),
        "expected budget-exhaustion detail: {doc}"
    );

    for (symbol, prefix) in [
        ("refuse_unknown_feature_sha", "Sha"),
        ("refuse_evex", "EVEX_"),
        ("refuse_lzcnt", "Lzcnt_"),
        ("refuse_lahf", "Lahf"),
        ("refuse_hlt", "Hlt"),
    ] {
        let (code, doc) = inspect(&elf, symbol);
        assert_eq!(code, Unknown, "{doc}");
        assert_eq!(doc["verdict"], "unknown", "{doc}");
        assert_eq!(
            doc["refusal_reason"], "unsupported_feature_encoding",
            "{doc}"
        );
        assert!(
            doc["unsupported_sites"][0]["code"]
                .as_str()
                .unwrap()
                .starts_with(prefix),
            "{doc}"
        );
    }

    // Vacuous guarded dispatch (0/1 reachable) must refuse as unknown/vacuous_dispatch, never safe.
    let (code, doc) = inspect(&elf, "refuse_vacuous_dispatch");
    assert_eq!(code, Unknown, "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "vacuous_dispatch", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 0, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 1, "{doc}");

    // Astra High #1 regression: shared `done` destination must NOT witness dead crc32.
    let (code, doc) = inspect(&elf, "vacuous_shared_done_crc32");
    assert_eq!(code, Unknown, "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "vacuous_dispatch", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 0, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 1, "{doc}");

    // Astra Medium #3 regression: CPUID.0:EAX == 0 path is inconsistent with declared leaf-1 premise.
    let (code, doc) = inspect(&elf, "vacuous_cpuid0_zero_crc32");
    assert_eq!(code, Unknown, "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "vacuous_dispatch", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 0, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 1, "{doc}");

    // Merged Wave 4: Round 83B models legacy PCLMULQDQ, so the guarded dispatch
    // proves SAFE with the accelerated site confirmed reachable.
    let (code, doc) = inspect(&elf, "valid_guarded_pclmulqdq");
    assert_eq!(code, Holds, "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");

    // Loop refused
    let (code, doc) = inspect(&elf, "refuse_loop");
    assert_eq!(code, Unknown, "{doc}");
    assert_eq!(doc["verdict"], "unknown", "{doc}");
    assert_eq!(doc["refusal_reason"], "loop_not_bounded", "{doc}");
}

// Copy the same relocation-free instruction streams into both formats rather
// than maintaining a second hand-encoded set of opcodes and branch offsets.
fn build_pe_dispatch(dir: &Path, elf: &Path, names: &[&str]) -> (PathBuf, BTreeMap<String, u64>) {
    let bytes = fs::read(elf).unwrap();
    let image = object::File::parse(&*bytes).unwrap();
    let section = image.section_by_name(".text").unwrap();
    let mut pe = PeBuilder::new(false);
    pe.entry = pe_fixture::ENTRY_RVA;
    let mut text = Vec::new();
    let mut addresses = BTreeMap::new();
    for (index, &name) in names.iter().enumerate() {
        let symbol = image.symbol_by_name(name).unwrap();
        let body = section
            .data_range(symbol.address(), symbol.size())
            .unwrap()
            .unwrap();
        assert_eq!(
            body.first(),
            Some(&0x53),
            "{name} needs a push rbx prologue"
        );
        text.resize(text.len().next_multiple_of(32), 0xcc);
        let start = pe.entry + text.len() as u32;
        text.extend_from_slice(body);
        // Rebase the export and its assembly labels with the same placement.
        let va = pe_fixture::IMAGE_BASE + u64::from(start);
        let range = symbol.address()..symbol.address() + symbol.size();
        for sym in image.symbols() {
            if sym.section_index() == Some(section.index()) && range.contains(&sym.address()) {
                addresses.insert(
                    sym.name().unwrap().to_owned(),
                    va + (sym.address() - range.start),
                );
            }
        }
        pe.exports.push(Export {
            name: Some(name),
            ordinal: index as u32 + 1,
            target: ExportTarget::Code(start),
        });
        pe.runtime_functions.push(RuntimeFunction {
            code: start..start + body.len() as u32,
            unwind: Unwind::Info(&[1, 1, 1, 0, 1, 0x30, 0, 0]),
        });
    }
    pe.section(".text", pe.entry, 0x1000, CODE, text);
    let path = dir.join("isa_dispatch.exe");
    fs::write(&path, pe.build()).expect("write PE fixture");
    (path, addresses)
}

#[test]
fn compiler_dispatches_are_safe_and_reachable_on_elf_and_pe() {
    let cases = [
        (
            "safe_avx",
            &[("vmovdqu", "avx"), ("vxorps", "avx"), ("vzeroupper", "avx")][..],
        ),
        ("safe_scalar_avx", &[("vaddsd", "avx"), ("vaddsd", "avx")]),
        (
            "safe_avx2",
            &[
                ("vmovdqu", "avx"),
                ("vpaddd", "avx2"),
                ("vpblendd", "avx2"),
                ("vzeroupper", "avx"),
            ],
        ),
        ("safe_fma", &[("vfmadd132ss", "fma"), ("vzeroupper", "avx")]),
        (
            "safe_bmi",
            &[("andn", "bmi1"), ("shrx", "bmi2"), ("tzcnt", "bmi1")],
        ),
        ("safe_sse41", &[("ptest", "sse4_1")]),
        (
            "safe_sse3_popcnt",
            &[("movddup", "sse3"), ("popcnt", "popcnt")],
        ),
    ];
    let dir = TempDir::new("dispatch");
    let elf = compile_elf(dir.path(), "isa_suite", SUITE_ASM);
    let names: Vec<_> = cases.iter().map(|c| c.0).collect();
    let (pe, _) = build_pe_dispatch(dir.path(), &elf, &names);
    for (kind, path) in [("elf", &elf), ("pe", &pe)] {
        for (name, expected) in cases {
            let (rc, doc) = inspect(path, name);
            assert_eq!(rc, Holds, "{kind} {name}: {doc}");
            assert_eq!(doc["verdict"], "safe", "{doc}");
            assert_eq!(doc["guarded_sites"], expected.len(), "{doc}");
            assert_eq!(doc["reachable_guarded_sites"], expected.len(), "{doc}");
            assert_eq!(doc["vacuous_guarded_sites"], 0, "{doc}");
            let fp = matches!(name, "safe_fma" | "safe_scalar_avx");
            assert_eq!(
                doc["model_scope"].as_str().unwrap().contains("MXCSR"),
                fp,
                "{doc}"
            );
            assert_eq!(
                doc["declared_premises"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|p| p.as_str().unwrap().contains("MXCSR & !0x603f == 0x1f80")),
                fp,
                "{doc}"
            );
            let sites = doc["covered_sites"].as_array().unwrap();
            assert!(
                sites
                    .iter()
                    .any(|s| s["code"] == "Cpuid" && s["mnemonic"] == "cpuid")
            );
            let features = sites.iter().filter(|s| s["kind"] == "feature");
            for (site, &(mnemonic, req)) in features.zip(expected) {
                assert_eq!(site["mnemonic"], mnemonic, "{doc}");
                assert_eq!(site["requirement"], req, "{doc}");
                assert_eq!(site["reachable"], true, "{doc}");
                assert_eq!(site["reach_witness"]["decoded_flags"][req], true, "{doc}");
                assert_eq!(
                    site["reach_witness"]["entry_registers"]["mxcsr"].is_string(),
                    fp,
                    "{doc}"
                );
                assert!(site["pc"].as_str().unwrap().starts_with("0x"), "{doc}");
                if mnemonic == "vzeroupper" {
                    assert_eq!(site["code"], "VEX_Vzeroupper");
                } else if mnemonic == "vmovdqu" {
                    assert_eq!(site["code"], "VEX_Vmovdqu_ymm_ymmm256");
                }
            }
        }
    }
}

#[test]
fn guarded_scalar_vex_l1_is_unsupported_on_elf_and_pe() {
    let dir = TempDir::new("vex-length");
    let elf = compile_elf(dir.path(), "isa_suite", SUITE_ASM);
    let names = ["refuse_scalar_c4", "refuse_scalar_c5"];
    let (pe, _) = build_pe_dispatch(dir.path(), &elf, &names);
    for (kind, path) in [("elf", &elf), ("pe", &pe)] {
        for name in names {
            let (rc, doc) = inspect(path, name);
            assert_eq!(rc, Unknown, "{kind} {name}: {doc}");
            assert_eq!(doc["verdict"], "unknown", "{doc}");
            assert_eq!(
                doc["refusal_reason"], "unsupported_feature_encoding",
                "{doc}"
            );
            assert_eq!(
                doc["unsupported_sites"][0]["code"], "VEX_Vaddsd_xmm_xmm_xmmm64",
                "{doc}"
            );
            assert_eq!(doc["guarded_sites"], 0, "{doc}");
        }
    }
}

#[test]
fn missing_prerequisites_replay_at_the_exact_elf_and_pe_instruction() {
    let cases = [
        ("missing_avx", "vzeroupper", "missing_avx", "avx"),
        ("missing_fma", "vfmadd132ss", "missing_fma", "fma"),
        ("missing_bmi1", "andn", "missing_bmi1", "bmi1"),
        ("missing_bmi2", "shrx", "missing_bmi2", "bmi2"),
        ("missing_avx2_xmm", "vpblendd", "missing_avx2", "avx2"),
        (
            "neg1_missing_osxsave",
            "xgetbv",
            "missing_osxsave",
            "osxsave",
        ),
        (
            "neg2_missing_xcr0",
            "vpaddd",
            "missing_xcr0_avx_state",
            "xcr0",
        ),
    ];
    let dir = TempDir::new("replay");
    let elf = compile_elf(dir.path(), "isa_suite", SUITE_ASM);
    let names: Vec<_> = cases.iter().map(|c| c.0).collect();
    let (pe, _) = build_pe_dispatch(dir.path(), &elf, &names);
    for (kind, path) in [("elf", &elf), ("pe", &pe)] {
        for (name, mnemonic, missing, flag) in cases {
            let (rc, doc) = inspect(path, name);
            assert_eq!(rc, Refuted, "{kind} {name}: {doc}");
            assert_eq!(doc["verdict"], "violation", "{doc}");
            let sites = doc["covered_sites"].as_array().unwrap();
            let site = sites.iter().find(|s| s["mnemonic"] == mnemonic).unwrap();
            let [violation] = doc["violations"].as_array().unwrap().as_slice() else {
                panic!("expected exactly one violated prerequisite: {doc}");
            };
            assert_eq!(violation["pc"], site["pc"], "{doc}");
            assert_eq!(violation["kind"], missing, "{doc}");
            assert_eq!(violation["replay_verified"], true, "{doc}");
            let env = &violation["cpu_env"];
            assert_eq!(violation["replay_scope"], doc["model_scope"]);
            if flag == "fma" {
                assert!(
                    doc["model_scope"]
                        .as_str()
                        .unwrap()
                        .contains("default MXCSR controls")
                );
                let mxcsr = env["entry_registers"]["mxcsr"].as_str().unwrap();
                let value = u32::from_str_radix(mxcsr.trim_start_matches("0x"), 16).unwrap();
                assert_eq!(value & !0x603f, 0x1f80);
            }
            if flag == "xcr0" {
                assert_ne!(env["xcr0"].as_u64().unwrap() & 6, 6);
            } else {
                assert_eq!(env["decoded_flags"][flag], false, "{doc}");
            }
        }
    }
}

#[test]
fn pe_dispatch_entry_and_emit_ir_smoke() {
    let dir = TempDir::new("pe");
    let elf = compile_elf(dir.path(), "isa_suite", SUITE_ASM);
    let (pe, addresses) = build_pe_dispatch(
        dir.path(),
        &elf,
        &["valid_avx2_vpaddd", "bypass_avx2_vpaddd"],
    );
    let valid_va = addresses["valid_avx2_vpaddd"];
    let bypass_va = addresses["bypass_avx2_vpaddd"];
    let vpaddd_pc = format!("{:#x}", addresses["bypass_avx2_vpaddd.vpaddd"]);

    // Valid PE32+ AVX2 dispatch via --symbol.
    let (code, doc) = inspect(&pe, "valid_avx2_vpaddd");
    assert_eq!(code, Holds, "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["guarded_sites"], 1, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");
    assert_eq!(doc["vacuous_guarded_sites"], 0, "{doc}");

    // Guard-bypass PE32+ AVX2 dispatch via --symbol with replayed Win64 rcx witness.
    let (code, doc) = inspect(&pe, "bypass_avx2_vpaddd");
    assert_eq!(code, Refuted, "{doc}");
    assert_eq!(doc["verdict"], "violation", "{doc}");
    let v = &doc["violations"][0];
    assert_eq!(v["pc"], vpaddd_pc, "{doc}");
    assert_eq!(v["kind"], "missing_osxsave", "{doc}");
    assert_eq!(v["replay_verified"], true, "{doc}");
    assert!(
        v["cpu_env"]["entry_registers"].get("rcx").is_some(),
        "{doc}"
    );

    // Address-selected --entry with --emit-ir (JSON) on valid PE32+ dispatch.
    let valid_entry = format!("{valid_va:#x}");
    let (code, doc) = check(&pe, Selector::Address(valid_va), Default::default());
    assert_eq!(code, Holds, "{doc}");
    assert_eq!(doc["verdict"], "safe", "{doc}");
    assert_eq!(doc["entry_pc"], valid_entry, "{doc}");
    assert_eq!(doc["reachable_guarded_sites"], 1, "{doc}");
    let ir = doc["lifted_ir"]
        .as_str()
        .expect("lifted_ir present with --emit-ir");
    assert!(
        ir.contains("bb0")
            && ir.contains("trap[4104]")
            && ir.contains("trap[4105]")
            && ir.contains(": bv256 = lane_map[bv32, add]"),
        "expected feature-guarded AVX2 IR: {ir}"
    );

    let (code, doc) = check(&pe, Selector::Address(bypass_va), Default::default());
    assert_eq!(code, Refuted);
    assert_eq!(doc["violations"][0]["pc"], vpaddd_pc);
    let txt = doc["lifted_ir"].as_str().expect("guard IR");
    assert!(
        txt.contains("bb0")
            && txt.contains("trap[4104]")
            && txt.contains("trap[4105]")
            && txt.contains(": bv256 = lane_map[bv32, add]"),
        "{txt}"
    );
}
