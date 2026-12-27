//! Example 03: Property checking and sealed ISA-feature dispatch safety.
//!
//! Demonstrates how `ir_sdk::check` separates:
//! - closed machine proofs ([`CheckVerdict::Machine`]),
//! - assumption-bearing proofs ([`CheckVerdict::Conditional`]),
//! - concretely replayed witnesses ([`CheckVerdict::Witnessed`]),
//! - non-vacuous guarded ISA-dispatch proofs ([`IsaSafetyVerdict::Safe`]),
//! - baseline functions with zero guarded feature sites
//!   ([`IsaSafetyVerdict::NoGuardedSites`]), and
//! - replay-verified violations for unguarded AVX2 ([`IsaSafetyVerdict::Violation`]).
//!
//! Uses only self-contained x86-64 ELF64 machine bytes (zero host compiler dependency).

use ir_sdk::prelude::*;

const TEXT_BASE: u64 = 0x401000;
const MASKED_PC: u64 = TEXT_BASE;
const TRAP_SINK_PC: u64 = TEXT_BASE + 0x20;
const PRIVATE_STACK_PC: u64 = TEXT_BASE + 0x40;
const SAFE_AVX2_PC: u64 = TEXT_BASE + 0x80;
const BASELINE_PC: u64 = TEXT_BASE + 0xe0;
const UNGUARDED_AVX2_PC: u64 = TEXT_BASE + 0x100;

/// Summary returned by [`run_scenario`] so tests assert exact sealed outcomes.
#[derive(Debug)]
pub struct ScenarioSummary {
    pub assert_proved_on_machine: bool,
    pub bounds_proved_on_machine: bool,
    pub reach_witnessed: bool,
    pub trap_sink_witnessed: bool,
    pub default_mxcsr_conditional: bool,
    pub avx2_guarded_sites: usize,
    pub avx2_reachable_guarded_sites: usize,
    pub baseline_no_guarded_sites: bool,
    pub unguarded_violation_count: usize,
}

fn u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

fn u64_at(buf: &mut [u8], at: usize, value: u64) {
    buf[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

fn build_elf(functions: &[(u64, &[u8])]) -> Vec<u8> {
    let text_file = 0x1000usize;
    let text_size = 0x400usize;
    let mut image = vec![0u8; text_file + text_size];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
    u32_at(&mut image, 20, 1); // EV_CURRENT
    u64_at(&mut image, 24, TEXT_BASE); // e_entry
    u64_at(&mut image, 32, 64); // e_phoff
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 1, 0, 64, 0, 0, 0, 0, 0]);
    // PT_LOAD PF_R|PF_X covering [TEXT_BASE, TEXT_BASE + text_size)
    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);
    for &(pc, bytes) in functions {
        let off = text_file + usize::try_from(pc - TEXT_BASE).expect("code offset");
        image[off..off + bytes.len()].copy_from_slice(bytes);
    }
    image
}

fn safe_avx2_dispatch_bytes() -> Vec<u8> {
    let mut code = Vec::new();
    // push rbx
    code.push(0x53);
    // xor eax, eax; xor ecx, ecx; cpuid; cmp eax, 7; jb fallback
    code.extend_from_slice(&[0x31, 0xc0, 0x31, 0xc9, 0x0f, 0xa2, 0x83, 0xf8, 0x07, 0x72, 0]);
    let jb_leaf7 = code.len() - 1;
    // mov eax, 1; xor ecx, ecx; cpuid
    code.extend_from_slice(&[0xb8, 1, 0, 0, 0, 0x31, 0xc9, 0x0f, 0xa2]);
    // and ecx, 0x1c000000; cmp ecx, 0x1c000000; jne fallback
    code.extend_from_slice(&[0x81, 0xe1, 0, 0, 0, 0x1c, 0x81, 0xf9, 0, 0, 0, 0x1c, 0x75, 0]);
    let jne_avx = code.len() - 1;
    // xor ecx, ecx; xgetbv; and eax, 6; cmp eax, 6; jne fallback
    code.extend_from_slice(&[0x31, 0xc9, 0x0f, 0x01, 0xd0, 0x83, 0xe0, 0x06, 0x83, 0xf8, 0x06, 0x75, 0]);
    let jne_xcr0 = code.len() - 1;
    // mov eax, 7; xor ecx, ecx; cpuid; test ebx, 0x20; jz fallback
    code.extend_from_slice(&[0xb8, 7, 0, 0, 0, 0x31, 0xc9, 0x0f, 0xa2, 0xf7, 0xc3, 0x20, 0, 0, 0, 0x74, 0]);
    let jz_avx2 = code.len() - 1;
    // vpaddd ymm0, ymm0, ymm1; pop rbx; ret
    code.extend_from_slice(&[0xc5, 0xfd, 0xfe, 0xc1, 0x5b, 0xc3]);
    let fallback = code.len();
    // fallback: paddd xmm0, xmm1; pop rbx; ret
    code.extend_from_slice(&[0x66, 0x0f, 0xfe, 0xc1, 0x5b, 0xc3]);
    for patch in [jb_leaf7, jne_avx, jne_xcr0, jz_avx2] {
        code[patch] = u8::try_from(fallback - (patch + 1)).expect("short branch offset");
    }
    code
}

/// Run the full check and ISA-safety demonstration.
pub fn run_scenario() -> Result<ScenarioSummary> {
    let avx2_code = safe_avx2_dispatch_bytes();
    let elf = build_elf(&[
        // mov eax, edi; and eax, 0x1f; ret
        (MASKED_PC, &[0x89, 0xf8, 0x83, 0xe0, 0x1f, 0xc3]),
        // mov eax, edi; test eax, eax; je +1; ret; ud2
        (TRAP_SINK_PC, &[0x89, 0xf8, 0x85, 0xc0, 0x74, 0x01, 0xc3, 0x0f, 0x0b]),
        // mov eax, edi; and eax, 0x0f; mov [rsp-8], eax; mov eax, [rsp-8]; ret
        (
            PRIVATE_STACK_PC,
            &[0x89, 0xf8, 0x83, 0xe0, 0x0f, 0x89, 0x44, 0x24, 0xf8, 0x8b, 0x44, 0x24, 0xf8, 0xc3],
        ),
        (SAFE_AVX2_PC, &avx2_code),
        // mov eax, edi; add eax, 1; ret
        (BASELINE_PC, &[0x89, 0xf8, 0x83, 0xc0, 0x01, 0xc3]),
        // vpaddd ymm0, ymm0, ymm1; ret
        (UNGUARDED_AVX2_PC, &[0xc5, 0xfd, 0xfe, 0xc1, 0xc3]),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf)?;

    let masked = program.function(MASKED_PC)?;
    let assert_res = masked
        .check()
        .assert("return", "rax <= 31")
        .require_reachable()
        .run_one()?;
    let assert_proved_on_machine = matches!(assert_res.decision(), CheckVerdict::Machine(_));

    let bounds_res = masked.check().bounds("return", "rax").run_one()?;
    let bounds_proved_on_machine = matches!(bounds_res.decision(), CheckVerdict::Machine(_));

    let reach_res = masked.check().reach("return").run_one()?;
    let reach_witnessed = matches!(reach_res.decision(), CheckVerdict::Witnessed(_));

    let trap_res = program.function(TRAP_SINK_PC)?.check().sink("trap").run_one()?;
    let trap_sink_witnessed = trap_res.outcome() == Outcome::Holds
        && trap_res.reachability().status() == ir_sat::check::SiteReachability::Witnessed;

    // `assume_default_mxcsr()` records `Premise::DefaultMxcsr`, yielding `ConditionalClaim`.
    let cond_res = program
        .function(MASKED_PC)?
        .check()
        .assume_default_mxcsr()
        .assert("return", "rax <= 31")
        .require_reachable()
        .run_one()?;
    let default_mxcsr_conditional = matches!(cond_res.decision(), CheckVerdict::Conditional(_));

    let isa_opts = IsaCheckOptions::default();
    let (avx2_guarded_sites, avx2_reachable_guarded_sites) =
        match program.function(SAFE_AVX2_PC)?.isa_safety(isa_opts)? {
            IsaSafetyVerdict::Safe(dispatch) => {
                (dispatch.guarded_sites(), dispatch.reachable_guarded_sites())
            }
            other @ (IsaSafetyVerdict::NoGuardedSites(_)
            | IsaSafetyVerdict::Violation(_)
            | IsaSafetyVerdict::Refused(_)) => {
                return Err(SdkError::analysis(format!(
                    "expected non-vacuous Safe for guarded AVX2 dispatch, got {other:?}"
                )));
            }
        };

    let baseline_no_guarded_sites = matches!(
        program.function(BASELINE_PC)?.isa_safety(isa_opts)?,
        IsaSafetyVerdict::NoGuardedSites(_)
    );

    let unguarded_violation_count =
        match program.function(UNGUARDED_AVX2_PC)?.isa_safety(isa_opts)? {
            IsaSafetyVerdict::Violation(witnesses) => witnesses.violations().len(),
            other @ (IsaSafetyVerdict::Safe(_)
            | IsaSafetyVerdict::NoGuardedSites(_)
            | IsaSafetyVerdict::Refused(_)) => {
                return Err(SdkError::analysis(format!(
                    "expected Violation for unguarded AVX2, got {other:?}"
                )));
            }
        };

    Ok(ScenarioSummary {
        assert_proved_on_machine,
        bounds_proved_on_machine,
        reach_witnessed,
        trap_sink_witnessed,
        default_mxcsr_conditional,
        avx2_guarded_sites,
        avx2_reachable_guarded_sites,
        baseline_no_guarded_sites,
        unguarded_violation_count,
    })
}

fn main() -> Result<()> {
    let s = run_scenario()?;
    println!("03_checks_and_isa_safety:");
    println!("  assert ProvedOnMachine:   {}", s.assert_proved_on_machine);
    println!("  bounds ProvedOnMachine:   {}", s.bounds_proved_on_machine);
    println!("  reach WitnessClaim:       {}", s.reach_witnessed);
    println!("  trap sink witnessed:      {}", s.trap_sink_witnessed);
    println!("  default_mxcsr Conditional: {}", s.default_mxcsr_conditional);
    println!(
        "  guarded AVX2 Safe:        {}/{} reachable guarded site(s)",
        s.avx2_reachable_guarded_sites, s.avx2_guarded_sites
    );
    println!("  baseline NoGuardedSites:  {}", s.baseline_no_guarded_sites);
    println!("  unguarded AVX2 Violation: {} witness(es)", s.unguarded_violation_count);
    if !s.assert_proved_on_machine
        || !s.bounds_proved_on_machine
        || !s.reach_witnessed
        || !s.trap_sink_witnessed
        || !s.default_mxcsr_conditional
        || s.avx2_guarded_sites < 1
        || s.avx2_reachable_guarded_sites < 1
        || !s.baseline_no_guarded_sites
        || s.unguarded_violation_count < 1
    {
        return Err(SdkError::analysis(format!(
            "example 03 scenario assertions failed: {s:?}"
        )));
    }
    Ok(())
}
