//! Opt-in proof-only x86-64 feature lifter and exact `iced_x86::Code` classifier.
//!
//! Default lifting (`X86`, `AnalysisView`), indexing, CPUID, and syscall behavior
//! remain untouched. This lifter models a single consistent, request-indexed CPU
//! feature environment using private read-only entry lanes far outside the
//! architectural register bank (`0..64`) and aggregate `RFLAGS` (`u16::MAX`), and
//! emits pre-effect safety guards terminating in distinct `TrapReason::Arch(_)`
//! violation codes before executing feature-bearing instructions.
use crate::{AnalysisView, LONG, X86, canonical};
use arch_common::{Exits, Lifted, Lifter, RegDesc, Transfer, Window};
use iced_x86::{Code, CpuidFeature, Decoder, DecoderOptions, EncodingKind, Instruction, Register};
use ir_core::{
    ast::*,
    provenance::{Bundle, Provenance, Site, SourceInst},
};

/// Base register ID for private read-only CPU environment entry lanes.
/// Disjoint from architectural x86-64 physical registers (`0..64`) and `RFLAGS` (`u16::MAX`).
pub const ENV_REG_BASE: u16 = 0x4000;

/// Maximum basic CPUID leaf (`CPUID.(EAX=0):EAX`).
pub const ENV_CPUID_0_EAX: RegId = RegId(ENV_REG_BASE);
/// Vendor string dword 0 (`CPUID.(EAX=0):EBX`).
pub const ENV_CPUID_0_EBX: RegId = RegId(ENV_REG_BASE + 1);
/// Vendor string dword 2 (`CPUID.(EAX=0):ECX`).
pub const ENV_CPUID_0_ECX: RegId = RegId(ENV_REG_BASE + 2);
/// Vendor string dword 1 (`CPUID.(EAX=0):EDX`).
pub const ENV_CPUID_0_EDX: RegId = RegId(ENV_REG_BASE + 3);

/// Version information (`CPUID.(EAX=1):EAX`).
pub const ENV_CPUID_1_EAX: RegId = RegId(ENV_REG_BASE + 4);
/// Brand/APIC information (`CPUID.(EAX=1):EBX`).
pub const ENV_CPUID_1_EBX: RegId = RegId(ENV_REG_BASE + 5);
/// Basic feature flags (`CPUID.(EAX=1):ECX`).
pub const ENV_CPUID_1_ECX: RegId = RegId(ENV_REG_BASE + 6);
/// Basic feature flags (`CPUID.(EAX=1):EDX`).
pub const ENV_CPUID_1_EDX: RegId = RegId(ENV_REG_BASE + 7);

/// Maximum subleaf of structured extended leaf 7 (`CPUID.(EAX=7,ECX=0):EAX`).
pub const ENV_CPUID_7_0_EAX: RegId = RegId(ENV_REG_BASE + 8);
/// Extended feature flags (`CPUID.(EAX=7,ECX=0):EBX`).
pub const ENV_CPUID_7_0_EBX: RegId = RegId(ENV_REG_BASE + 9);
/// Extended feature flags (`CPUID.(EAX=7,ECX=0):ECX`).
pub const ENV_CPUID_7_0_ECX: RegId = RegId(ENV_REG_BASE + 10);
/// Extended feature flags (`CPUID.(EAX=7,ECX=0):EDX`).
pub const ENV_CPUID_7_0_EDX: RegId = RegId(ENV_REG_BASE + 11);

/// Extended control register 0 (`XGETBV(ECX=0)` -> `EDX:EAX`).
pub const ENV_XCR0: RegId = RegId(ENV_REG_BASE + 12);

/// All private symbolic CPU environment entry lanes, in deterministic order.
pub const ENV_REGS: [(RegId, Width, &str); 13] = [
    (ENV_CPUID_0_EAX, Width::B32, "cpuid_0_eax"),
    (ENV_CPUID_0_EBX, Width::B32, "cpuid_0_ebx"),
    (ENV_CPUID_0_ECX, Width::B32, "cpuid_0_ecx"),
    (ENV_CPUID_0_EDX, Width::B32, "cpuid_0_edx"),
    (ENV_CPUID_1_EAX, Width::B32, "cpuid_1_eax"),
    (ENV_CPUID_1_EBX, Width::B32, "cpuid_1_ebx"),
    (ENV_CPUID_1_ECX, Width::B32, "cpuid_1_ecx"),
    (ENV_CPUID_1_EDX, Width::B32, "cpuid_1_edx"),
    (ENV_CPUID_7_0_EAX, Width::B32, "cpuid_7_0_eax"),
    (ENV_CPUID_7_0_EBX, Width::B32, "cpuid_7_0_ebx"),
    (ENV_CPUID_7_0_ECX, Width::B32, "cpuid_7_0_ecx"),
    (ENV_CPUID_7_0_EDX, Width::B32, "cpuid_7_0_edx"),
    (ENV_XCR0, Width::B64, "xcr0"),
];

/// End (exclusive) of the private CPU environment register range.
pub const ENV_REG_END: u16 = ENV_REG_BASE + ENV_REGS.len() as u16;

/// `true` iff `id` belongs to the private CPU environment lane bank.
pub const fn is_env_reg(id: RegId) -> bool {
    id.0 >= ENV_REG_BASE && id.0 < ENV_REG_END
}

/// Register descriptor for a private CPU environment lane, if `id` is one.
pub fn env_register(id: RegId) -> Option<RegDesc> {
    if !is_env_reg(id) {
        return None;
    }
    let &(reg_id, width, name) = ENV_REGS.get(usize::from(id.0 - ENV_REG_BASE))?;
    Some(RegDesc { id: reg_id, width, name })
}

// Distinct architectural trap codes for pre-effect ISA-feature safety guards.
// Separated from x86 exceptions (`2..=6`) to prevent any ambiguity.
pub const TRAP_UNSUPPORTED_CPUID_LEAF: TrapReason = TrapReason::Arch(0x1001);
pub const TRAP_CPUID_LEAF7_EXCEEDS_MAX: TrapReason = TrapReason::Arch(0x1002);
pub const TRAP_UNSUPPORTED_XGETBV_INDEX: TrapReason = TrapReason::Arch(0x1003);
pub const TRAP_MISSING_XSAVE: TrapReason = TrapReason::Arch(0x1004);
pub const TRAP_MISSING_OSXSAVE: TrapReason = TrapReason::Arch(0x1005);
pub const TRAP_MISSING_XCR0_AVX: TrapReason = TrapReason::Arch(0x1006);
pub const TRAP_MISSING_AVX: TrapReason = TrapReason::Arch(0x1007);
pub const TRAP_MISSING_CPUID_LEAF7: TrapReason = TrapReason::Arch(0x1008);
pub const TRAP_MISSING_AVX2: TrapReason = TrapReason::Arch(0x1009);
pub const TRAP_MISSING_SSE4_2: TrapReason = TrapReason::Arch(0x100a);
pub const TRAP_MISSING_PCLMULQDQ: TrapReason = TrapReason::Arch(0x100b);
pub const TRAP_MISSING_SSSE3: TrapReason = TrapReason::Arch(0x100c);
pub const TRAP_UNSUPPORTED_FEATURE: TrapReason = TrapReason::Arch(0x100d);

/// CPUID.1:ECX bit positions.
pub const CPUID_1_ECX_PCLMULQDQ_BIT: u16 = 1;
pub const CPUID_1_ECX_SSSE3_BIT: u16 = 9;
pub const CPUID_1_ECX_SSE4_2_BIT: u16 = 20;
pub const CPUID_1_ECX_XSAVE_BIT: u16 = 26;
pub const CPUID_1_ECX_OSXSAVE_BIT: u16 = 27;
pub const CPUID_1_ECX_AVX_BIT: u16 = 28;

/// CPUID.7.0:EBX bit positions.
pub const CPUID_7_0_EBX_AVX2_BIT: u16 = 5;

/// Semantic violation kind attached to each pre-effect ISA-feature trap.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ViolationKind {
    UnsupportedCpuidLeaf,
    CpuidLeaf7ExceedsMax,
    UnsupportedXgetbvIndex,
    MissingOsxsave,
    MissingXsave,
    MissingXcr0Avx,
    MissingAvx,
    MissingCpuidLeaf7,
    MissingAvx2,
    MissingSse4_2,
    MissingPclmulqdq,
    MissingSsse3,
    UnsupportedFeature,
}

impl ViolationKind {
    pub const fn trap_reason(self) -> TrapReason {
        match self {
            Self::UnsupportedCpuidLeaf => TRAP_UNSUPPORTED_CPUID_LEAF,
            Self::CpuidLeaf7ExceedsMax => TRAP_CPUID_LEAF7_EXCEEDS_MAX,
            Self::UnsupportedXgetbvIndex => TRAP_UNSUPPORTED_XGETBV_INDEX,
            Self::MissingXsave => TRAP_MISSING_XSAVE,
            Self::MissingOsxsave => TRAP_MISSING_OSXSAVE,
            Self::MissingXcr0Avx => TRAP_MISSING_XCR0_AVX,
            Self::MissingAvx => TRAP_MISSING_AVX,
            Self::MissingCpuidLeaf7 => TRAP_MISSING_CPUID_LEAF7,
            Self::MissingAvx2 => TRAP_MISSING_AVX2,
            Self::MissingSse4_2 => TRAP_MISSING_SSE4_2,
            Self::MissingPclmulqdq => TRAP_MISSING_PCLMULQDQ,
            Self::MissingSsse3 => TRAP_MISSING_SSSE3,
            Self::UnsupportedFeature => TRAP_UNSUPPORTED_FEATURE,
        }
    }

    pub const fn from_trap_reason(reason: TrapReason) -> Option<Self> {
        match reason {
            TRAP_UNSUPPORTED_CPUID_LEAF => Some(Self::UnsupportedCpuidLeaf),
            TRAP_CPUID_LEAF7_EXCEEDS_MAX => Some(Self::CpuidLeaf7ExceedsMax),
            TRAP_UNSUPPORTED_XGETBV_INDEX => Some(Self::UnsupportedXgetbvIndex),
            TRAP_MISSING_XSAVE => Some(Self::MissingXsave),
            TRAP_MISSING_OSXSAVE => Some(Self::MissingOsxsave),
            TRAP_MISSING_XCR0_AVX => Some(Self::MissingXcr0Avx),
            TRAP_MISSING_AVX => Some(Self::MissingAvx),
            TRAP_MISSING_CPUID_LEAF7 => Some(Self::MissingCpuidLeaf7),
            TRAP_MISSING_AVX2 => Some(Self::MissingAvx2),
            TRAP_MISSING_SSE4_2 => Some(Self::MissingSse4_2),
            TRAP_MISSING_PCLMULQDQ => Some(Self::MissingPclmulqdq),
            TRAP_MISSING_SSSE3 => Some(Self::MissingSsse3),
            TRAP_UNSUPPORTED_FEATURE => Some(Self::UnsupportedFeature),
            TrapReason::Unimplemented
            | TrapReason::FpSubnormal
            | TrapReason::FpRoundingMode
            | TrapReason::FpControlState
            | TrapReason::Arch(_) => None,
        }
    }

    pub const fn id(self) -> &'static str {
        match self {
            Self::UnsupportedCpuidLeaf => "unsupported_cpuid_leaf",
            Self::CpuidLeaf7ExceedsMax => "cpuid_leaf7_exceeds_max_basic_leaf",
            Self::UnsupportedXgetbvIndex => "unsupported_xgetbv_index",
            Self::MissingXsave => "missing_xsave",
            Self::MissingOsxsave => "missing_osxsave",
            Self::MissingXcr0Avx => "missing_xcr0_avx_state",
            Self::MissingAvx => "missing_avx",
            Self::MissingCpuidLeaf7 => "missing_cpuid_max_leaf_7",
            Self::MissingAvx2 => "missing_avx2",
            Self::MissingSse4_2 => "missing_sse4_2",
            Self::MissingPclmulqdq => "missing_pclmulqdq",
            Self::MissingSsse3 => "missing_ssse3",
            Self::UnsupportedFeature => "unsupported_feature_encoding",
        }
    }

    pub const fn requirement(self) -> &'static str {
        match self {
            Self::UnsupportedCpuidLeaf => "CPUID selector must be leaf 0, leaf 1, or (leaf 7, subleaf 0)",
            Self::CpuidLeaf7ExceedsMax => "CPUID.(EAX=7,ECX=0) requires CPUID.0:EAX >= 7",
            Self::UnsupportedXgetbvIndex => "XGETBV selector requires ECX == 0",
            Self::MissingXsave => "CPUID.1:ECX[26] (XSAVE) == 1",
            Self::MissingOsxsave => "CPUID.1:ECX[27] (OSXSAVE) == 1",
            Self::MissingXcr0Avx => "XCR0[2:1] == 0b11 (XMM and YMM OS state enabled)",
            Self::MissingAvx => "CPUID.1:ECX[28] (AVX) == 1",
            Self::MissingCpuidLeaf7 => "CPUID.0:EAX >= 7",
            Self::MissingAvx2 => "CPUID.7.0:EBX[5] (AVX2) == 1",
            Self::MissingSse4_2 => "CPUID.1:ECX[20] (SSE4.2) == 1",
            Self::MissingPclmulqdq => "CPUID.1:ECX[1] (PCLMULQDQ) == 1",
            Self::MissingSsse3 => "CPUID.1:ECX[9] (SSSE3) == 1",
            Self::UnsupportedFeature => "supported modeled baseline or guarded x86-64 encoding",
        }
    }
}

/// `true` iff `reason` is one of this module's pre-effect ISA-safety traps.
pub const fn is_isa_trap(reason: TrapReason) -> bool {
    ViolationKind::from_trap_reason(reason).is_some()
}

/// Modeled feature requirement guarding an exact `iced_x86::Code` encoding.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum FeatureReq {
    Sse4_2,
    Pclmulqdq,
    Ssse3,
    Avx,
    Avx2,
}

impl FeatureReq {
    pub const fn id(self) -> &'static str {
        match self {
            Self::Sse4_2 => "sse4_2",
            Self::Pclmulqdq => "pclmulqdq",
            Self::Ssse3 => "ssse3",
            Self::Avx => "avx",
            Self::Avx2 => "avx2",
        }
    }

    pub const fn description(self) -> &'static str {
        match self {
            Self::Sse4_2 => "CPUID.1:ECX[20] (SSE4.2)",
            Self::Pclmulqdq => "CPUID.1:ECX[1] (PCLMULQDQ)",
            Self::Ssse3 => "CPUID.1:ECX[9] (SSSE3)",
            Self::Avx => "OSXSAVE && XSAVE && XCR0[2:1]==0b11 && AVX",
            Self::Avx2 => "AVX usability && CPUID.0:EAX>=7 && CPUID.7.0:EBX[5] (AVX2)",
        }
    }
}

/// Exact encoding classification under the opt-in ISA-feature dispatch model.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InstructionClass {
    /// Legacy encoding whose `iced_x86::CpuidFeature` list is wholly in x86-64 baseline.
    BaselineSafe,
    /// `Code::Cpuid` modeled over `ENV_CPUID_{0,1,7_0}_*`.
    Cpuid,
    /// `Code::Xgetbv` modeled over `ENV_XCR0` with `OSXSAVE`, `XSAVE`, and `ECX == 0` guards.
    Xgetbv,
    /// Exact guarded encoding requiring pre-effect feature checks before execution.
    Guarded(FeatureReq),
    /// Unknown or unmodeled feature-bearing encoding; fails closed (never baseline-safe).
    UnsupportedFeature {
        code: String,
        encoding: String,
        features: Vec<String>,
    },
}

/// Returns `true` iff `feature` belongs to the x86-64 architectural baseline.
#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::CpuidFeature baseline allowlist"
)]
fn is_baseline_feature(feature: CpuidFeature) -> bool {
    matches!(
        feature,
        CpuidFeature::INTEL8086
            | CpuidFeature::INTEL186
            | CpuidFeature::INTEL286
            | CpuidFeature::INTEL386
            | CpuidFeature::INTEL486
            | CpuidFeature::X64
            | CpuidFeature::CMOV
            | CpuidFeature::CX8
            | CpuidFeature::FPU
            | CpuidFeature::FXSR
            | CpuidFeature::SSE
            | CpuidFeature::SSE2
            | CpuidFeature::PAUSE
    )
}

/// Exact `iced_x86::Code` classification using `Instruction::cpuid_features()` as a seed.
///
/// Never classifies by mnemonic family, and never defaults an unknown feature-bearing
/// encoding (or non-Legacy encoding outside the exact allowlist) to `BaselineSafe`.
#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist; all other codes checked against legacy baseline or rejected"
)]
pub fn classify(inst: &Instruction) -> InstructionClass {
    let code = inst.code();
    let features = inst.cpuid_features();
    let exact = match code {
        Code::Cpuid => Some(InstructionClass::Cpuid),
        Code::Xgetbv => Some(InstructionClass::Xgetbv),
        // SSE4.2 CRC32 (exact codes supported in `integer.rs`).
        Code::Crc32_r32_rm8
        | Code::Crc32_r64_rm8
        | Code::Crc32_r32_rm16
        | Code::Crc32_r32_rm32
        | Code::Crc32_r64_rm64 => Some(InstructionClass::Guarded(FeatureReq::Sse4_2)),
        // Legacy PCLMULQDQ (exact encoding; VEX/EVEX forms remain fail-closed unless added).
        Code::Pclmulqdq_xmm_xmmm128_imm8 => Some(InstructionClass::Guarded(FeatureReq::Pclmulqdq)),
        // Legacy XMM PMADDUBSW (SSSE3; MMX `Pmaddubsw_mm_mmm64` stays fail-closed).
        Code::Pmaddubsw_xmm_xmmm128 => Some(InstructionClass::Guarded(FeatureReq::Ssse3)),
        // VEX.128 VPMADDUBSW requires AVX usability; VEX.256 requires AVX2 usability.
        Code::VEX_Vpmaddubsw_xmm_xmm_xmmm128 => Some(InstructionClass::Guarded(FeatureReq::Avx)),
        Code::VEX_Vpmaddubsw_ymm_ymm_ymmm256 => Some(InstructionClass::Guarded(FeatureReq::Avx2)),
        // VEX VPADDD (already lifted in `vex.rs`).
        Code::VEX_Vpaddd_xmm_xmm_xmmm128 => Some(InstructionClass::Guarded(FeatureReq::Avx)),
        Code::VEX_Vpaddd_ymm_ymm_ymmm256 => Some(InstructionClass::Guarded(FeatureReq::Avx2)),
        // Any other code is checked strictly against the legacy baseline below.
        _ => None,
    };
    if let Some(class) = exact {
        if inst.has_lock_prefix() {
            return InstructionClass::UnsupportedFeature {
                code: format!("{code:?}"),
                encoding: format!("LOCK+{:?}", inst.encoding()),
                features: features.iter().map(|f| format!("{f:?}")).collect(),
            };
        }
        return class;
    }
    if inst.is_privileged() || is_denied_baseline_code(code) {
        return InstructionClass::UnsupportedFeature {
            code: format!("{code:?}"),
            encoding: format!("{:?}", inst.encoding()),
            features: features.iter().map(|f| format!("{f:?}")).collect(),
        };
    }
    if inst.encoding() == EncodingKind::Legacy
        && !features.is_empty()
        && features.iter().copied().all(is_baseline_feature)
    {
        return InstructionClass::BaselineSafe;
    }
    InstructionClass::UnsupportedFeature {
        code: format!("{code:?}"),
        encoding: format!("{:?}", inst.encoding()),
        features: features.iter().map(|f| format!("{f:?}")).collect(),
    }
}

/// Legacy encodings tagged with baseline `CpuidFeature` values by `iced_x86` that
/// are nevertheless unsafe or feature-gated in 64-bit user mode (e.g., `LAHF`/`SAHF`
/// require `CPUID.80000001H:ECX[0]`; `HLT`/I/O/system ops are privileged; `UD*`/`INT*`
/// trap unconditionally).
#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code deny list for non-baseline/privileged/trapping legacy codes"
)]
fn is_denied_baseline_code(code: Code) -> bool {
    matches!(
        code,
        Code::Lahf
            | Code::Sahf
            | Code::Hlt
            | Code::Ud0
            | Code::Ud0_r16_rm16
            | Code::Ud0_r32_rm32
            | Code::Ud0_r64_rm64
            | Code::Ud1_r16_rm16
            | Code::Ud1_r32_rm32
            | Code::Ud1_r64_rm64
            | Code::Ud2
            | Code::Int1
            | Code::Int3
            | Code::Int_imm8
            | Code::Cli
            | Code::Sti
            | Code::Clts
            | Code::In_AL_imm8
            | Code::In_AX_imm8
            | Code::In_EAX_imm8
            | Code::In_AL_DX
            | Code::In_AX_DX
            | Code::In_EAX_DX
            | Code::Out_imm8_AL
            | Code::Out_imm8_AX
            | Code::Out_imm8_EAX
            | Code::Out_DX_AL
            | Code::Out_DX_AX
            | Code::Out_DX_EAX
            | Code::Insb_m8_DX
            | Code::Insw_m16_DX
            | Code::Insd_m32_DX
            | Code::Outsb_DX_m8
            | Code::Outsw_DX_m16
            | Code::Outsd_DX_m32
            | Code::Iretw
            | Code::Iretd
            | Code::Iretq
            | Code::Wrmsr
            | Code::Rdmsr
            | Code::Swapgs
            | Code::Syscall
            | Code::Sysretd
            | Code::Sysretq
            | Code::Sysenter
            | Code::Sysexitd
            | Code::Sysexitq
            | Code::Invlpg_m
            | Code::Lgdt_m1632_16
            | Code::Lgdt_m1632
            | Code::Lgdt_m1664
            | Code::Lidt_m1632_16
            | Code::Lidt_m1632
            | Code::Lidt_m1664
            | Code::Lldt_rm16
            | Code::Lldt_r32m16
            | Code::Lldt_r64m16
            | Code::Ltr_rm16
            | Code::Ltr_r32m16
            | Code::Ltr_r64m16
            | Code::Sgdt_m1632_16
            | Code::Sgdt_m1632
            | Code::Sgdt_m1664
            | Code::Sidt_m1632_16
            | Code::Sidt_m1632
            | Code::Sidt_m1664
            | Code::Sldt_rm16
            | Code::Sldt_r32m16
            | Code::Sldt_r64m16
            | Code::Smsw_rm16
            | Code::Smsw_r32m16
            | Code::Smsw_r64m16
            | Code::Str_rm16
            | Code::Str_r32m16
            | Code::Str_r64m16
            | Code::Lmsw_rm16
            | Code::Lmsw_r32m16
            | Code::Lmsw_r64m16
            | Code::Invd
            | Code::Wbinvd
            | Code::Mov_r32_cr
            | Code::Mov_r64_cr
            | Code::Mov_cr_r32
            | Code::Mov_cr_r64
            | Code::Mov_r32_dr
            | Code::Mov_r64_dr
            | Code::Mov_dr_r32
            | Code::Mov_dr_r64
    )
}

/// Decode one x86-64 instruction at `pc` and classify it without modifying any lifter state.
pub fn classify_bytes(bytes: &[u8], pc: u64) -> Result<InstructionClass, String> {
    if !canonical(pc) || bytes.is_empty() {
        return Err(format!("invalid instruction window at {pc:#x}"));
    }
    let mut decoder = Decoder::with_ip(64, bytes, pc, DecoderOptions::NONE);
    let inst = decoder.decode();
    if inst.is_invalid() {
        return Err(format!("invalid or truncated x86 instruction at {pc:#x}: {:?}", decoder.last_error()));
    }
    if !canonical(pc.wrapping_add(inst.len() as u64 - 1)) {
        return Err("instruction fetch crosses canonical address boundary".into());
    }
    Ok(classify(&inst))
}

/// Opt-in proof-only x86-64 lifter enforcing CPUID/XGETBV/ISA feature guards.
#[derive(Clone, Copy)]
pub struct FeatureLifter {
    inner: AnalysisView,
}

impl FeatureLifter {
    /// Lossless feature-checking lifter retaining all canonical memory and control checks.
    pub const fn lossless() -> Self {
        Self { inner: AnalysisView::LOSSLESS }
    }
}

impl Lifter for FeatureLifter {
    fn x86_policy(&self) -> arch_common::X86LiftPolicy {
        self.inner.x86_policy()
    }

    fn is_ordinary_near_return(&self, bytes: &[u8]) -> bool {
        X86.is_ordinary_near_return(bytes)
    }

    fn register(&self, id: RegId) -> Option<RegDesc> {
        env_register(id).or_else(|| X86.register(id))
    }

    fn format_instruction(&self, w: Window<'_>) -> Option<(usize, String)> {
        X86.format_instruction(w)
    }

    fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
        if w.address.context != LONG || !canonical(w.address.pc) {
            return Err("invalid long-mode instruction address".into());
        }
        let mut decoder = Decoder::with_ip(64, w.bytes, w.address.pc, DecoderOptions::NONE);
        let inst = decoder.decode();
        if inst.is_invalid() {
            return Err(format!(
                "invalid or truncated x86 instruction at {:#x}: {:?}",
                w.address.pc,
                decoder.last_error()
            ));
        }
        let len = inst.len();
        if !canonical(w.address.pc.wrapping_add(len as u64 - 1)) {
            return Err("instruction fetch crosses canonical address boundary".into());
        }
        let bundle: Bundle = vec![SourceInst { address: w.address, bytes: w.bytes[..len].into() }].into();
        match classify(&inst) {
            InstructionClass::BaselineSafe => self.inner.lift(w),
            InstructionClass::Cpuid => {
                let (blocks, fallthrough) = build_cpuid(inst.next_ip());
                Ok(finish_lifted(w.address.pc, len, blocks, fallthrough, bundle))
            }
            InstructionClass::Xgetbv => {
                let (blocks, fallthrough) = build_xgetbv(inst.next_ip());
                Ok(finish_lifted(w.address.pc, len, blocks, fallthrough, bundle))
            }
            InstructionClass::Guarded(req) => {
                let inner = self.inner.lift(w)?;
                Ok(prepend_feature_guards(inner, req, bundle))
            }
            InstructionClass::UnsupportedFeature { .. } => {
                let blocks = vec![trap_block(TRAP_UNSUPPORTED_FEATURE)];
                Ok(finish_lifted(w.address.pc, len, blocks, None, bundle))
            }
        }
    }
}

fn finish_lifted(
    pc: u64,
    len: usize,
    blocks: Vec<Block>,
    fallthrough: Option<BlockId>,
    bundle: Bundle,
) -> Lifted {
    let function = Function {
        name: format!("x86_{pc:016x}"),
        params: vec![],
        returns: vec![],
        blocks,
    };
    let mut provenance = Provenance::new();
    for (n, bb) in function.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        for j in 0..bb.insts.len() {
            provenance.insert(Site::Inst(id, j), bundle.clone());
        }
        provenance.insert(Site::Term(id), bundle.clone());
    }
    Lifted::new(function, provenance, len)
        .with_exits(Exits::new(Transfer::Other, [fallthrough, None]))
        .with_traps(|_| false)
}

fn trap_block(reason: TrapReason) -> Block {
    Block {
        params: vec![],
        insts: vec![Inst { op: Op::Trap(reason), results: vec![], args: vec![] }],
        term: Term::TrapExit(reason),
    }
}

struct Emit {
    next: u32,
    blocks: Vec<Block>,
    insts: Vec<Inst>,
}

impl Emit {
    fn new() -> Self {
        Self { next: 0, blocks: vec![], insts: vec![] }
    }

    fn emit(&mut self, op: Op, width: Width, args: Vec<Operand>) -> Operand {
        let id = ValueId(self.next);
        self.next += 1;
        self.insts.push(Inst { results: vec![Binding { id, width }], op, args });
        Operand::Value(id)
    }

    fn read_reg(&mut self, reg: RegId, width: Width) -> Operand {
        self.emit(Op::ReadReg(reg, width), width, vec![])
    }

    fn write_reg_zext32(&mut self, gpr: Register, val32: Operand) {
        let wide = self.emit(Op::ZExt(Width::B64), Width::B64, vec![val32]);
        let id = RegId(gpr.full_register().number() as u16);
        self.insts.push(Inst {
            results: vec![],
            op: Op::WriteReg(id, Width::B64),
            args: vec![wide],
        });
    }

    fn extract(&mut self, src: Operand, lo: u16, width: Width) -> Operand {
        self.emit(Op::Extract { lo, width }, width, vec![src])
    }

    fn binary(&mut self, kind: Binary, width: Width, lhs: Operand, rhs: Operand) -> Operand {
        self.emit(Op::Binary(kind), width, vec![lhs, rhs])
    }

    fn eq(&mut self, lhs: Operand, rhs: Operand) -> Operand {
        self.binary(Binary::Eq, Width::B1, lhs, rhs)
    }

    fn select(&mut self, cond: Operand, yes: Operand, no: Operand, width: Width) -> Operand {
        self.emit(Op::Select, width, vec![cond, yes, no])
    }

    fn require(&mut self, cond: Operand, violation: ViolationKind) {
        let trap_id = BlockId(self.blocks.len() as u32 + 1);
        let cont_id = BlockId(self.blocks.len() as u32 + 2);
        let insts = std::mem::take(&mut self.insts);
        self.blocks.push(Block {
            params: vec![],
            insts,
            term: Term::BranchIf {
                cond,
                yes: Edge { block: cont_id, args: vec![] },
                no: Edge { block: trap_id, args: vec![] },
            },
        });
        self.blocks.push(trap_block(violation.trap_reason()));
    }

    fn finish_fallthrough(mut self, next_ip: u64) -> (Vec<Block>, Option<BlockId>) {
        let fallthrough = BlockId(self.blocks.len() as u32);
        let next = Operand::Imm(Bits::from_u64(Width::B64, next_ip));
        self.insts.push(Inst {
            results: vec![],
            op: Op::WriteReg(crate::RIP, Width::B64),
            args: vec![next.clone()],
        });
        self.blocks.push(Block {
            params: vec![],
            insts: std::mem::take(&mut self.insts),
            term: Term::IndirectJump {
                context: Operand::Imm(Bits::from_u64(Width::B32, u64::from(LONG.0))),
                target: next,
            },
        });
        (self.blocks, Some(fallthrough))
    }

    fn emit_bit_guard(&mut self, reg: RegId, bit: u16, violation: ViolationKind) {
        let word = self.read_reg(reg, Width::B32);
        let flag = self.extract(word, bit, Width::B1);
        self.require(flag, violation);
    }

    fn emit_avx_guards(&mut self) {
        // Order: OSXSAVE -> XSAVE -> XCR0[2:1]==0b11 -> AVX.
        self.emit_bit_guard(ENV_CPUID_1_ECX, CPUID_1_ECX_OSXSAVE_BIT, ViolationKind::MissingOsxsave);
        self.emit_bit_guard(ENV_CPUID_1_ECX, CPUID_1_ECX_XSAVE_BIT, ViolationKind::MissingXsave);
        let xcr0 = self.read_reg(ENV_XCR0, Width::B64);
        let b2 = Width::new(2).expect("2 bits");
        let state = self.extract(xcr0, 1, b2);
        let ok = self.eq(state, Operand::Imm(Bits::from_u64(b2, 0b11)));
        self.require(ok, ViolationKind::MissingXcr0Avx);
        self.emit_bit_guard(ENV_CPUID_1_ECX, CPUID_1_ECX_AVX_BIT, ViolationKind::MissingAvx);
    }

    fn emit_feature_guards(&mut self, req: FeatureReq) {
        match req {
            FeatureReq::Sse4_2 => {
                self.emit_bit_guard(ENV_CPUID_1_ECX, CPUID_1_ECX_SSE4_2_BIT, ViolationKind::MissingSse4_2);
            }
            FeatureReq::Pclmulqdq => {
                self.emit_bit_guard(ENV_CPUID_1_ECX, CPUID_1_ECX_PCLMULQDQ_BIT, ViolationKind::MissingPclmulqdq);
            }
            FeatureReq::Ssse3 => {
                self.emit_bit_guard(ENV_CPUID_1_ECX, CPUID_1_ECX_SSSE3_BIT, ViolationKind::MissingSsse3);
            }
            FeatureReq::Avx => self.emit_avx_guards(),
            FeatureReq::Avx2 => {
                self.emit_avx_guards();
                let max_leaf = self.read_reg(ENV_CPUID_0_EAX, Width::B32);
                let seven = Operand::Imm(Bits::from_u64(Width::B32, 7));
                let has_leaf7 = self.binary(Binary::ULe, Width::B1, seven, max_leaf);
                self.require(has_leaf7, ViolationKind::MissingCpuidLeaf7);
                self.emit_bit_guard(ENV_CPUID_7_0_EBX, CPUID_7_0_EBX_AVX2_BIT, ViolationKind::MissingAvx2);
            }
        }
    }
}

fn build_cpuid(next_ip: u64) -> (Vec<Block>, Option<BlockId>) {
    let mut e = Emit::new();
    let rax_in = e.read_reg(RegId(Register::RAX.number() as u16), Width::B64);
    let rcx_in = e.read_reg(RegId(Register::RCX.number() as u16), Width::B64);
    let leaf = e.extract(rax_in, 0, Width::B32);
    let subleaf = e.extract(rcx_in, 0, Width::B32);
    let zero = Operand::Imm(Bits::from_u64(Width::B32, 0));
    let one = Operand::Imm(Bits::from_u64(Width::B32, 1));
    let seven = Operand::Imm(Bits::from_u64(Width::B32, 7));

    let is_0 = e.eq(leaf.clone(), zero.clone());
    let is_1 = e.eq(leaf.clone(), one);
    let eq_7 = e.eq(leaf, seven.clone());
    let sub_0 = e.eq(subleaf, zero);
    let is_7_0 = e.binary(Binary::And, Width::B1, eq_7, sub_0);
    let is_0_or_1 = e.binary(Binary::Or, Width::B1, is_0.clone(), is_1.clone());
    let supported = e.binary(Binary::Or, Width::B1, is_0_or_1, is_7_0.clone());
    e.require(supported, ViolationKind::UnsupportedCpuidLeaf);

    // Leaf 7.0 is only valid when CPUID.0:EAX >= 7.
    let c0_eax = e.read_reg(ENV_CPUID_0_EAX, Width::B32);
    let max_ok = e.binary(Binary::ULe, Width::B1, seven, c0_eax.clone());
    let not_7_0 = e.emit(Op::Unary(Unary::Not), Width::B1, vec![is_7_0]);
    let leaf7_ok = e.binary(Binary::Or, Width::B1, not_7_0, max_ok);
    e.require(leaf7_ok, ViolationKind::CpuidLeaf7ExceedsMax);

    let c0_ebx = e.read_reg(ENV_CPUID_0_EBX, Width::B32);
    let c0_ecx = e.read_reg(ENV_CPUID_0_ECX, Width::B32);
    let c0_edx = e.read_reg(ENV_CPUID_0_EDX, Width::B32);
    let c1_eax = e.read_reg(ENV_CPUID_1_EAX, Width::B32);
    let c1_ebx = e.read_reg(ENV_CPUID_1_EBX, Width::B32);
    let c1_ecx = e.read_reg(ENV_CPUID_1_ECX, Width::B32);
    let c1_edx = e.read_reg(ENV_CPUID_1_EDX, Width::B32);
    let c7_eax = e.read_reg(ENV_CPUID_7_0_EAX, Width::B32);
    let c7_ebx = e.read_reg(ENV_CPUID_7_0_EBX, Width::B32);
    let c7_ecx = e.read_reg(ENV_CPUID_7_0_ECX, Width::B32);
    let c7_edx = e.read_reg(ENV_CPUID_7_0_EDX, Width::B32);

    let pick = |em: &mut Emit, r0: Operand, r1: Operand, r7: Operand| {
        let r1_or_7 = em.select(is_1.clone(), r1, r7, Width::B32);
        em.select(is_0.clone(), r0, r1_or_7, Width::B32)
    };
    let out_eax = pick(&mut e, c0_eax, c1_eax, c7_eax);
    let out_ebx = pick(&mut e, c0_ebx, c1_ebx, c7_ebx);
    let out_ecx = pick(&mut e, c0_ecx, c1_ecx, c7_ecx);
    let out_edx = pick(&mut e, c0_edx, c1_edx, c7_edx);

    // Exact architectural clobbers (RAX, RBX, RCX, RDX zero-extended from 32 bits); flags preserved.
    e.write_reg_zext32(Register::EAX, out_eax);
    e.write_reg_zext32(Register::EBX, out_ebx);
    e.write_reg_zext32(Register::ECX, out_ecx);
    e.write_reg_zext32(Register::EDX, out_edx);
    e.finish_fallthrough(next_ip)
}

fn build_xgetbv(next_ip: u64) -> (Vec<Block>, Option<BlockId>) {
    let mut e = Emit::new();
    // Fault precedence (Intel SDM): check OSXSAVE/XSAVE (#UD) before ECX == 0 (#GP(0)).
    e.emit_bit_guard(ENV_CPUID_1_ECX, CPUID_1_ECX_OSXSAVE_BIT, ViolationKind::MissingOsxsave);
    e.emit_bit_guard(ENV_CPUID_1_ECX, CPUID_1_ECX_XSAVE_BIT, ViolationKind::MissingXsave);
    let rcx_in = e.read_reg(RegId(Register::RCX.number() as u16), Width::B64);
    let idx = e.extract(rcx_in, 0, Width::B32);
    let idx_ok = e.eq(idx, Operand::Imm(Bits::from_u64(Width::B32, 0)));
    e.require(idx_ok, ViolationKind::UnsupportedXgetbvIndex);

    let xcr0 = e.read_reg(ENV_XCR0, Width::B64);
    let lo = e.extract(xcr0.clone(), 0, Width::B32);
    let hi = e.extract(xcr0, 32, Width::B32);
    // Exact architectural clobbers (RAX, RDX zero-extended from 32 bits); RBX, RCX, flags preserved.
    e.write_reg_zext32(Register::EAX, lo);
    e.write_reg_zext32(Register::EDX, hi);
    e.finish_fallthrough(next_ip)
}

fn prepend_feature_guards(mut inner: Lifted, req: FeatureReq, bundle: Bundle) -> Lifted {
    let mut e = Emit::new();
    e.emit_feature_guards(req);
    let block_shift = e.blocks.len() as u32;
    let val_shift = e.next;
    let mut blocks = e.blocks;
    blocks.reserve(inner.function.blocks.len());
    let shift_val = |id: ValueId| ValueId(id.0 + val_shift);
    let shift_op = |op: &mut Operand| {
        if let Operand::Value(id) = op {
            *id = shift_val(*id);
        }
    };
    let shift_edge = |edge: &mut Edge| {
        edge.block = BlockId(edge.block.0 + block_shift);
        for arg in &mut edge.args {
            shift_op(arg);
        }
    };
    for mut bb in inner.function.blocks {
        for p in &mut bb.params {
            p.id = shift_val(p.id);
        }
        for inst in &mut bb.insts {
            for r in &mut inst.results {
                r.id = shift_val(r.id);
            }
            for arg in &mut inst.args {
                shift_op(arg);
            }
        }
        match &mut bb.term {
            Term::Jump(edge) => shift_edge(edge),
            Term::BranchIf { cond, yes, no } => {
                shift_op(cond);
                shift_edge(yes);
                shift_edge(no);
            }
            Term::IndirectJump { context, target } => {
                shift_op(context);
                shift_op(target);
            }
            Term::Call { context, target, continuation } => {
                shift_op(context);
                shift_op(target);
                shift_edge(continuation);
            }
            Term::Return(args) => {
                for arg in args {
                    shift_op(arg);
                }
            }
            Term::TrapExit(_) => {}
        }
        blocks.push(bb);
    }
    let mut provenance = Provenance::new();
    for (n, bb) in blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        for j in 0..bb.insts.len() {
            provenance.insert(Site::Inst(id, j), bundle.clone());
        }
        provenance.insert(Site::Term(id), bundle.clone());
    }
    inner.exits.remap_blocks(|id| Some(BlockId(id.0 + block_shift)));
    let function = Function {
        name: inner.function.name,
        params: inner.function.params,
        returns: inner.function.returns,
        blocks,
    };
    Lifted::new(function, provenance, inner.len)
        .with_exits(inner.exits)
        .with_traps(|_| false)
}
