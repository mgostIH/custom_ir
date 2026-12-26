//! Opt-in proof-only x86-64 feature lifter and exact `iced_x86::Code` classifier.
//!
//! Default lifting (`X86`, `AnalysisView`), indexing, CPUID, and syscall behavior
//! remain untouched. This lifter models a single consistent, request-indexed CPU
//! feature environment using private read-only entry lanes far outside the
//! architectural register bank (`0..64`) and aggregate `RFLAGS` (`u16::MAX`), and
//! emits pre-effect safety guards terminating in distinct `TrapReason::Arch(_)`
//! violation codes before executing feature-bearing instructions.
use crate::{
    AnalysisView, LONG, X86,
    build::{Builder, Val, lit},
    caps, decode_instruction, emit_instruction,
};
use arch_common::{Lifted, Lifter, RegDesc, Window};
use iced_x86::{Code, CpuidFeature, EncodingKind, Instruction, Register};
use ir_core::{ast::*, provenance::Address};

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

/// CPUID.1:ECX bit positions.
pub const CPUID_1_ECX_SSE3_BIT: u16 = 0;
pub const CPUID_1_ECX_PCLMULQDQ_BIT: u16 = 1;
pub const CPUID_1_ECX_SSSE3_BIT: u16 = 9;
pub const CPUID_1_ECX_FMA_BIT: u16 = 12;
pub const CPUID_1_ECX_SSE4_1_BIT: u16 = 19;
pub const CPUID_1_ECX_SSE4_2_BIT: u16 = 20;
pub const CPUID_1_ECX_POPCNT_BIT: u16 = 23;
pub const CPUID_1_ECX_XSAVE_BIT: u16 = 26;
pub const CPUID_1_ECX_OSXSAVE_BIT: u16 = 27;
pub const CPUID_1_ECX_AVX_BIT: u16 = 28;

/// CPUID.7.0:EBX bit positions.
pub const CPUID_7_0_EBX_BMI1_BIT: u16 = 3;
pub const CPUID_7_0_EBX_AVX2_BIT: u16 = 5;
pub const CPUID_7_0_EBX_BMI2_BIT: u16 = 8;

// Keep the stable trap number, witness ID and diagnostic together. Declaration
// order also determines which violation is reported first at the same PC.
macro_rules! violations {
    ($($kind:ident => $trap:ident = $number:literal, $id:literal, $description:literal;)*) => {
        $(pub const $trap: TrapReason = TrapReason::Arch($number);)*

        /// Semantic violation kind attached to each pre-effect ISA-feature trap.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        pub enum ViolationKind { $($kind,)* }

        impl ViolationKind {
            pub const fn trap_reason(self) -> TrapReason {
                match self { $(Self::$kind => $trap,)* }
            }

            pub const fn from_trap_reason(reason: TrapReason) -> Option<Self> {
                match reason {
                    $($trap => Some(Self::$kind),)*
                    TrapReason::Unimplemented
                    | TrapReason::FpSubnormal
                    | TrapReason::FpRoundingMode
                    | TrapReason::FpControlState
                    | TrapReason::Arch(_) => None,
                }
            }

            pub const fn id(self) -> &'static str {
                match self { $(Self::$kind => $id,)* }
            }

            pub const fn requirement(self) -> &'static str {
                match self { $(Self::$kind => $description,)* }
            }
        }
    };
}

violations! {
    UnsupportedCpuidLeaf => TRAP_UNSUPPORTED_CPUID_LEAF = 0x1001,
        "unsupported_cpuid_leaf", "CPUID selector must be leaf 0, leaf 1, or (leaf 7, subleaf 0)";
    CpuidLeaf7ExceedsMax => TRAP_CPUID_LEAF7_EXCEEDS_MAX = 0x1002,
        "cpuid_leaf7_exceeds_max_basic_leaf", "CPUID.(EAX=7,ECX=0) requires CPUID.0:EAX >= 7";
    UnsupportedXgetbvIndex => TRAP_UNSUPPORTED_XGETBV_INDEX = 0x1003,
        "unsupported_xgetbv_index", "XGETBV selector requires ECX == 0";
    MissingOsxsave => TRAP_MISSING_OSXSAVE = 0x1005,
        "missing_osxsave", "CPUID.1:ECX[27] (OSXSAVE) == 1";
    MissingXsave => TRAP_MISSING_XSAVE = 0x1004,
        "missing_xsave", "CPUID.1:ECX[26] (XSAVE) == 1";
    MissingXcr0Avx => TRAP_MISSING_XCR0_AVX = 0x1006,
        "missing_xcr0_avx_state", "XCR0[2:1] == 0b11 (XMM and YMM OS state enabled)";
    MissingAvx => TRAP_MISSING_AVX = 0x1007,
        "missing_avx", "CPUID.1:ECX[28] (AVX) == 1";
    MissingCpuidLeaf7 => TRAP_MISSING_CPUID_LEAF7 = 0x1008,
        "missing_cpuid_max_leaf_7", "CPUID.0:EAX >= 7";
    MissingAvx2 => TRAP_MISSING_AVX2 = 0x1009,
        "missing_avx2", "CPUID.7.0:EBX[5] (AVX2) == 1";
    MissingSse4_2 => TRAP_MISSING_SSE4_2 = 0x100a,
        "missing_sse4_2", "CPUID.1:ECX[20] (SSE4.2) == 1";
    MissingPclmulqdq => TRAP_MISSING_PCLMULQDQ = 0x100b,
        "missing_pclmulqdq", "CPUID.1:ECX[1] (PCLMULQDQ) == 1";
    MissingSsse3 => TRAP_MISSING_SSSE3 = 0x100c,
        "missing_ssse3", "CPUID.1:ECX[9] (SSSE3) == 1";
    UnsupportedFeature => TRAP_UNSUPPORTED_FEATURE = 0x100d,
        "unsupported_feature_encoding", "supported modeled baseline or guarded x86-64 encoding";
    MissingSse3 => TRAP_MISSING_SSE3 = 0x100e,
        "missing_sse3", "CPUID.1:ECX[0] (SSE3) == 1";
    MissingSse4_1 => TRAP_MISSING_SSE4_1 = 0x100f,
        "missing_sse4_1", "CPUID.1:ECX[19] (SSE4.1) == 1";
    MissingPopcnt => TRAP_MISSING_POPCNT = 0x1010,
        "missing_popcnt", "CPUID.1:ECX[23] (POPCNT) == 1";
    MissingBmi1 => TRAP_MISSING_BMI1 = 0x1011,
        "missing_bmi1", "CPUID.7.0:EBX[3] (BMI1) == 1";
    MissingBmi2 => TRAP_MISSING_BMI2 = 0x1012,
        "missing_bmi2", "CPUID.7.0:EBX[8] (BMI2) == 1";
    MissingFma => TRAP_MISSING_FMA = 0x1013,
        "missing_fma", "CPUID.1:ECX[12] (FMA) == 1";
}

/// `true` iff `reason` is one of this module's pre-effect ISA-safety traps.
pub const fn is_isa_trap(reason: TrapReason) -> bool {
    ViolationKind::from_trap_reason(reason).is_some()
}

/// Modeled feature requirement guarding an exact `iced_x86::Code` encoding.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum FeatureReq {
    Sse3,
    Pclmulqdq,
    Ssse3,
    Sse4_1,
    Sse4_2,
    Popcnt,
    Bmi1,
    Bmi2,
    Avx,
    Fma,
    Avx2,
}

impl FeatureReq {
    pub const fn id(self) -> &'static str {
        match self {
            Self::Sse3 => "sse3",
            Self::Pclmulqdq => "pclmulqdq",
            Self::Ssse3 => "ssse3",
            Self::Sse4_1 => "sse4_1",
            Self::Sse4_2 => "sse4_2",
            Self::Popcnt => "popcnt",
            Self::Bmi1 => "bmi1",
            Self::Bmi2 => "bmi2",
            Self::Avx => "avx",
            Self::Fma => "fma",
            Self::Avx2 => "avx2",
        }
    }

    pub const fn description(self) -> &'static str {
        match self {
            Self::Sse3 => "CPUID.1:ECX[0] (SSE3)",
            Self::Pclmulqdq => "CPUID.1:ECX[1] (PCLMULQDQ)",
            Self::Ssse3 => "CPUID.1:ECX[9] (SSSE3)",
            Self::Sse4_1 => "CPUID.1:ECX[19] (SSE4.1)",
            Self::Sse4_2 => "CPUID.1:ECX[20] (SSE4.2)",
            Self::Popcnt => "CPUID.1:ECX[23] (POPCNT)",
            Self::Bmi1 => "CPUID.0:EAX>=7 && CPUID.7.0:EBX[3] (BMI1)",
            Self::Bmi2 => "CPUID.0:EAX>=7 && CPUID.7.0:EBX[8] (BMI2)",
            Self::Avx => "OSXSAVE && XSAVE && XCR0[2:1]==0b11 && CPUID.1:ECX[28] (AVX)",
            Self::Fma => "AVX usability && CPUID.1:ECX[12] (FMA)",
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

/// Decode and classify the same instruction bytes. A detached iced instruction
/// cannot identify every encoding: in particular, it loses scalar VEX.L.
pub fn classify(w: Window<'_>) -> Result<(Code, InstructionClass), String> {
    let inst = decode_instruction(w)?;
    Ok((inst.code(), classify_decoded(&inst, w.bytes)))
}

// Only the exact capability inventory can admit a guarded encoding. CPUID
// metadata is sufficient only for an ordinary, user-mode legacy baseline.
fn classify_decoded(inst: &Instruction, bytes: &[u8]) -> InstructionClass {
    let code = inst.code();
    let features = inst.cpuid_features();
    let exact = if code == Code::Cpuid {
        Some(InstructionClass::Cpuid)
    } else if code == Code::Xgetbv {
        Some(InstructionClass::Xgetbv)
    } else {
        caps::requirement(code, &bytes[..inst.len()]).map(InstructionClass::Guarded)
    };
    if let Some(class) = exact {
        if !inst.has_lock_prefix() {
            return class;
        }
    } else if inst.encoding() == EncodingKind::Legacy
        && !inst.is_privileged()
        && !is_denied_baseline_code(code)
        && !features.is_empty()
        && features.iter().copied().all(is_baseline_feature)
    {
        return InstructionClass::BaselineSafe;
    }
    let prefix = if inst.has_lock_prefix() { "LOCK+" } else { "" };
    InstructionClass::UnsupportedFeature {
        code: format!("{code:?}"),
        encoding: format!("{prefix}{:?}", inst.encoding()),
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
    Ok(classify(Window { address: Address { context: LONG, pc }, bytes })?.1)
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

    /// Retain the ISA and canonicality guards, but require the caller to enforce
    /// the floating-point profile of [`AnalysisView::and_default_mxcsr`].
    #[must_use]
    pub fn and_default_mxcsr(mut self) -> Self {
        self.inner = self.inner.and_default_mxcsr();
        self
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
        self.inner.lift_with(w, |b, inst| {
            match classify_decoded(inst, w.bytes) {
                InstructionClass::BaselineSafe => return emit_instruction(b, inst),
                InstructionClass::Cpuid => build_cpuid(b)?,
                InstructionClass::Xgetbv => build_xgetbv(b)?,
                InstructionClass::Guarded(req) => {
                    guard_feature(b, req);
                    return emit_instruction(b, inst);
                }
                InstructionClass::UnsupportedFeature { .. } => b.terminate(TRAP_UNSUPPORTED_FEATURE),
            }
            Ok(true)
        })
    }
}

fn require_bit(b: &mut Builder, word: Val, bit: u16, trap: TrapReason) {
    let flag = b.extract(word, bit, Width::B1);
    b.require(flag, trap);
}

fn guard_xsave(b: &mut Builder) -> Val {
    let ecx = b.read(ENV_CPUID_1_ECX, Width::B32);
    require_bit(b, ecx, CPUID_1_ECX_OSXSAVE_BIT, TRAP_MISSING_OSXSAVE);
    require_bit(b, ecx, CPUID_1_ECX_XSAVE_BIT, TRAP_MISSING_XSAVE);
    ecx
}

fn guard_leaf7(b: &mut Builder, bit: u16, trap: TrapReason) {
    let max_leaf = b.read(ENV_CPUID_0_EAX, Width::B32);
    let present = b.bin(Binary::ULe, lit(Width::B32, 7), max_leaf);
    b.require(present, TRAP_MISSING_CPUID_LEAF7);
    let ebx = b.read(ENV_CPUID_7_0_EBX, Width::B32);
    require_bit(b, ebx, bit, trap);
}

fn guard_feature(b: &mut Builder, req: FeatureReq) {
    let (bit, trap) = match req {
        FeatureReq::Sse3 => (CPUID_1_ECX_SSE3_BIT, TRAP_MISSING_SSE3),
        FeatureReq::Pclmulqdq => (CPUID_1_ECX_PCLMULQDQ_BIT, TRAP_MISSING_PCLMULQDQ),
        FeatureReq::Ssse3 => (CPUID_1_ECX_SSSE3_BIT, TRAP_MISSING_SSSE3),
        FeatureReq::Sse4_1 => (CPUID_1_ECX_SSE4_1_BIT, TRAP_MISSING_SSE4_1),
        FeatureReq::Sse4_2 => (CPUID_1_ECX_SSE4_2_BIT, TRAP_MISSING_SSE4_2),
        FeatureReq::Popcnt => (CPUID_1_ECX_POPCNT_BIT, TRAP_MISSING_POPCNT),
        // BMI is GPR-only, even for the VEX encodings.
        FeatureReq::Bmi1 => return guard_leaf7(b, CPUID_7_0_EBX_BMI1_BIT, TRAP_MISSING_BMI1),
        FeatureReq::Bmi2 => return guard_leaf7(b, CPUID_7_0_EBX_BMI2_BIT, TRAP_MISSING_BMI2),
        FeatureReq::Avx | FeatureReq::Fma | FeatureReq::Avx2 => {
            let ecx = guard_xsave(b);
            let xcr0 = b.read(ENV_XCR0, Width::B64);
            let width = Width::new(2).expect("2 bits");
            let state = b.extract(xcr0, 1, width);
            let enabled = b.bin(Binary::Eq, state, lit(width, 0b11));
            b.require(enabled, TRAP_MISSING_XCR0_AVX);
            require_bit(b, ecx, CPUID_1_ECX_AVX_BIT, TRAP_MISSING_AVX);
            if req == FeatureReq::Fma {
                require_bit(b, ecx, CPUID_1_ECX_FMA_BIT, TRAP_MISSING_FMA);
            } else if req == FeatureReq::Avx2 {
                guard_leaf7(b, CPUID_7_0_EBX_AVX2_BIT, TRAP_MISSING_AVX2);
            }
            return;
        }
    };
    let ecx = b.read(ENV_CPUID_1_ECX, Width::B32);
    require_bit(b, ecx, bit, trap);
}

fn build_cpuid(b: &mut Builder) -> Result<(), String> {
    let leaf = b.gpr(Register::EAX)?;
    let subleaf = b.gpr(Register::ECX)?;
    let is_0 = b.bin(Binary::Eq, leaf, lit(Width::B32, 0));
    let is_1 = b.bin(Binary::Eq, leaf, lit(Width::B32, 1));
    let is_7 = b.bin(Binary::Eq, leaf, lit(Width::B32, 7));
    let sub_0 = b.bin(Binary::Eq, subleaf, lit(Width::B32, 0));
    let is_7_0 = b.bin(Binary::And, is_7, sub_0);
    let is_0_or_1 = b.bin(Binary::Or, is_0, is_1);
    let supported = b.bin(Binary::Or, is_0_or_1, is_7_0);
    b.require(supported, TRAP_UNSUPPORTED_CPUID_LEAF);

    let max_leaf = b.read(ENV_CPUID_0_EAX, Width::B32);
    let has_leaf7 = b.bin(Binary::ULe, lit(Width::B32, 7), max_leaf);
    let valid = b.bin(Binary::Or, is_0_or_1, has_leaf7);
    b.require(valid, TRAP_CPUID_LEAF7_EXCEEDS_MAX);

    // Selectors are captured before any GPR write. The ordinary x86 builder
    // supplies 32-bit write zero-extension, without modifying flags.
    for (dst, r0, r1, r7) in [
        (Register::EAX, max_leaf, ENV_CPUID_1_EAX, ENV_CPUID_7_0_EAX),
        (Register::EBX, b.read(ENV_CPUID_0_EBX, Width::B32), ENV_CPUID_1_EBX, ENV_CPUID_7_0_EBX),
        (Register::ECX, b.read(ENV_CPUID_0_ECX, Width::B32), ENV_CPUID_1_ECX, ENV_CPUID_7_0_ECX),
        (Register::EDX, b.read(ENV_CPUID_0_EDX, Width::B32), ENV_CPUID_1_EDX, ENV_CPUID_7_0_EDX),
    ] {
        let r1 = b.read(r1, Width::B32);
        let r7 = b.read(r7, Width::B32);
        let other = b.emit(Op::Select, Width::B32, &[is_1, r1, r7]);
        let result = b.emit(Op::Select, Width::B32, &[is_0, r0, other]);
        b.store_register(dst, result)?;
    }
    Ok(())
}

fn build_xgetbv(b: &mut Builder) -> Result<(), String> {
    // OSXSAVE/XSAVE (#UD) precede the ECX selector check (#GP).
    guard_xsave(b);
    let index = b.gpr(Register::ECX)?;
    let valid = b.bin(Binary::Eq, index, lit(Width::B32, 0));
    b.require(valid, TRAP_UNSUPPORTED_XGETBV_INDEX);
    let xcr0 = b.read(ENV_XCR0, Width::B64);
    let lo = b.extract(xcr0, 0, Width::B32);
    let hi = b.extract(xcr0, 32, Width::B32);
    b.store_register(Register::EAX, lo)?;
    b.store_register(Register::EDX, hi)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lock_cannot_bypass_a_feature_or_dispatch_guard() {
        let address = Address { context: LONG, pc: 0x1000 };
        for bytes in [
            &[0x0f, 0xa2][..],             // cpuid
            &[0x0f, 0x01, 0xd0],           // xgetbv
            &[0x66, 0x0f, 0x38, 0x17, 1], // ptest xmm0, [rcx]
            &[0xc5, 0xf8, 0x77],           // vzeroupper
            &[0xc4, 0xe2, 0x70, 0xf2, 2], // andn eax, ecx, [rdx]
        ] {
            let mut inst = decode_instruction(Window { address, bytes }).expect("valid unlocked code");
            inst.set_has_lock_prefix(true);
            assert!(matches!(classify_decoded(&inst, bytes), InstructionClass::UnsupportedFeature { .. }));
            let locked = [&[0xf0][..], bytes].concat();
            assert!(classify_bytes(&locked, address.pc).is_err(), "{locked:02x?}");
        }
    }
}
