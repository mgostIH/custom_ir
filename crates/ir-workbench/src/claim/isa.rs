//! Bounded single-function CPUID/XGETBV ISA-feature dispatch safety checking.
//!
//! Keeps canonical memory and control checks intact. Functions that read MXCSR
//! use the default-control FP profile, enforced in both `ir_sat::check` bounded
//! reachability and concrete witness replay.
//!
//! Verdicts are strictly scoped to the declared feature model — never an
//! unconditional native-machine certificate.
use super::{
    Outcome, SubjectData, SubjectOwner,
    cartridge::discovery_limits,
    control::{ControlAssessment, ControlInventory, Premise, assess_control, machine_return},
    prepare::{MachineMemory, decode_x86_with_lifter, index_placement},
};
use crate::claim::MachineSubject;
use arch_common::{Window, registers::x86::MXCSR};
use arch_x86::feature::{
    CPUID_1_ECX_AVX_BIT, CPUID_1_ECX_FMA_BIT, CPUID_1_ECX_OSXSAVE_BIT, CPUID_1_ECX_PCLMULQDQ_BIT,
    CPUID_1_ECX_POPCNT_BIT, CPUID_1_ECX_SSE3_BIT, CPUID_1_ECX_SSE4_1_BIT, CPUID_1_ECX_SSE4_2_BIT,
    CPUID_1_ECX_SSSE3_BIT, CPUID_1_ECX_XSAVE_BIT, CPUID_7_0_EBX_AVX2_BIT, CPUID_7_0_EBX_BMI1_BIT,
    CPUID_7_0_EBX_BMI2_BIT, ENV_CPUID_0_EAX, ENV_CPUID_0_EBX,
    ENV_CPUID_0_ECX, ENV_CPUID_0_EDX, ENV_CPUID_1_EAX, ENV_CPUID_1_EBX, ENV_CPUID_1_ECX, ENV_CPUID_1_EDX,
    ENV_CPUID_7_0_EAX, ENV_CPUID_7_0_EBX, ENV_CPUID_7_0_ECX, ENV_CPUID_7_0_EDX, ENV_XCR0, FeatureLifter, FeatureReq,
    InstructionClass, ViolationKind, classify, is_env_reg, is_isa_trap,
};
use ir_analysis::{
    discover::{self, DiagnosticKind},
    value::AbsVal,
    view::PreparedFunction,
};
use ir_core::{
    ast::{BlockId, Function, Op, RegId, Term, Width},
    provenance::{Address, Provenance, Site},
};
use ir_image::{AdmittedImage, ImageBytes};
use ir_passes::inline::is_acyclic;
use ir_sat::{
    check::{self, CheckOptions, Verdict, Witness},
    path::{Limits, SolverBudget},
};
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

pub const ISA_MODEL_SCOPE: &str = "bounded replay under the declared CPUID/XGETBV feature model; not an unconditional native-machine certificate";
const ISA_FP_MODEL_SCOPE: &str = "bounded replay under the declared CPUID/XGETBV feature model with default MXCSR controls; not an unconditional native-machine certificate";

/// Options for [`check_isa_safety`].
#[derive(Clone, Copy, Debug)]
pub struct IsaCheckOptions {
    pub limits: Limits,
    pub replay_steps: usize,
}

impl Default for IsaCheckOptions {
    fn default() -> Self {
        Self { limits: Limits::default(), replay_steps: 8192 }
    }
}

/// Top-level verdict for `check --isa-safety`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum IsaVerdict {
    Safe,
    Violation,
    Unknown,
}

impl IsaVerdict {
    pub const fn outcome(self) -> Outcome {
        match self {
            Self::Safe => Outcome::Holds,
            Self::Violation => Outcome::Refuted,
            Self::Unknown => Outcome::Unknown,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Safe => "safe",
            Self::Violation => "violation",
            Self::Unknown => "unknown",
        }
    }
}

/// A decoded instruction participating in the ISA dispatch model.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SiteKind {
    Cpuid,
    Xgetbv,
    Feature,
}

/// One decoded dispatch or feature-guarded instruction site.
#[derive(Clone, Debug, Serialize)]
pub struct CoveredSite {
    #[serde(serialize_with = "serialize_pc")]
    pub pc: u64,
    pub kind: SiteKind,
    pub code: String,
    pub mnemonic: String,
    pub requirement: &'static str,
    pub description: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reachable: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reach_witness: Option<CpuEnvAssignment>,
}

/// An unmodeled or unsupported feature-bearing encoding that forces refusal.
#[derive(Clone, Debug, Serialize)]
pub struct UnsupportedSite {
    pub pc: String,
    pub code: String,
    pub encoding: String,
    pub cpuid_features: Vec<String>,
}

/// Recorded `ReadInput` reply needed to reproduce a replayed witness.
#[derive(Clone, Debug, Serialize)]
pub struct WitnessInputReply {
    pub block: u32,
    pub inst: usize,
    pub source: u32,
    pub value: String,
}

/// Concrete assignment to the modeled CPU environment and architectural entry state.
/// Fields absent from a witness were unconstrained on that path (`None`).
#[derive(Clone, Debug, Default, Serialize)]
pub struct CpuEnvAssignment {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_0_eax: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_0_ebx: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_0_ecx: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_0_edx: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_1_eax: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_1_ebx: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_1_ecx: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_1_edx: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_7_0_eax: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_7_0_ebx: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_7_0_ecx: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cpuid_7_0_edx: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub xcr0: Option<u64>,
    pub decoded_flags: BTreeMap<&'static str, bool>,
    pub entry_registers: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub memory: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub inputs: Vec<WitnessInputReply>,
}

/// Replay-verified violation evidence under the declared CPU feature model.
#[derive(Clone, Debug, Serialize)]
pub struct IsaViolation {
    pub pc: String,
    pub block: u32,
    #[serde(serialize_with = "serialize_violation_kind")]
    pub kind: ViolationKind,
    pub requirement: &'static str,
    pub replay_verified: bool,
    pub replay_scope: &'static str,
    pub cpu_env: CpuEnvAssignment,
}

/// Structured report produced by [`check_isa_safety`].
#[derive(Clone, Debug, Serialize)]
pub struct IsaSafetyReport {
    pub format: &'static str,
    pub verdict: IsaVerdict,
    pub model_scope: &'static str,
    pub label: String,
    pub entry_pc: String,
    pub blocks: usize,
    pub declared_premises: Vec<&'static str>,
    pub covered_sites: Vec<CoveredSite>,
    pub guarded_sites: usize,
    pub reachable_guarded_sites: usize,
    pub vacuous_guarded_sites: usize,
    pub unsupported_sites: Vec<UnsupportedSite>,
    pub violations: Vec<IsaViolation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub refusal_reason: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub control_issue: Option<Value>,
    pub solver_calls: usize,
    pub solver_ticks: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lifted_ir: Option<String>,
}

pub const ISA_REPORT_FORMAT: &str = "custom-ir-isa-safety-v1";

fn declared_premises(default_mxcsr: bool) -> Vec<&'static str> {
    let mut premises = vec![
        "single closed acyclic x86-64 function with canonical memory and control guards retained",
        "strict flat-memory return recovery (no AbiPrivateLocals alias premise); ordinary non-stack RAM loads stay unmodeled and fail closed",
        "CPUID basic leaves 0, 1, and (7, 0) modeled as consistent read-only entry lanes; other leaves/subleaves trap pre-effect",
        "x86-64 baseline assumes CPUID.0:EAX >= 1 (basic leaf 1 defined, enforced in solver & replay); CPUID.(EAX=7,ECX=0) requires CPUID.0:EAX >= 7",
        "XGETBV index 0 modeled as read-only XCR0 entry lane with ECX == 0, OSXSAVE, and XSAVE pre-effect guards",
        "independent CPUID.1:ECX bits: SSE3 [0], PCLMULQDQ [1], SSSE3 [9], FMA [12], SSE4.1 [19], SSE4.2 [20], POPCNT [23], XSAVE [26], OSXSAVE [27], AVX [28]",
        "AVX usability requires OSXSAVE, XSAVE, XCR0[2:1]==0b11 and AVX; FMA and AVX2 each additionally require their own CPUID bit",
        "CPUID.7.0:EBX bits BMI1 [3], AVX2 [5], BMI2 [8] each require CPUID.0:EAX >= 7; BMI1/BMI2 do not require AVX or XCR0",
        "CPUID.0:EAX, CPUID feature bits and XCR0 vary independently",
        "unknown feature-bearing encodings and non-legacy encodings outside the exact allowlist fail closed; scalar VEX.LIG forms require L=0",
    ];
    if default_mxcsr {
        premises.push("FP instructions require default MXCSR controls (MXCSR & !0x603f == 0x1f80); rounding mode and sticky flags are free; enforced in solver and replay");
    }
    premises
}

fn entry_ranges(default_mxcsr: bool) -> Vec<(RegId, AbsVal)> {
    let word = AbsVal::top(Width::B32);
    let leaf = (ENV_CPUID_0_EAX, word.restrict_unsigned(1, u64::from(u32::MAX)).expect("nonempty leaf range"));
    if !default_mxcsr {
        return vec![leaf];
    }
    // The modeled FP instructions only update sticky flags, never controls.
    // Constraining entry therefore establishes the profile at every FP site.
    let controls = word.restrict_known_bits(0xffff_8040, 0x1f80).expect("valid default MXCSR controls");
    vec![(MXCSR, controls), leaf]
}

fn serialize_violation_kind<S: serde::Serializer>(kind: &ViolationKind, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.serialize_str(kind.id())
}

fn format_pc(pc: u64) -> String {
    format!("{pc:#x}")
}

fn serialize_pc<S: serde::Serializer>(pc: &u64, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.collect_str(&format_args!("{pc:#x}"))
}

fn base_report(
    label: String,
    entry_pc: u64,
    covered_sites: Vec<CoveredSite>,
    unsupported_sites: Vec<UnsupportedSite>,
    default_mxcsr: bool,
) -> IsaSafetyReport {
    let guarded_sites = covered_sites.iter().filter(|s| s.kind == SiteKind::Feature).count();
    IsaSafetyReport {
        format: ISA_REPORT_FORMAT,
        verdict: IsaVerdict::Unknown,
        model_scope: if default_mxcsr { ISA_FP_MODEL_SCOPE } else { ISA_MODEL_SCOPE },
        label,
        entry_pc: format_pc(entry_pc),
        blocks: 0,
        declared_premises: declared_premises(default_mxcsr),
        covered_sites,
        guarded_sites,
        reachable_guarded_sites: 0,
        vacuous_guarded_sites: 0,
        unsupported_sites,
        violations: Vec::new(),
        refusal_reason: None,
        detail: None,
        control_issue: None,
        solver_calls: 0,
        solver_ticks: 0,
        lifted_ir: None,
    }
}

fn refuse(mut report: IsaSafetyReport, reason: &'static str, detail: String, control_issue: Option<Value>) -> IsaSafetyReport {
    report.verdict = IsaVerdict::Unknown;
    report.refusal_reason = Some(reason);
    report.detail = Some(detail);
    report.control_issue = control_issue;
    report
}

/// Non-vacuous proof token guaranteeing at least one reachable feature-guarded
/// instruction site was checked safe under the declared CPUID/XGETBV model.
///
/// Privately constructed and non-deserializable; cannot be forged from JSON or
/// constructed for baseline functions with zero guarded sites.
#[derive(Clone, Debug)]
pub struct NonVacuousDispatch {
    report: IsaSafetyReport,
}

impl NonVacuousDispatch {
    fn mint(report: IsaSafetyReport) -> Self {
        assert_eq!(report.verdict, IsaVerdict::Safe);
        assert!(report.guarded_sites >= 1, "NonVacuousDispatch requires at least one guarded site");
        assert!(
            report.reachable_guarded_sites >= 1,
            "NonVacuousDispatch requires at least one reachable guarded site"
        );
        assert!(report.violations.is_empty(), "NonVacuousDispatch cannot contain violations");
        assert!(report.refusal_reason.is_none(), "NonVacuousDispatch cannot be refused");
        assert!(report.unsupported_sites.is_empty(), "NonVacuousDispatch cannot have unsupported sites");
        assert!(
            report.covered_sites.iter().any(|s| s.kind == SiteKind::Feature && s.reachable == Some(true)),
            "NonVacuousDispatch must record a reachable guarded site"
        );
        Self { report }
    }

    pub fn report(&self) -> &IsaSafetyReport { &self.report }
    pub fn into_report(self) -> IsaSafetyReport { self.report }
    pub fn guarded_sites(&self) -> usize { self.report.guarded_sites }
    pub fn reachable_guarded_sites(&self) -> usize { self.report.reachable_guarded_sites }
    pub fn vacuous_guarded_sites(&self) -> usize { self.report.vacuous_guarded_sites }
    pub fn covered_sites(&self) -> &[CoveredSite] { &self.report.covered_sites }
}

/// Proof token for a closed acyclic x86-64 function with zero feature-guarded
/// instruction sites (distinct from [`NonVacuousDispatch`]).
///
/// Privately constructed and non-deserializable.
#[derive(Clone, Debug)]
pub struct IsaModel {
    report: IsaSafetyReport,
}

impl IsaModel {
    fn mint(report: IsaSafetyReport) -> Self {
        assert_eq!(report.verdict, IsaVerdict::Safe);
        assert_eq!(report.guarded_sites, 0, "IsaModel represents zero guarded feature sites");
        assert_eq!(report.reachable_guarded_sites, 0);
        assert!(report.violations.is_empty());
        assert!(report.refusal_reason.is_none());
        assert!(report.unsupported_sites.is_empty());
        Self { report }
    }

    pub fn report(&self) -> &IsaSafetyReport { &self.report }
    pub fn into_report(self) -> IsaSafetyReport { self.report }
}

/// Replay-verified violation witnesses under the declared CPUID/XGETBV model.
///
/// Privately constructed and non-deserializable.
#[derive(Clone, Debug)]
pub struct IsaWitnesses {
    report: IsaSafetyReport,
}

impl IsaWitnesses {
    fn mint(report: IsaSafetyReport) -> Self {
        assert_eq!(report.verdict, IsaVerdict::Violation);
        assert!(!report.violations.is_empty(), "IsaWitnesses requires at least one violation");
        Self { report }
    }

    pub fn report(&self) -> &IsaSafetyReport { &self.report }
    pub fn into_report(self) -> IsaSafetyReport { self.report }
    pub fn violations(&self) -> &[IsaViolation] { &self.report.violations }
}

/// Structured refusal or inconclusive outcome from ISA-safety checking.
///
/// Privately constructed and non-deserializable.
#[derive(Clone, Debug)]
pub struct IsaRefusal {
    report: IsaSafetyReport,
}

impl IsaRefusal {
    fn mint(report: IsaSafetyReport) -> Self {
        assert_eq!(report.verdict, IsaVerdict::Unknown);
        assert!(report.violations.is_empty());
        Self { report }
    }

    pub fn report(&self) -> &IsaSafetyReport { &self.report }
    pub fn into_report(self) -> IsaSafetyReport { self.report }
    pub fn reason(&self) -> Option<&'static str> { self.report.refusal_reason }
    pub fn detail(&self) -> Option<&str> { self.report.detail.as_deref() }
}

/// Sealed verdict separating non-vacuous guarded dispatch proofs from baseline
/// functions with no guarded sites, replay-verified violations, and refusals.
#[must_use]
#[derive(Clone, Debug)]
pub enum IsaSafetyVerdict {
    /// At least one reachable guarded feature site was proved safe.
    Safe(NonVacuousDispatch),
    /// Function passed all checks but contains zero guarded feature sites.
    NoGuardedSites(IsaModel),
    /// At least one replay-verified ISA-safety violation was found.
    Violation(IsaWitnesses),
    /// Check refused or inconclusive (including vacuous dispatch).
    Refused(IsaRefusal),
}

impl IsaSafetyVerdict {
    pub fn outcome(&self) -> Outcome {
        match self {
            Self::Safe(_) | Self::NoGuardedSites(_) => Outcome::Holds,
            Self::Violation(_) => Outcome::Refuted,
            Self::Refused(_) => Outcome::Unknown,
        }
    }

    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Safe(_) | Self::NoGuardedSites(_) => 0,
            Self::Violation(_) => 1,
            Self::Refused(_) => 2,
        }
    }

    pub fn report(&self) -> &IsaSafetyReport {
        match self {
            Self::Safe(d) => d.report(),
            Self::NoGuardedSites(m) => m.report(),
            Self::Violation(w) => w.report(),
            Self::Refused(r) => r.report(),
        }
    }

    pub fn into_report(self) -> IsaSafetyReport {
        match self {
            Self::Safe(d) => d.into_report(),
            Self::NoGuardedSites(m) => m.into_report(),
            Self::Violation(w) => w.into_report(),
            Self::Refused(r) => r.into_report(),
        }
    }
}

/// Check one closed, bounded, acyclic x86-64 function for CPUID/XGETBV ISA-feature dispatch safety,
/// returning only the serializable report. Prefer [`check_isa_safety_sealed`] in typed callers.
pub fn check_isa_safety(
    image: &AdmittedImage,
    entry: Address,
    options: IsaCheckOptions,
    emit_ir: bool,
) -> Result<IsaSafetyReport, String> {
    check_isa_safety_sealed(image, entry, options, emit_ir).map(IsaSafetyVerdict::into_report)
}

/// Check one closed, bounded, acyclic x86-64 function for CPUID/XGETBV ISA-feature dispatch safety,
/// returning a sealed [`IsaSafetyVerdict`] that distinguishes non-vacuous [`NonVacuousDispatch`]
/// from [`IsaSafetyVerdict::NoGuardedSites`].
pub fn check_isa_safety_sealed(
    image: &AdmittedImage,
    entry: Address,
    options: IsaCheckOptions,
    emit_ir: bool,
) -> Result<IsaSafetyVerdict, String> {
    if !matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_)) {
        return Err("--isa-safety requires an x86-64 ELF or PE image".into());
    }
    let memory = MachineMemory::new(image, None)?;
    // This specialization changes only checked_mxcsr, which always emits an
    // MXCSR read. Record those reads before optimization so even a dead FP
    // result cannot drop the corresponding premise from the checked function.
    let lifter = FeatureLifter::lossless().and_default_mxcsr();
    let mut default_mxcsr = false;
    let abi = image.abi();
    let spans = memory.readonly.ranges();
    let limits = discovery_limits(true);
    let budget = SolverBudget::new(options.limits.max_calls, options.limits.max_ticks);

    let mut classified = BTreeMap::new();
    let mut decode_error = None::<String>;
    let mut env_collision = None::<String>;
    let discovery = discover::discover_scoped_observed(
        &[entry],
        abi,
        spans,
        limits,
        |root, at| {
            let unit = decode_x86_with_lifter(image, None, &lifter, root, at)?;
            if root == entry
                && let Some(ref lifted) = unit
                && let Some(bundle) = lifted.provenance.get(&Site::Term(BlockId(0)))
                && let Some(src) = bundle.first()
            {
                match classify(Window { address: src.address, bytes: &src.bytes }) {
                    Ok((code, class)) => {
                        let env_read_allowed = matches!(
                            class,
                            InstructionClass::Cpuid | InstructionClass::Xgetbv | InstructionClass::Guarded(_)
                        );
                        for inst in lifted.function.blocks.iter().flat_map(|b| &b.insts) {
                            if matches!(inst.op, Op::ReadReg(MXCSR, _)) {
                                default_mxcsr = true;
                            }
                            if let Op::WriteReg(reg, _) = inst.op
                                && is_env_reg(reg)
                            {
                                env_collision = Some(format!(
                                    "instruction writes private env lane {} at {:#x}",
                                    reg.0, src.address.pc
                                ));
                            } else if let Op::ReadReg(reg, _) = inst.op
                                && is_env_reg(reg)
                                && !env_read_allowed
                            {
                                env_collision = Some(format!(
                                    "non-feature instruction reads private env lane {} at {:#x}",
                                    reg.0, src.address.pc
                                ));
                            }
                        }
                        if class != InstructionClass::BaselineSafe {
                            classified.insert(src.address.pc, (code, class));
                        }
                    }
                    Err(err) => {
                        decode_error = Some(err);
                    }
                }
            }
            Ok(unit)
        },
        None,
        discover::Tails::REFUSED,
        &ir_passes::CANONICAL,
    );

    let kind = if matches!(image.bytes(), ImageBytes::Elf(_)) { "ELF" } else { "PE" };
    let name = image
        .symbols()
        .functions()
        .get(&entry)
        .map_or_else(|| format_pc(entry.pc), |(n, _)| n.clone());
    let label = format!("x86-64 {kind} {name}@{:#x} sha1={} (isa-safety model)", entry.pc, image.digest());

    let mut covered_sites = Vec::new();
    let mut unsupported_sites = Vec::new();
    for (pc, (code, class)) in classified {
        let (kind, requirement, description) = match class {
            InstructionClass::BaselineSafe => continue,
            InstructionClass::UnsupportedFeature { code, encoding, features } => {
                unsupported_sites.push(UnsupportedSite {
                    pc: format_pc(pc),
                    code,
                    encoding,
                    cpuid_features: features,
                });
                continue;
            }
            InstructionClass::Cpuid => (
                SiteKind::Cpuid,
                "cpuid_leaf_0_1_or_7_0",
                "CPUID leaf 0, 1, or (7, 0) with CPUID.0:EAX >= 7",
            ),
            InstructionClass::Xgetbv => (SiteKind::Xgetbv, "xgetbv_0", "ECX == 0 && OSXSAVE && XSAVE"),
            InstructionClass::Guarded(req) => (SiteKind::Feature, req.id(), req.description()),
        };
        let mut mnemonic = format!("{:?}", code.mnemonic());
        mnemonic.make_ascii_lowercase();
        covered_sites.push(CoveredSite {
            pc,
            code: format!("{code:?}"),
            mnemonic,
            kind,
            requirement,
            description,
            reachable: None,
            reach_witness: None,
        });
    }

    let mut out = base_report(label, entry.pc, covered_sites, unsupported_sites, default_mxcsr);
    let mut discovery = match discovery {
        Ok(d) => d,
        Err(err) => return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, "discovery_failed", err, None)))),
    };
    if let Some(err) = decode_error {
        return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, "decode_failed", err, None))));
    }
    if let Some(err) = env_collision {
        return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, "env_lane_collision", err, None))));
    }

    let Some(canonical) = discovery
        .bodies
        .remove(&entry)
        .filter(|body| body.origin() == ir_analysis::BodyOrigin::Decoded)
    else {
        return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, "no_lifted_root", "no lifted root function".into(), None))));
    };

    let control = ControlInventory::new(
        discovery.reentry_call(entry),
        discovery.take_redirected_calls(entry),
        canonical.admitted_windows().to_vec(),
    );
    let provenance = canonical.shared_provenance();
    let prepared = PreparedFunction::from_body(canonical, &memory.readonly, None, false)?;
    out.lifted_ir = emit_ir.then(|| prepared.function().to_string());
    out.blocks = prepared.function().blocks.len();
    let owner = SubjectOwner::new(&prepared);
    let subject = MachineSubject {
        image,
        observation: &ir_passes::CANONICAL,
        body: SubjectData {
            label: out.label.clone(),
            entry: Some(entry),
            admission: None,
            placement: index_placement(image.mapping().placement()),
            boot_mapping: None,
            prepared,
            provenance,
            inlined: vec![],
            retained: vec![],
            calls: None,
            names: None,
            trampolines: BTreeMap::new(),
        },
        control,
        owner,
        premises: default_mxcsr.then_some(Premise::DefaultMxcsr).into_iter().collect(),
        aligned: false,
        mxcsr: default_mxcsr,
        canonical_inputs: false,
        address_guard_policy: crate::claim::AddressGuardPolicy::Retained,
    };

    // 1. Refuse immediately on any unknown/unsupported feature-bearing encoding.
    if let Some(first) = out.unsupported_sites.first() {
        let detail = format!(
            "unsupported feature-bearing encoding {} ({}, features={:?}) at {}",
            first.code, first.encoding, first.cpuid_features, first.pc
        );
        return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, "unsupported_feature_encoding", detail, None))));
    }

    // 2. Verify closed control flow (rejects open CFG, indirect jumps, calls, synthetic exits).
    let assessment = assess_control(&subject);
    if let ControlAssessment::Open(issue) = assessment {
        return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, "open_cfg", issue.to_string(), Some(issue.record())))));
    }

    // 3. Reject incomplete discovery, including any residual synthetic FP guard.
    let frame = subject.return_frame().ok();
    let return_pcs: BTreeSet<u64> = subject
        .prepared
        .function()
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(n, _)| {
            let id = BlockId(n as u32);
            (frame.is_some_and(|fr| machine_return(fr, id)))
                .then(|| unambiguous_term_pc(&subject.provenance, id))
                .flatten()
        })
        .collect();
    for diag in &discovery.graph.diagnostics {
        let benign = match &diag.kind {
            DiagnosticKind::MachineReturn => true,
            DiagnosticKind::ResidualIndirect => return_pcs.contains(&diag.source.pc),
            DiagnosticKind::Unavailable
            | DiagnosticKind::DecodeFailed(_)
            | DiagnosticKind::InvalidLift(_)
            | DiagnosticKind::UnsupportedInstruction
            | DiagnosticKind::MxcsrControlGuard
            | DiagnosticKind::InvalidTarget
            | DiagnosticKind::FunctionLimit
            | DiagnosticKind::BlockLimit
            | DiagnosticKind::IndirectLimit
            | DiagnosticKind::IndirectAnalysisLimit
            | DiagnosticKind::ReadOnlyBytesUnavailable
            | DiagnosticKind::ValueBudgetExceeded
            | DiagnosticKind::ValueAnalysisFailed(_)
            | DiagnosticKind::ResolverFailed(_)
            | DiagnosticKind::ResolverStopped(_)
            | DiagnosticKind::ObservedGuard
            | DiagnosticKind::ObservedExternalEntry => false,
        };
        if !benign {
            return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(
                out,
                "incomplete_discovery",
                format!("discovery diagnostic {:?} at {:#x}", diag.kind, diag.source.pc),
                None,
            ))));
        }
    }

    let function = subject.prepared.function();
    // 4. Reject loops (bounded acyclic single-function proof subject only).
    if !is_acyclic(function) {
        return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(
            out,
            "loop_not_bounded",
            "function contains a loop; --isa-safety requires an acyclic CFG".into(),
            None,
        ))));
    }

    // 5. Verify provenance integrity and that private env lanes remain strictly read-only.
    if let Some(reason) = check_provenance_and_env_isolation(function, &subject.provenance) {
        return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, reason.0, reason.1, None))));
    }

    // 6. Collect all pre-effect ISA violation traps (and reject non-terminal ISA traps).
    let mut trap_sites = Vec::new();
    for (n, bb) in function.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        for (j, inst) in bb.insts.iter().enumerate() {
            if let Op::Trap(reason) = inst.op
                && is_isa_trap(reason)
                && !(j + 1 == bb.insts.len() && bb.term == Term::TrapExit(reason))
            {
                return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(
                    out,
                    "non_terminal_isa_trap",
                    format!("non-terminal ISA trap {reason} at bb{n}:{j}"),
                    None,
                ))));
            }
        }
        if let Term::TrapExit(reason) = bb.term
            && let Some(kind) = ViolationKind::from_trap_reason(reason)
        {
            let Some(pc) = unambiguous_term_pc(&subject.provenance, id) else {
                return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(
                    out,
                    "ambiguous_provenance",
                    format!("ISA trap block bb{n} lacks unambiguous source PC"),
                    None,
                ))));
            };
            trap_sites.push((pc, kind, id));
        }
    }
    trap_sites.sort_by_key(|&(pc, kind, id)| (pc, kind, id.0));

    // 7. Bounded reachability check on every ISA trap exit (without ordinary RAM modeling).
    let entry_ranges = entry_ranges(default_mxcsr);
    let scope = ir_sat::check::Scope::new(&subject.prepared, options.limits)
        .with_solver_budget(&budget)
        .with_replay_steps(options.replay_steps)
        .with_entry_ranges(&entry_ranges)?
        .without_ram_values();

    let mut violations = Vec::new();
    let mut first_unknown = None::<String>;
    let mut unknown_count = 0usize;
    for (pc, kind, block_id) in trap_sites {
        let report = check::reach_site_with_options(
            &scope,
            Site::Term(block_id),
            CheckOptions { require_reachable: true },
        )?;
        match report.verdict {
            Verdict::Witnessed(witness) => {
                violations.push(IsaViolation {
                    pc: format_pc(pc),
                    block: block_id.0,
                    kind,
                    requirement: kind.requirement(),
                    replay_verified: true,
                    replay_scope: out.model_scope,
                    cpu_env: extract_cpu_env(&witness),
                });
            }
            Verdict::Proved => {}
            Verdict::Unknown(why) => {
                unknown_count += 1;
                if first_unknown.is_none() {
                    first_unknown = Some(format!("{} at {} (bb{}): {why}", kind.id(), format_pc(pc), block_id.0));
                }
            }
        }
    }

    (out.solver_calls, out.solver_ticks) = budget.work();
    if !violations.is_empty() {
        out.verdict = IsaVerdict::Violation;
        let mut detail = format!(
            "{} replay-verified ISA-safety violation(s) under declared feature model (first: {} at {})",
            violations.len(),
            violations[0].kind.id(),
            violations[0].pc
        );
        if unknown_count > 0 {
            detail.push_str(&format!("; {unknown_count} additional trap site(s) inconclusive"));
        }
        out.detail = Some(detail);
        out.violations = violations;
        return Ok(IsaSafetyVerdict::Violation(IsaWitnesses::mint(out)));
    }

    if let Some(why) = first_unknown {
        return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, "solver_unknown", why, None))));
    }

    // 8. Non-vacuity check: verify reachability of post-guard execution sites for guarded instructions.
    let post_guard = post_guard_sites(function, &subject.provenance);
    let mut reachable_guarded_sites = 0usize;
    let mut vacuous_guarded_sites = 0usize;
    for site in &mut out.covered_sites {
        if site.kind != SiteKind::Feature {
            continue;
        }
        let Some(&body_site) = post_guard.get(&site.pc) else {
            site.reachable = Some(false);
            vacuous_guarded_sites += 1;
            continue;
        };
        let reach = check::reach_site_with_options(
            &scope,
            body_site,
            CheckOptions { require_reachable: true },
        )?;
        match reach.verdict {
            Verdict::Witnessed(witness) => {
                site.reachable = Some(true);
                site.reach_witness = Some(extract_cpu_env(&witness));
                reachable_guarded_sites += 1;
            }
            Verdict::Proved => {
                site.reachable = Some(false);
                vacuous_guarded_sites += 1;
            }
            Verdict::Unknown(why) => {
                let detail = format!("guarded site {:#x} reachability inconclusive: {why}", site.pc);
                (out.solver_calls, out.solver_ticks) = budget.work();
                out.reachable_guarded_sites = reachable_guarded_sites;
                out.vacuous_guarded_sites = vacuous_guarded_sites;
                return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, "reachability_unknown", detail, None))));
            }
        }
    }

    (out.solver_calls, out.solver_ticks) = budget.work();
    out.reachable_guarded_sites = reachable_guarded_sites;
    out.vacuous_guarded_sites = vacuous_guarded_sites;
    if out.guarded_sites > 0 && reachable_guarded_sites == 0 {
        let detail = format!(
            "refused: vacuous dispatch (0/{} guarded site(s) reachable under declared CPU feature model)",
            out.guarded_sites
        );
        return Ok(IsaSafetyVerdict::Refused(IsaRefusal::mint(refuse(out, "vacuous_dispatch", detail, None))));
    }
    out.verdict = IsaVerdict::Safe;
    if out.guarded_sites == 0 {
        out.detail = Some("safe under declared CPU feature model (0 guarded feature sites)".into());
        return Ok(IsaSafetyVerdict::NoGuardedSites(IsaModel::mint(out)));
    }
    out.detail = Some(if vacuous_guarded_sites == 0 {
        format!(
            "safe under declared CPU feature model ({reachable_guarded_sites}/{} guarded site(s) confirmed reachable)",
            out.guarded_sites
        )
    } else {
        format!(
            "safe under declared CPU feature model ({reachable_guarded_sites}/{} guarded site(s) confirmed reachable, {vacuous_guarded_sites} vacuous)",
            out.guarded_sites
        )
    });
    Ok(IsaSafetyVerdict::Safe(NonVacuousDispatch::mint(out)))
}

fn unambiguous_site_pc(provenance: &Provenance, site: Site) -> Option<u64> {
    let bundle = provenance.get(&site)?;
    let first = bundle.first()?.address;
    bundle.iter().all(|s| s.address == first).then_some(first.pc)
}

fn unambiguous_term_pc(provenance: &Provenance, block: BlockId) -> Option<u64> {
    unambiguous_site_pc(provenance, Site::Term(block))
}

fn check_provenance_and_env_isolation(
    function: &Function,
    provenance: &Provenance,
) -> Option<(&'static str, String)> {
    for (n, bb) in function.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        let Some(term_pc) = unambiguous_term_pc(provenance, id) else {
            return Some(("ambiguous_provenance", format!("block bb{n} terminator lacks unambiguous provenance")));
        };
        for (j, inst) in bb.insts.iter().enumerate() {
            let site = Site::Inst(id, j);
            if let Some(bundle) = provenance.get(&site) {
                let Some(first) = bundle.first().map(|s| s.address) else {
                    return Some(("ambiguous_provenance", format!("bb{n}:{j} has empty provenance bundle")));
                };
                if !bundle.iter().all(|s| s.address == first) {
                    return Some(("ambiguous_provenance", format!("bb{n}:{j} has ambiguous provenance bundle")));
                }
            }
            if let Op::WriteReg(reg, _) = inst.op
                && is_env_reg(reg)
            {
                return Some((
                    "env_lane_collision",
                    format!("instruction writes private env lane {} at {term_pc:#x}", reg.0),
                ));
            }
        }
    }
    None
}

fn is_isa_guard_branch(function: &Function, bb: &ir_core::ast::Block) -> bool {
    let Term::BranchIf { no, .. } = &bb.term else {
        return false;
    };
    function
        .blocks
        .get(no.block.0 as usize)
        .is_some_and(|target| matches!(target.term, Term::TrapExit(r) if is_isa_trap(r)))
}

// Index the last guard of each chain once. Never use its potentially shared
// `yes` destination: CFG forwarding can merge it with a bypass path. We already
// proved every ISA trap unreachable, so reaching this terminator implies success.
fn post_guard_sites(function: &Function, provenance: &Provenance) -> BTreeMap<u64, Site> {
    let mut sites = BTreeMap::new();
    for (n, bb) in function.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        let Term::BranchIf { yes, .. } = &bb.term else {
            continue;
        };
        if !is_isa_guard_branch(function, bb) {
            continue;
        }
        let Some(pc) = unambiguous_term_pc(provenance, id) else {
            continue;
        };
        let target = &function.blocks[yes.block.0 as usize];
        if matches!(target.term, Term::TrapExit(r) if is_isa_trap(r))
            || (is_isa_guard_branch(function, target) && unambiguous_term_pc(provenance, yes.block) == Some(pc))
        {
            continue;
        }
        sites.entry(pc).or_insert(Site::Term(id));
    }
    sites
}

fn bit_set(word: u32, bit: u16) -> bool {
    (word >> bit) & 1 != 0
}

fn format_bits_hex(bits: &ir_core::ast::Bits) -> String {
    use std::fmt::Write;
    if bits.width().bits() <= 64 {
        return format!("{:#x}", bits.low_u64());
    }
    let bytes = bits.to_le_bytes();
    let mut digits = String::with_capacity(bytes.len() * 2);
    for &b in bytes.iter().rev() {
        let _ = write!(digits, "{b:02x}");
    }
    let trimmed = digits.trim_start_matches('0');
    if trimmed.is_empty() {
        "0x0".to_owned()
    } else {
        format!("0x{trimmed}")
    }
}

fn extract_cpu_env(witness: &Witness) -> CpuEnvAssignment {
    let get32 = |reg: RegId| witness.registers.get(&reg).map(|b| b.low_u64() as u32);
    let get64 = |reg: RegId| witness.registers.get(&reg).map(|b| b.low_u64());
    let mut env = CpuEnvAssignment {
        cpuid_0_eax: get32(ENV_CPUID_0_EAX),
        cpuid_0_ebx: get32(ENV_CPUID_0_EBX),
        cpuid_0_ecx: get32(ENV_CPUID_0_ECX),
        cpuid_0_edx: get32(ENV_CPUID_0_EDX),
        cpuid_1_eax: get32(ENV_CPUID_1_EAX),
        cpuid_1_ebx: get32(ENV_CPUID_1_EBX),
        cpuid_1_ecx: get32(ENV_CPUID_1_ECX),
        cpuid_1_edx: get32(ENV_CPUID_1_EDX),
        cpuid_7_0_eax: get32(ENV_CPUID_7_0_EAX),
        cpuid_7_0_ebx: get32(ENV_CPUID_7_0_EBX),
        cpuid_7_0_ecx: get32(ENV_CPUID_7_0_ECX),
        cpuid_7_0_edx: get32(ENV_CPUID_7_0_EDX),
        xcr0: get64(ENV_XCR0),
        decoded_flags: BTreeMap::new(),
        entry_registers: BTreeMap::new(),
        memory: witness
            .memory
            .iter()
            .map(|(&addr, &byte)| (format!("{addr:#x}"), format!("{byte:#04x}")))
            .collect(),
        inputs: witness
            .inputs
            .iter()
            .map(|reply| WitnessInputReply {
                block: reply.site.0.0,
                inst: reply.site.1,
                source: reply.source,
                value: format_bits_hex(&reply.value),
            })
            .collect(),
    };
    if let Some(c1) = env.cpuid_1_ecx {
        for (name, bit) in [
            (FeatureReq::Sse3.id(), CPUID_1_ECX_SSE3_BIT),
            (FeatureReq::Pclmulqdq.id(), CPUID_1_ECX_PCLMULQDQ_BIT),
            (FeatureReq::Ssse3.id(), CPUID_1_ECX_SSSE3_BIT),
            (FeatureReq::Fma.id(), CPUID_1_ECX_FMA_BIT),
            (FeatureReq::Sse4_1.id(), CPUID_1_ECX_SSE4_1_BIT),
            (FeatureReq::Sse4_2.id(), CPUID_1_ECX_SSE4_2_BIT),
            (FeatureReq::Popcnt.id(), CPUID_1_ECX_POPCNT_BIT),
            ("xsave", CPUID_1_ECX_XSAVE_BIT),
            ("osxsave", CPUID_1_ECX_OSXSAVE_BIT),
            (FeatureReq::Avx.id(), CPUID_1_ECX_AVX_BIT),
        ] {
            env.decoded_flags.insert(name, bit_set(c1, bit));
        }
    }
    if let Some(c7) = env.cpuid_7_0_ebx {
        for (req, bit) in [
            (FeatureReq::Bmi1, CPUID_7_0_EBX_BMI1_BIT),
            (FeatureReq::Avx2, CPUID_7_0_EBX_AVX2_BIT),
            (FeatureReq::Bmi2, CPUID_7_0_EBX_BMI2_BIT),
        ] {
            env.decoded_flags.insert(req.id(), bit_set(c7, bit));
        }
    }
    if let Some(xcr0) = env.xcr0 {
        env.decoded_flags.insert("xcr0_xmm", (xcr0 & 0b010) != 0);
        env.decoded_flags.insert("xcr0_ymm", (xcr0 & 0b100) != 0);
    }
    for (&reg, val) in &witness.registers {
        if is_env_reg(reg) {
            continue;
        }
        let name = arch_common::registers::x86::BANK
            .name(reg)
            .map_or_else(|| format!("reg{}", reg.0), str::to_owned);
        env.entry_registers.insert(name, format_bits_hex(val));
    }
    env
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::{Lifter, registers::x86::LONG};
    use ir_core::ast::{Bits, TrapReason};
    use ir_passes::ReadOnlyImage;
    use ir_sat::check::{InputReply, Scope};
    use std::borrow::Cow;

    #[test]
    fn fma_control_premise_excludes_synthetic_exit_and_rejects_bad_replays() -> Result<(), String> {
        // Use the lossless lift as an independent oracle for the profile
        // specialized away by and_default_mxcsr in the ISA checker.
        let lifted = FeatureLifter::lossless().lift(Window {
            address: Address { context: LONG, pc: 0x1000 },
            bytes: &[0xc4, 0xe2, 0x71, 0x99, 0xc2], // vfmadd132ss xmm0, xmm1, xmm2
        })?;
        let trap = |reason| {
            let n = lifted.function.blocks.iter().position(|b| b.term == Term::TrapExit(reason))
                .expect("trap in lossless FMA lift");
            BlockId(n as u32)
        };
        let fp = trap(TrapReason::FpControlState);
        let missing = trap(ViolationKind::MissingFma.trap_reason());
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&lifted.function), &image, None, false)?;
        let scope = Scope::new(&prepared, Limits::default());
        let unrestricted = entry_ranges(false);
        assert!(matches!(check::reach(&scope.with_entry_ranges(&unrestricted)?, fp)?, Verdict::Witnessed(_)));

        let ranges = entry_ranges(true);
        let scope = scope.with_entry_ranges(&ranges)?;
        assert_eq!(check::reach(&scope, fp)?, Verdict::Proved);
        let Verdict::Witnessed(witness) = check::reach(&scope, missing)? else {
            panic!("MXCSR controls must not imply FMA support");
        };
        let mut witness = witness.into_candidate();
        let site = Site::Term(missing);
        scope.replay_reach(site, &witness)?;
        witness.registers.remove(&MXCSR).expect("entry premise retained even before FP effects");
        assert!(scope.replay_reach(site, &witness).is_err());
        for invalid in [0x1f00, 0x1fc0, 0x9f80, 0x11f80] {
            witness.registers.insert(MXCSR, Bits::from_u64(Width::B32, invalid));
            assert!(scope.replay_reach(site, &witness).is_err(), "accepted MXCSR {invalid:#x}");
        }
        witness.registers.insert(MXCSR, Bits::from_u64(Width::B32, 0x7fbf));
        scope.replay_reach(site, &witness)
    }

    #[test]
    fn extract_cpu_env_preserves_wide_regs_memory_and_inputs() {
        let wide_w = Width::new(128).expect("128-bit width");
        let mut bytes = [0u8; 16];
        bytes[0] = 0xef;
        bytes[15] = 0x12;
        let mut witness = Witness::default();
        witness.registers.insert(RegId(32), Bits::from_le_bytes(wide_w, &bytes));
        witness.registers.insert(ENV_CPUID_0_EAX, Bits::from_u64(Width::B32, 7));
        witness.memory.insert(0x2000, 0xab);
        witness.inputs.push(InputReply {
            invocation: ir_sat::receipt::InvocationPath(Box::new([])),
            site: (BlockId(1), 2),
            source: 0,
            value: Bits::from_u64(Width::B16, 0x202),
        });
        let env = extract_cpu_env(&witness);
        assert_eq!(env.cpuid_0_eax, Some(7));
        assert_eq!(
            env.entry_registers.get("xmm0").map(String::as_str),
            Some("0x120000000000000000000000000000ef")
        );
        assert_eq!(env.memory.get("0x2000").map(String::as_str), Some("0xab"));
        assert_eq!(env.inputs.len(), 1);
        assert_eq!(env.inputs[0].value, "0x202");
    }
}
