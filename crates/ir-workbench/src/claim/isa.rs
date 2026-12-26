//! Bounded single-function CPUID/XGETBV ISA-feature dispatch safety checking.
//!
//! Uses `arch_x86::feature::FeatureLifter::lossless()` (keeping canonical memory
//! and control checks intact) and reuses `prepare.rs` decoding plus `ir_sat::check`
//! bounded reachability and concrete witness replay.
//!
//! Verdicts are strictly scoped to the declared feature model — never an
//! unconditional native-machine certificate.
use super::{
    Outcome, SubjectData, SubjectOwner,
    cartridge::discovery_limits,
    control::{ControlAssessment, ControlInventory, assess_control, machine_return},
    prepare::{MachineMemory, decode_x86_with_lifter, index_placement},
};
use crate::claim::MachineSubject;
use arch_x86::feature::{
    CPUID_1_ECX_AVX_BIT, CPUID_1_ECX_OSXSAVE_BIT, CPUID_1_ECX_PCLMULQDQ_BIT, CPUID_1_ECX_SSE4_2_BIT,
    CPUID_1_ECX_SSSE3_BIT, CPUID_1_ECX_XSAVE_BIT, CPUID_7_0_EBX_AVX2_BIT, ENV_CPUID_0_EAX, ENV_CPUID_0_EBX,
    ENV_CPUID_0_ECX, ENV_CPUID_0_EDX, ENV_CPUID_1_EAX, ENV_CPUID_1_EBX, ENV_CPUID_1_ECX, ENV_CPUID_1_EDX,
    ENV_CPUID_7_0_EAX, ENV_CPUID_7_0_EBX, ENV_CPUID_7_0_ECX, ENV_CPUID_7_0_EDX, ENV_XCR0, FeatureLifter, FeatureReq,
    InstructionClass, ViolationKind, classify_bytes, is_env_reg, is_isa_trap,
};
use ir_analysis::{
    discover::{self, DiagnosticKind},
    view::PreparedFunction,
};
use ir_core::{
    ast::{BlockId, Function, Op, RegId, Term},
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

/// One decoded dispatch or feature-guarded instruction site.
#[derive(Clone, Debug, Serialize)]
pub struct CoveredSite {
    pub pc: String,
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub requirement: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub description: Option<&'static str>,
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
    pub kind: &'static str,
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

fn declared_premises() -> Vec<&'static str> {
    vec![
        "single closed acyclic x86-64 function under lossless lifting (canonical memory and control guards retained)",
        "strict flat-memory return recovery (no AbiPrivateLocals alias premise); ordinary non-stack RAM loads stay unmodeled and fail closed",
        "CPUID basic leaves 0, 1, and (7, 0) modeled as consistent read-only entry lanes; other leaves/subleaves trap pre-effect",
        "x86-64 baseline assumes CPUID basic leaf 1 is defined; CPUID.(EAX=7,ECX=0) requires CPUID.0:EAX >= 7",
        "XGETBV index 0 modeled as read-only XCR0 entry lane with ECX == 0, OSXSAVE, and XSAVE pre-effect guards",
        "XSAVE (CPUID.1:ECX[26]), OSXSAVE ([27]), AVX ([28]), CPUID.0:EAX, CPUID.7.0:EBX[5], and XCR0 are independent symbolic fields",
        "unknown feature-bearing encodings and non-legacy encodings outside the exact iced_x86::Code allowlist fail closed",
    ]
}

fn format_pc(pc: u64) -> String {
    format!("{pc:#x}")
}

fn base_report(
    label: String,
    entry_pc: u64,
    blocks: usize,
    covered_sites: Vec<CoveredSite>,
    unsupported_sites: Vec<UnsupportedSite>,
    budget: &SolverBudget,
    lifted_ir: Option<String>,
) -> IsaSafetyReport {
    let guarded_sites = covered_sites.iter().filter(|s| s.kind == "feature").count();
    let (solver_calls, solver_ticks) = budget.work();
    IsaSafetyReport {
        format: ISA_REPORT_FORMAT,
        verdict: IsaVerdict::Unknown,
        model_scope: ISA_MODEL_SCOPE,
        label,
        entry_pc: format_pc(entry_pc),
        blocks,
        declared_premises: declared_premises(),
        covered_sites,
        guarded_sites,
        reachable_guarded_sites: 0,
        vacuous_guarded_sites: 0,
        unsupported_sites,
        violations: Vec::new(),
        refusal_reason: None,
        detail: None,
        control_issue: None,
        solver_calls,
        solver_ticks,
        lifted_ir,
    }
}

fn refuse(mut report: IsaSafetyReport, reason: &'static str, detail: String, control_issue: Option<Value>) -> IsaSafetyReport {
    report.verdict = IsaVerdict::Unknown;
    report.refusal_reason = Some(reason);
    report.detail = Some(detail);
    report.control_issue = control_issue;
    report
}

/// Check one closed, bounded, acyclic x86-64 function for CPUID/XGETBV ISA-feature dispatch safety.
pub fn check_isa_safety(
    image: &AdmittedImage,
    entry: Address,
    options: IsaCheckOptions,
    emit_ir: bool,
) -> Result<IsaSafetyReport, String> {
    if !matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_)) {
        return Err("--isa-safety requires an x86-64 ELF or PE image".into());
    }
    let memory = MachineMemory::new(image, None)?;
    let lifter = FeatureLifter::lossless();
    let abi = image.abi();
    let spans = memory.readonly.ranges();
    let limits = discovery_limits(true);
    let budget = SolverBudget::new(options.limits.max_calls, options.limits.max_ticks);

    let mut classified = BTreeMap::<u64, InstructionClass>::new();
    let mut unsupported_sites = Vec::new();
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
                match classify_bytes(&src.bytes, src.address.pc) {
                    Ok(class) => {
                        let env_read_allowed = matches!(
                            class,
                            InstructionClass::Cpuid | InstructionClass::Xgetbv | InstructionClass::Guarded(_)
                        );
                        for inst in lifted.function.blocks.iter().flat_map(|b| &b.insts) {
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
                        if let InstructionClass::UnsupportedFeature { ref code, ref encoding, ref features } = class
                            && !classified.contains_key(&src.address.pc)
                        {
                            unsupported_sites.push(UnsupportedSite {
                                pc: format_pc(src.address.pc),
                                code: code.clone(),
                                encoding: encoding.clone(),
                                cpuid_features: features.clone(),
                            });
                        }
                        classified.insert(src.address.pc, class);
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

    let mut discovery = match discovery {
        Ok(d) => d,
        Err(err) => {
            return Ok(refuse(
                base_report(label, entry.pc, 0, Vec::new(), unsupported_sites, &budget, None),
                "discovery_failed",
                err,
                None,
            ));
        }
    };
    let mut covered_sites = build_covered_sites(&classified);
    if let Some(err) = decode_error {
        return Ok(refuse(
            base_report(label, entry.pc, 0, covered_sites, unsupported_sites, &budget, None),
            "decode_failed",
            err,
            None,
        ));
    }
    if let Some(err) = env_collision {
        return Ok(refuse(
            base_report(label, entry.pc, 0, covered_sites, unsupported_sites, &budget, None),
            "env_lane_collision",
            err,
            None,
        ));
    }

    let Some(canonical) = discovery
        .bodies
        .remove(&entry)
        .filter(|body| body.origin() == ir_analysis::BodyOrigin::Decoded)
    else {
        return Ok(refuse(
            base_report(label, entry.pc, 0, covered_sites, unsupported_sites, &budget, None),
            "no_lifted_root",
            "no lifted root function".into(),
            None,
        ));
    };

    let control = ControlInventory::new(
        discovery.reentry_call(entry),
        discovery.take_redirected_calls(entry),
        canonical.admitted_windows().to_vec(),
    );
    let provenance = canonical.shared_provenance();
    let prepared = PreparedFunction::from_body(canonical, &memory.readonly, None, false)?;
    let lifted_ir = emit_ir.then(|| prepared.function().to_string());
    let block_count = prepared.function().blocks.len();
    let owner = SubjectOwner::new(&prepared);
    let subject = MachineSubject {
        image,
        observation: &ir_passes::CANONICAL,
        body: SubjectData {
            label: label.clone(),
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
        premises: vec![],
        aligned: false,
        mxcsr: false,
        canonical_inputs: false,
    };

    // 1. Refuse immediately on any unknown/unsupported feature-bearing encoding.
    if !unsupported_sites.is_empty() {
        let first = &unsupported_sites[0];
        let detail = format!(
            "unsupported feature-bearing encoding {} ({}, features={:?}) at {}",
            first.code, first.encoding, first.cpuid_features, first.pc
        );
        return Ok(refuse(
            base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir),
            "unsupported_feature_encoding",
            detail,
            None,
        ));
    }

    // 2. Verify closed control flow (rejects open CFG, indirect jumps, calls, synthetic exits).
    let assessment = assess_control(&subject);
    if let ControlAssessment::Open(issue) = assessment {
        return Ok(refuse(
            base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir),
            "open_cfg",
            issue.to_string(),
            Some(issue.record()),
        ));
    }

    // 3. Reject unexpected discovery diagnostics (anything except MachineReturn or proved ResidualIndirect).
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
            return Ok(refuse(
                base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir),
                "incomplete_discovery",
                format!("discovery diagnostic {:?} at {:#x}", diag.kind, diag.source.pc),
                None,
            ));
        }
    }

    let function = subject.prepared.function();
    // 4. Reject loops (bounded acyclic single-function proof subject only).
    if !is_acyclic(function) {
        return Ok(refuse(
            base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir),
            "loop_not_bounded",
            "function contains a loop; --isa-safety requires an acyclic CFG".into(),
            None,
        ));
    }

    // 5. Verify provenance integrity and that private env lanes remain strictly read-only.
    if let Some(reason) = check_provenance_and_env_isolation(function, &subject.provenance) {
        return Ok(refuse(
            base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir),
            reason.0,
            reason.1,
            None,
        ));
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
                return Ok(refuse(
                    base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir),
                    "non_terminal_isa_trap",
                    format!("non-terminal ISA trap {reason} at bb{n}:{j}"),
                    None,
                ));
            }
        }
        if let Term::TrapExit(reason) = bb.term
            && let Some(kind) = ViolationKind::from_trap_reason(reason)
        {
            let Some(pc) = unambiguous_term_pc(&subject.provenance, id) else {
                return Ok(refuse(
                    base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir),
                    "ambiguous_provenance",
                    format!("ISA trap block bb{n} lacks unambiguous source PC"),
                    None,
                ));
            };
            trap_sites.push((pc, kind, id));
        }
    }
    trap_sites.sort_by_key(|&(pc, kind, id)| (pc, kind, id.0));

    // 7. Bounded reachability check on every ISA trap exit (without ordinary RAM modeling).
    let scope = ir_sat::check::Scope::new(&subject.prepared, options.limits)
        .with_solver_budget(&budget)
        .with_replay_steps(options.replay_steps)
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
                    kind: kind.id(),
                    requirement: kind.requirement(),
                    replay_verified: true,
                    replay_scope: ISA_MODEL_SCOPE,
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

    if !violations.is_empty() {
        let mut out = base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir);
        out.verdict = IsaVerdict::Violation;
        let mut detail = format!(
            "{} replay-verified ISA-safety violation(s) under declared feature model (first: {} at {})",
            violations.len(),
            violations[0].kind,
            violations[0].pc
        );
        if unknown_count > 0 {
            detail.push_str(&format!("; {unknown_count} additional trap site(s) inconclusive"));
        }
        out.detail = Some(detail);
        out.violations = violations;
        return Ok(out);
    }

    if let Some(why) = first_unknown {
        return Ok(refuse(
            base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir),
            "solver_unknown",
            why,
            None,
        ));
    }

    // 8. Non-vacuity check: verify reachability of post-guard execution sites for guarded instructions.
    let mut reachable_guarded_sites = 0usize;
    let mut vacuous_guarded_sites = 0usize;
    for site in &mut covered_sites {
        if site.kind != "feature" {
            continue;
        }
        let pc = u64::from_str_radix(site.pc.trim_start_matches("0x"), 16)
            .map_err(|e| format!("invalid site PC {}: {e}", site.pc))?;
        let Some(body_site) = find_post_guard_site(function, &subject.provenance, pc) else {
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
                let detail = format!("guarded site {} reachability inconclusive: {why}", site.pc);
                return Ok(refuse(
                    base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir),
                    "reachability_unknown",
                    detail,
                    None,
                ));
            }
        }
    }

    let mut out = base_report(label, entry.pc, block_count, covered_sites, unsupported_sites, &budget, lifted_ir);
    out.reachable_guarded_sites = reachable_guarded_sites;
    out.vacuous_guarded_sites = vacuous_guarded_sites;
    if out.guarded_sites > 0 && reachable_guarded_sites == 0 {
        let detail = format!(
            "refused: vacuous dispatch (0/{} guarded site(s) reachable under declared CPU feature model)",
            out.guarded_sites
        );
        return Ok(refuse(out, "vacuous_dispatch", detail, None));
    }
    out.verdict = IsaVerdict::Safe;
    out.detail = Some(if out.guarded_sites == 0 {
        "safe under declared CPU feature model (0 guarded feature sites)".into()
    } else if vacuous_guarded_sites == 0 {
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
    Ok(out)
}

fn build_covered_sites(classified: &BTreeMap<u64, InstructionClass>) -> Vec<CoveredSite> {
    classified
        .iter()
        .filter_map(|(&pc, class)| match class {
            InstructionClass::BaselineSafe | InstructionClass::UnsupportedFeature { .. } => None,
            InstructionClass::Cpuid => Some(CoveredSite {
                pc: format_pc(pc),
                kind: "cpuid",
                requirement: Some("cpuid_leaf_0_1_or_7_0"),
                description: Some("CPUID leaf 0, 1, or (7, 0) with CPUID.0:EAX >= 7"),
                reachable: None,
                reach_witness: None,
            }),
            InstructionClass::Xgetbv => Some(CoveredSite {
                pc: format_pc(pc),
                kind: "xgetbv",
                requirement: Some("xgetbv_0"),
                description: Some("ECX == 0 && OSXSAVE && XSAVE"),
                reachable: None,
                reach_witness: None,
            }),
            InstructionClass::Guarded(req) => Some(CoveredSite {
                pc: format_pc(pc),
                kind: "feature",
                requirement: Some(req.id()),
                description: Some(req.description()),
                reachable: None,
                reach_witness: None,
            }),
        })
        .collect()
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

fn find_post_guard_site(function: &Function, provenance: &Provenance, target_pc: u64) -> Option<Site> {
    let mut guard_blocks = BTreeSet::new();
    let mut yes_targets = Vec::new();
    for (n, bb) in function.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if is_isa_guard_branch(function, bb)
            && unambiguous_term_pc(provenance, id) == Some(target_pc)
            && let Term::BranchIf { yes, .. } = &bb.term
        {
            guard_blocks.insert(id);
            yes_targets.push(yes.block);
        }
    }
    // The `yes` edge exiting the last pre-effect guard branch for `target_pc` is the
    // exact post-guard body block, even when canonicalization merged its writes forward.
    for target in yes_targets {
        if guard_blocks.contains(&target) {
            continue;
        }
        let bb = &function.blocks[target.0 as usize];
        if matches!(bb.term, Term::TrapExit(r) if is_isa_trap(r)) {
            continue;
        }
        return Some(if bb.insts.is_empty() {
            Site::Term(target)
        } else {
            Site::Inst(target, 0)
        });
    }
    let mut fallback = None;
    for (n, bb) in function.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if matches!(bb.term, Term::TrapExit(r) if is_isa_trap(r)) || guard_blocks.contains(&id) {
            continue;
        }
        if unambiguous_term_pc(provenance, id) != Some(target_pc) {
            continue;
        }
        for (j, inst) in bb.insts.iter().enumerate() {
            let site = Site::Inst(id, j);
            if matches!(inst.op, Op::WriteReg(r, _) if !is_env_reg(r)) || matches!(inst.op, Op::WriteMem(_)) {
                return Some(site);
            }
        }
        if fallback.is_none() {
            fallback = Some(Site::Term(id));
        }
    }
    fallback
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
        env.decoded_flags.insert("pclmulqdq", bit_set(c1, CPUID_1_ECX_PCLMULQDQ_BIT));
        env.decoded_flags.insert("ssse3", bit_set(c1, CPUID_1_ECX_SSSE3_BIT));
        env.decoded_flags.insert("sse4_2", bit_set(c1, CPUID_1_ECX_SSE4_2_BIT));
        env.decoded_flags.insert("xsave", bit_set(c1, CPUID_1_ECX_XSAVE_BIT));
        env.decoded_flags.insert("osxsave", bit_set(c1, CPUID_1_ECX_OSXSAVE_BIT));
        env.decoded_flags.insert("avx", bit_set(c1, CPUID_1_ECX_AVX_BIT));
    }
    if let Some(c7) = env.cpuid_7_0_ebx {
        env.decoded_flags.insert("avx2", bit_set(c7, CPUID_7_0_EBX_AVX2_BIT));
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

/// Convenience helper for callers that already resolved a `FeatureReq`.
pub fn feature_req_id(req: FeatureReq) -> &'static str {
    req.id()
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::{Bits, Width};
    use ir_sat::check::InputReply;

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
