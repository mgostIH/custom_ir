//! Authenticated symbolless ELF64 admission and baseline engines for Arms `A`, `B`, and `C`.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    time::Instant,
};

use arch_common::{hex_bytes, registers::x86, sha256};
use ir_analysis::transition::{TransitionReport, analyze_transitions};
use ir_core::{
    ast::{Function, Op},
    provenance::Address,
};
use ir_image::{AdmissionPolicy, ImageBytes, ImageSource, PlacementRequest, admit};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    compare::{
        Contract, DisjointIoDomain, IoDifferential, IoFill, IoPlacement, IoReplay, IoSearchLimits,
        Proof, Side, StreamSchedule, Verdict, compare_stream, compare_with_stats,
    },
    discovery::{
        fingerprints::{AffineFit, Algebra, WordWidth, structured_probes},
        monoid::{ActionRestrictions, Decline, SummaryAction, probe_action},
    },
    equiv::RamLimits,
    receipt::{Program, Refusal},
};
use ir_workbench::claim::receipts::{DEFAULT_LIFT_BUDGET, MxcsrAssumption, x86_program};
use serde::Serialize;

use crate::blind::spec::{
    BlindOutcome, BlindSpecError, BlindSubject, BlindTaskSpec, BlindWitness, IncompleteReason,
    MAX_IMAGE_FILE_BYTES, TheoremScope, read_regular_nofollow,
};

/// Upper bound on finite `max_len` for direct acyclic/bounded `compare_with_stats`.
pub const BOUNDED_COMPLETE_MAX_LEN: u64 = 16;

/// Upper bound on bytes sent to `IoDifferential::falsify`.
const DEFAULT_MAX_INPUT_LEN: usize = 256;
const DEFAULT_MAX_CASES: usize = 96;
const DEFAULT_MAX_BRANCH_RUNS: usize = 16;
const DEFAULT_STEPS_PER_RUN: usize = 200_000;
const MAX_ALGEBRA_PROBES_PER_FAMILY: usize = 40;

/// Authenticated and lifted side ready for Arms `A..F1`.
pub struct AdmittedSide {
    pub path: PathBuf,
    pub sha256: String,
    pub entry_pc: u64,
    pub program: Program,
    pub readonly_ranges: Vec<(u64, Vec<u8>)>,
}

/// Authenticated pair of lifted ELF64 subjects.
pub struct AdmittedPair {
    pub sides: [AdmittedSide; 2],
    pub domain: DisjointIoDomain,
    pub placement: IoPlacement,
}

/// Non-authoritative structural transition summary emitted by Arm `B`.
#[derive(Clone, Debug)]
pub struct TransitionSummary {
    pub report: TransitionReport,
    pub work_units: u64,
}

/// Generic non-authoritative algebraic probe summary emitted by Arm `C`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct AlgebraSummary {
    pub probes_run: u64,
    pub membership_queries: u64,
    pub gf2_linear_left: Option<bool>,
    pub gf2_linear_right: Option<bool>,
    pub modular_linear_left: Option<bool>,
    pub modular_linear_right: Option<bool>,
    pub affine_fit_matched: Option<bool>,
    pub monoid_splits_checked: usize,
    pub monoid_noncommuting_split: Option<usize>,
    pub monoid_declined: Option<String>,
}

/// Error returned when admission or lifting cannot produce an authenticated pair.
#[derive(Clone, Debug)]
pub struct AdmitFailure {
    pub reason: IncompleteReason,
    pub milestone: &'static str,
    pub work_units: u64,
    pub detail: String,
}

/// Outcome produced by an Arm `A`, `B`, or `C` stage.
pub enum StageOutcome {
    LiveTheorem {
        theorem_scope: TheoremScope,
        evidence_bytes: Vec<u8>,
        notes: String,
    },
    ReplayedDifference {
        witness: BlindWitness,
        notes: String,
    },
    Incomplete {
        reason: IncompleteReason,
        milestone: &'static str,
        notes: String,
    },
}

/// Accounting counters accumulated during an Arm `A/B/C` stage call.
#[derive(Clone, Debug, Default)]
pub struct StageStats {
    pub work_units: u64,
    pub membership_queries: u64,
    pub sat_gates: u64,
    pub inconclusive_replays: u64,
    pub budget_exhausted_replays: u64,
    pub out_of_domain_models: u64,
}

#[derive(Serialize)]
struct LiveKernelEvidence<'a> {
    schema: &'static str,
    arm_stage: &'a str,
    task_id: &'a str,
    subject_sha256s: [&'a str; 2],
    entry_pcs: [u64; 2],
    domain_min_len: u64,
    domain_max_len: Option<u64>,
    proof_kind: String,
    is_total: bool,
    sat_gates: u64,
}

/// Shared immutable problem context for Arm `A`, `B`, and `C` stage functions.
#[derive(Clone, Copy)]
pub struct StageInput<'a> {
    pub spec: &'a BlindTaskSpec,
    pub functions: [&'a Function; 2],
    pub domain: DisjointIoDomain,
    pub ranges: [&'a [(u64, Vec<u8>)]; 2],
    pub placement: IoPlacement,
}

struct AdmittedElf {
    raw: Vec<u8>,
    sha256: String,
    readonly_ranges: Vec<(u64, Vec<u8>)>,
    work_units: u64,
}

fn map_refusal(err: &Refusal) -> IncompleteReason {
    match err {
        Refusal::UnsupportedOperation | Refusal::UnsupportedObservation => {
            IncompleteReason::UnsupportedInstruction
        }
        Refusal::OpenControl | Refusal::UnresolvedTarget => IncompleteReason::IncompleteControl,
        Refusal::Budget(_) => IncompleteReason::SolverBudget,
        Refusal::ImageMismatch
        | Refusal::MappingMismatch
        | Refusal::BodyMismatch
        | Refusal::AbiMismatch
        | Refusal::HostMismatch
        | Refusal::UnprovedGuard
        | Refusal::UnavailableComplement
        | Refusal::Overlap
        | Refusal::Capture
        | Refusal::Retirement
        | Refusal::UnavailableProof
        | Refusal::CyclicDependency
        | Refusal::Invalid(_)
        | Refusal::Io(_) => IncompleteReason::DriverFailed,
    }
}

fn map_compare_unknown(kind: &str) -> IncompleteReason {
    match kind {
        "budget" => IncompleteReason::SolverBudget,
        "unsupported" => IncompleteReason::UnsupportedInstruction,
        "open_cfg" => IncompleteReason::IncompleteControl,
        "replay" => IncompleteReason::ReplayInconclusive,
        _ => IncompleteReason::DriverFailed,
    }
}

pub(crate) fn make_witness(
    spec: &BlindTaskSpec,
    input: &[u8],
    replay: &IoReplay,
) -> Result<BlindWitness, BlindSpecError> {
    let mut detail = None;
    for (fill, trial) in IoFill::SCHEDULE.into_iter().zip(&replay.trials) {
        if let Ok([a, b]) = trial
            && a != b
        {
            if a.rax != b.rax {
                detail = Some(format!(
                    "fill={fill:?}:rax:{:#x}!={:#x}",
                    a.rax, b.rax
                ));
            } else if let Some(idx) = a.output.iter().zip(b.output.iter()).position(|(x, y)| x != y)
            {
                detail = Some(format!(
                    "fill={fill:?}:out[{idx}]:{:#x}!={:#x}",
                    a.output[idx], b.output[idx]
                ));
            }
            break;
        }
    }
    Ok(BlindWitness {
        input_bytes_hex: hex_bytes(input),
        environment_choices: vec![
            (
                "environment_policy".to_owned(),
                spec.environment_policy.clone(),
            ),
            (
                "address_guard_policy".to_owned(),
                spec.address_guard_policy.clone(),
            ),
            ("lifting_policy".to_owned(), spec.lifting_policy.clone()),
        ],
        expected_disagreement: detail.unwrap_or_else(|| "disjoint_io_output_mismatch".to_owned()),
    })
}

pub(crate) fn with_contract<R>(
    domain: DisjointIoDomain,
    ranges: [&[(u64, Vec<u8>)]; 2],
    f: impl FnOnce(&Contract<'_>) -> R,
) -> Result<R, String> {
    let left_refs: Vec<(u64, &[u8])> = ranges[0]
        .iter()
        .map(|(base, bytes)| (*base, bytes.as_slice()))
        .collect();
    let right_refs: Vec<(u64, &[u8])> = ranges[1]
        .iter()
        .map(|(base, bytes)| (*base, bytes.as_slice()))
        .collect();
    let left_img = ReadOnlyImage::new(&left_refs)?;
    let right_img = ReadOnlyImage::new(&right_refs)?;
    let contract = Contract {
        disjoint_io: Some(domain),
        sides: [
            Side {
                table: None,
                image: (&left_img).into(),
            },
            Side {
                table: None,
                image: (&right_img).into(),
            },
        ],
        assume_default_mxcsr: false,
        ..Contract::default()
    };
    Ok(f(&contract))
}

/// Choose a deterministic canonical placement disjoint from both images.
pub fn select_placement(
    domain: DisjointIoDomain,
    ranges: [&[(u64, Vec<u8>)]; 2],
) -> Result<IoPlacement, String> {
    const BASES: [u64; 4] = [
        0x0000_1000_0000_0000,
        0x0000_3000_0000_0000,
        0x0000_5000_0000_0000,
        0x0000_0000_5000_0000,
    ];
    let left_refs: Vec<(u64, &[u8])> = ranges[0]
        .iter()
        .map(|(base, bytes)| (*base, bytes.as_slice()))
        .collect();
    let right_refs: Vec<(u64, &[u8])> = ranges[1]
        .iter()
        .map(|(base, bytes)| (*base, bytes.as_slice()))
        .collect();
    let left_img = ReadOnlyImage::new(&left_refs)?;
    let right_img = ReadOnlyImage::new(&right_refs)?;
    let sides = [
        Side {
            table: None,
            image: (&left_img).into(),
        },
        Side {
            table: None,
            image: (&right_img).into(),
        },
    ];
    let mut last_err = String::from("no valid canonical disjoint I/O placement found");
    for base in BASES {
        let candidate = IoPlacement {
            input: base + 0x0100_0000,
            output: base,
            stack_pointer: [base + 0x0010_0008, base + 0x0020_0008],
            return_pc: [base + 0x0030_0000, base + 0x0040_0000],
        };
        match candidate.validate(domain, domain.min_len(), &sides) {
            Ok(()) => return Ok(candidate),
            Err(err) => last_err = err,
        }
    }
    Err(last_err)
}

fn admit_one_elf(subject: &BlindSubject) -> Result<AdmittedElf, AdmitFailure> {
    let raw = read_regular_nofollow(&subject.path, MAX_IMAGE_FILE_BYTES).map_err(|e| {
        AdmitFailure {
            reason: IncompleteReason::DriverFailed,
            milestone: "admit",
            work_units: 1,
            detail: e.to_string(),
        }
    })?;
    let actual_sha = hex_bytes(&sha256::digest(&raw));
    if actual_sha != subject.image_sha256 {
        return Err(AdmitFailure {
            reason: IncompleteReason::DriverFailed,
            milestone: "admit",
            work_units: 1,
            detail: format!("image sha256 mismatch for {}", subject.image_filename),
        });
    }
    let admitted = admit(
        ImageSource::Elf(&raw),
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    )
    .map_err(|e| AdmitFailure {
        reason: IncompleteReason::UnsupportedInstruction,
        milestone: "admit",
        work_units: 1,
        detail: e.to_string(),
    })?;
    if !matches!(admitted.bytes(), ImageBytes::Elf(_)) {
        return Err(AdmitFailure {
            reason: IncompleteReason::UnsupportedEnvironment,
            milestone: "admit",
            work_units: 1,
            detail: "expected ELF64 image".to_owned(),
        });
    }
    let readonly_ranges: Vec<(u64, Vec<u8>)> = admitted
        .numeric()
        .into_spans()
        .into_iter()
        .map(|(base, bytes)| (base, bytes.to_vec()))
        .collect();
    let work_units = (raw.len() as u64 / 4096).max(1);
    Ok(AdmittedElf {
        raw,
        sha256: actual_sha,
        readonly_ranges,
        work_units,
    })
}

#[derive(Clone, Eq, PartialEq)]
struct AdmittedSubjectMeta {
    role: String,
    path: PathBuf,
    image_filename: String,
    entry_pc: Option<u64>,
    abi: String,
    instruction_policy: String,
    memory_model: String,
    address_guard_policy: String,
}

impl AdmittedSubjectMeta {
    fn from_subject(s: &BlindSubject) -> Self {
        Self {
            role: s.role.clone(),
            path: s.path.clone(),
            image_filename: s.image_filename.clone(),
            entry_pc: s.entry_pc,
            abi: s.abi.clone(),
            instruction_policy: s.instruction_policy.clone(),
            memory_model: s.memory_model.clone(),
            address_guard_policy: s.address_guard_policy.clone(),
        }
    }

    fn matches(&self, s: &BlindSubject) -> bool {
        self.role == s.role
            && self.path == s.path
            && self.image_filename == s.image_filename
            && self.entry_pc == s.entry_pc
            && self.abi == s.abi
            && self.instruction_policy == s.instruction_policy
            && self.memory_model == s.memory_model
            && self.address_guard_policy == s.address_guard_policy
    }
}

/// Authenticated binding snapshot carried across `admit_pair` -> `lift_pair`.
struct AdmittedBinding {
    task_id: String,
    contract_version: String,
    track: crate::blind::spec::BlindTrack,
    target_arch: String,
    abi: String,
    subjects: [AdmittedSubjectMeta; 2],
    observation_name: String,
    observation_digest: String,
    spec_name: String,
    spec_digest: String,
    requires_total: bool,
    environment_policy: String,
    address_guard_policy: String,
    lifting_policy: String,
    supported_fragment: String,
    domain: DisjointIoDomain,
}

impl AdmittedBinding {
    fn from_spec(spec: &BlindTaskSpec, domain: DisjointIoDomain) -> Self {
        Self {
            task_id: spec.task_id.clone(),
            contract_version: spec.contract_version.clone(),
            track: spec.track,
            target_arch: spec.target_arch.clone(),
            abi: spec.abi.clone(),
            subjects: [
                AdmittedSubjectMeta::from_subject(&spec.subjects[0]),
                AdmittedSubjectMeta::from_subject(&spec.subjects[1]),
            ],
            observation_name: spec.observation_name.clone(),
            observation_digest: spec.observation_digest.clone(),
            spec_name: spec.spec_name.clone(),
            spec_digest: spec.spec_digest.clone(),
            requires_total: spec.requires_total,
            environment_policy: spec.environment_policy.clone(),
            address_guard_policy: spec.address_guard_policy.clone(),
            lifting_policy: spec.lifting_policy.clone(),
            supported_fragment: spec.supported_fragment.clone(),
            domain,
        }
    }

    fn matches(&self, spec: &BlindTaskSpec, sha256: &[String; 2], domain: DisjointIoDomain) -> bool {
        self.task_id == spec.task_id
            && self.contract_version == spec.contract_version
            && self.track == spec.track
            && self.target_arch == spec.target_arch
            && self.abi == spec.abi
            && self.subjects[0].matches(&spec.subjects[0])
            && self.subjects[1].matches(&spec.subjects[1])
            && sha256[0] == spec.subjects[0].image_sha256
            && sha256[1] == spec.subjects[1].image_sha256
            && self.observation_name == spec.observation_name
            && self.observation_digest == spec.observation_digest
            && self.spec_name == spec.spec_name
            && self.spec_digest == spec.spec_digest
            && self.requires_total == spec.requires_total
            && self.environment_policy == spec.environment_policy
            && self.address_guard_policy == spec.address_guard_policy
            && self.lifting_policy == spec.lifting_policy
            && self.supported_fragment == spec.supported_fragment
            && self.domain == domain
            && domain.min_len() == spec.min_len
            && domain.max_len() == spec.max_len
    }
}

/// Authenticated raw ELF64 pair prior to lifting/recovery.
pub struct RawAdmittedPair {
    binding: AdmittedBinding,
    raw: [Vec<u8>; 2],
    sha256: [String; 2],
    readonly_ranges: [Vec<(u64, Vec<u8>)>; 2],
    pub domain: DisjointIoDomain,
    pub placement: IoPlacement,
}

/// Authenticate both ELF64 files without lifting yet so admission and recovery
/// are timed and budgeted separately.
pub fn admit_pair(spec: &BlindTaskSpec) -> Result<(RawAdmittedPair, u64), AdmitFailure> {
    let domain = DisjointIoDomain::new(spec.min_len, spec.max_len).map_err(|e| AdmitFailure {
        reason: IncompleteReason::UnsupportedEnvironment,
        milestone: "admit",
        work_units: 1,
        detail: e,
    })?;

    let elf0 = admit_one_elf(&spec.subjects[0])?;
    let elf1 = admit_one_elf(&spec.subjects[1]).map_err(|mut err| {
        err.work_units = err.work_units.saturating_add(elf0.work_units);
        err
    })?;
    let admit_work = elf0.work_units.saturating_add(elf1.work_units);

    let placement = select_placement(domain, [&elf0.readonly_ranges, &elf1.readonly_ranges])
        .map_err(|e| AdmitFailure {
            reason: IncompleteReason::UnsupportedEnvironment,
            milestone: "admit",
            work_units: admit_work,
            detail: e,
        })?;

    Ok((
        RawAdmittedPair {
            binding: AdmittedBinding::from_spec(spec, domain),
            raw: [elf0.raw, elf1.raw],
            sha256: [elf0.sha256, elf1.sha256],
            readonly_ranges: [elf0.readonly_ranges, elf1.readonly_ranges],
            domain,
            placement,
        },
        admit_work,
    ))
}

/// Lift both authenticated ELF64 files under strict `MxcsrAssumption::Checked`.
pub fn lift_pair(
    spec: &BlindTaskSpec,
    raw_pair: RawAdmittedPair,
) -> Result<(AdmittedPair, u64), AdmitFailure> {
    if !raw_pair
        .binding
        .matches(spec, &raw_pair.sha256, raw_pair.domain)
    {
        return Err(AdmitFailure {
            reason: IncompleteReason::DriverFailed,
            milestone: "recover",
            work_units: 1,
            detail: "task specification disagrees with admitted raw pair binding".to_owned(),
        });
    }
    let (Some(pc0), Some(pc1)) = (spec.subjects[0].entry_pc, spec.subjects[1].entry_pc) else {
        return Err(AdmitFailure {
            reason: IncompleteReason::TransitionRecovery,
            milestone: "recover",
            work_units: 1,
            detail: "entry_pc absent for track_2_recovered_entry; refusing fabricated entry"
                .to_owned(),
        });
    };

    let lift_one = |raw: &[u8], pc: u64| -> Result<Program, AdmitFailure> {
        let admitted = admit(
            ImageSource::Elf(raw),
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )
        .map_err(|e| AdmitFailure {
            reason: IncompleteReason::DriverFailed,
            milestone: "recover",
            work_units: 1,
            detail: e.to_string(),
        })?;
        let ImageBytes::Elf(exe) = admitted.bytes() else {
            return Err(AdmitFailure {
                reason: IncompleteReason::UnsupportedEnvironment,
                milestone: "recover",
                work_units: 1,
                detail: "expected ELF64 image".to_owned(),
            });
        };
        let addr = Address {
            context: x86::LONG,
            pc,
        };
        x86_program(exe, raw, addr, MxcsrAssumption::Checked, DEFAULT_LIFT_BUDGET).map_err(|err| {
            AdmitFailure {
                reason: map_refusal(&err),
                milestone: "recover",
                work_units: 1,
                detail: err.to_string(),
            }
        })
    };

    let [raw0, raw1] = raw_pair.raw;
    let [sha0, sha1] = raw_pair.sha256;
    let [ro0, ro1] = raw_pair.readonly_ranges;
    let prog0 = lift_one(&raw0, pc0)?;
    let w0 = prog0.original().function().blocks.len().max(1) as u64;
    let prog1 = lift_one(&raw1, pc1).map_err(|mut err| {
        err.work_units = err.work_units.saturating_add(w0);
        err
    })?;
    let recover_work = w0.saturating_add(prog1.original().function().blocks.len().max(1) as u64);

    Ok((
        AdmittedPair {
            sides: [
                AdmittedSide {
                    path: spec.subjects[0].path.clone(),
                    sha256: sha0,
                    entry_pc: pc0,
                    program: prog0,
                    readonly_ranges: ro0,
                },
                AdmittedSide {
                    path: spec.subjects[1].path.clone(),
                    sha256: sha1,
                    entry_pc: pc1,
                    program: prog1,
                    readonly_ranges: ro1,
                },
            ],
            domain: raw_pair.domain,
            placement: raw_pair.placement,
        },
        recover_work,
    ))
}

/// Authenticate both ELF64 files and lift them under strict `MxcsrAssumption::Checked`.
/// Returns `(admitted_pair, admit_work, recover_work)`.
pub fn admit_and_lift(spec: &BlindTaskSpec) -> Result<(AdmittedPair, u64, u64), AdmitFailure> {
    let (raw_pair, admit_work) = admit_pair(spec)?;
    let (pair, recover_work) = lift_pair(spec, raw_pair)?;
    Ok((pair, admit_work, recover_work))
}

/// Build deterministic, domain-respecting seed inputs without family-specific literals.
pub fn default_seeds(domain: DisjointIoDomain, max_input_len: usize) -> Vec<Vec<u8>> {
    let mut seeds = Vec::new();
    let max_len = domain.max_len().unwrap_or(u64::MAX).min(max_input_len as u64);
    for &len in &[0u64, 1, 2, 4, 8, 16, 32] {
        if len > max_len || !domain.admits_length(len) {
            continue;
        }
        let n = len as usize;
        seeds.push(vec![0u8; n]);
        if n > 0 {
            seeds.push(vec![0xffu8; n]);
            seeds.push((0..n).map(|i| i as u8).collect());
        }
    }
    seeds
}

fn live_evidence(
    arm_stage: &str,
    spec: &BlindTaskSpec,
    pair: &AdmittedPair,
    proof: &Proof,
    sat_gates: u64,
) -> Vec<u8> {
    let payload = LiveKernelEvidence {
        schema: "w7_live_kernel_evidence_v1",
        arm_stage,
        task_id: &spec.task_id,
        subject_sha256s: [&pair.sides[0].sha256, &pair.sides[1].sha256],
        entry_pcs: [pair.sides[0].entry_pc, pair.sides[1].entry_pc],
        domain_min_len: spec.min_len,
        domain_max_len: spec.max_len,
        proof_kind: format!("{proof:?}"),
        is_total: spec.requires_total,
        sat_gates,
    };
    serde_json::to_vec(&payload).unwrap_or_else(|_| b"{}".to_vec())
}

pub(crate) enum ReplayCheck {
    Refuted(BlindWitness),
    BudgetExhausted,
    Inconclusive,
}

pub(crate) fn is_replay_budget_error(msg: &str) -> bool {
    let lower = msg.to_ascii_lowercase();
    lower.contains("execution fuel exhausted")
        || lower.contains("step limit")
        || lower.contains("budget")
}

pub(crate) fn verify_replay_witness_detailed(
    input: &StageInput<'_>,
    candidate_input: &[u8],
    steps_per_run: usize,
    stats: &mut StageStats,
) -> ReplayCheck {
    if !input.domain.admits_length(candidate_input.len() as u64) {
        stats.out_of_domain_models = stats.out_of_domain_models.saturating_add(1);
        return ReplayCheck::Inconclusive;
    }
    let replay_res = with_contract(input.domain, input.ranges, |contract| {
        let diff = IoDifferential::new(input.functions, contract, input.placement)?;
        Ok::<_, String>(diff.replay(candidate_input, steps_per_run))
    });
    match replay_res {
        Ok(Ok(Ok(replay))) => {
            stats.work_units = stats.work_units.saturating_add(3);
            stats.membership_queries = stats.membership_queries.saturating_add(3);
            let mut budget_errs = 0u64;
            let mut other_errs = 0u64;
            for trial in &replay.trials {
                if let Err(msg) = trial {
                    if is_replay_budget_error(msg) {
                        budget_errs = budget_errs.saturating_add(1);
                    } else {
                        other_errs = other_errs.saturating_add(1);
                    }
                }
            }
            stats.budget_exhausted_replays =
                stats.budget_exhausted_replays.saturating_add(budget_errs);
            stats.inconclusive_replays = stats.inconclusive_replays.saturating_add(other_errs);
            if replay.refutes() {
                match make_witness(input.spec, candidate_input, &replay) {
                    Ok(w) => ReplayCheck::Refuted(w),
                    Err(_) => {
                        stats.inconclusive_replays = stats.inconclusive_replays.saturating_add(1);
                        ReplayCheck::Inconclusive
                    }
                }
            } else if budget_errs > 0 {
                ReplayCheck::BudgetExhausted
            } else {
                if other_errs == 0 {
                    // All 3 fills completed and agreed: witness did not reproduce a difference.
                    stats.inconclusive_replays = stats.inconclusive_replays.saturating_add(1);
                }
                ReplayCheck::Inconclusive
            }
        }
        Ok(Ok(Err(msg))) => {
            stats.work_units = stats.work_units.saturating_add(1);
            if is_replay_budget_error(&msg) {
                stats.budget_exhausted_replays = stats.budget_exhausted_replays.saturating_add(1);
                ReplayCheck::BudgetExhausted
            } else {
                stats.inconclusive_replays = stats.inconclusive_replays.saturating_add(1);
                ReplayCheck::Inconclusive
            }
        }
        Ok(Err(_)) | Err(_) => {
            stats.work_units = stats.work_units.saturating_add(1);
            stats.inconclusive_replays = stats.inconclusive_replays.saturating_add(1);
            ReplayCheck::Inconclusive
        }
    }
}

#[allow(dead_code)]
pub(crate) fn verify_and_build_replay_witness(
    input: &StageInput<'_>,
    candidate_input: &[u8],
    steps_per_run: usize,
    stats: &mut StageStats,
) -> Option<BlindWitness> {
    match verify_replay_witness_detailed(input, candidate_input, steps_per_run, stats) {
        ReplayCheck::Refuted(w) => Some(w),
        ReplayCheck::BudgetExhausted | ReplayCheck::Inconclusive => None,
    }
}

fn extract_divergence_input(
    domain: DisjointIoDomain,
    div: &ir_sat::compare::Divergence,
) -> Option<Vec<u8>> {
    let ptr = div.replay.registers.get(&domain.input_pointer())?.low_u64();
    let len = div.replay.registers.get(&domain.input_length())?.low_u64();
    if !domain.admits_length(len) || len > DEFAULT_MAX_INPUT_LEN as u64 {
        return None;
    }
    let n = len as usize;
    let mut bytes = Vec::with_capacity(n);
    for i in 0..n {
        let addr = ptr.checked_add(i as u64)?;
        let byte = div.replay.memory.get(&addr).copied().unwrap_or(0);
        bytes.push(byte);
    }
    Some(bytes)
}

pub(crate) fn ram_limits_for_budget(remaining_work: u64) -> RamLimits {
    RamLimits {
        max_ticks: remaining_work.min(20_000_000),
        max_gates: remaining_work.min(200_000),
        ..RamLimits::default()
    }
}

pub(crate) fn arm_a_search_bounds(remaining_work: u64) -> (usize, usize) {
    // In `IoDifferential::falsify`, worst-case `cases + branch_runs + branch_proposals`
    // is bounded by `max_cases * (max_branch_runs + 1)`.
    if remaining_work < 8 {
        (remaining_work.min(DEFAULT_MAX_CASES as u64) as usize, 0)
    } else {
        let max_cases = (remaining_work / 2).min(DEFAULT_MAX_CASES as u64).max(1) as usize;
        let max_branch_runs = ((remaining_work / max_cases as u64).saturating_sub(1))
            .min(DEFAULT_MAX_BRANCH_RUNS as u64) as usize;
        (max_cases, max_branch_runs)
    }
}

/// Core Arm `A`: multi-fill concrete differential + bounded/acyclic complete symbolic check.
pub fn run_arm_a_core(
    input: &StageInput<'_>,
    deadline: Instant,
    remaining_work: u64,
) -> (StageOutcome, StageStats) {
    let mut stats = StageStats::default();
    if Instant::now() >= deadline {
        return (
            StageOutcome::Incomplete {
                reason: IncompleteReason::Timeout,
                milestone: "probe",
                notes: "deadline reached before differential probe".to_owned(),
            },
            stats,
        );
    }
    if remaining_work == 0 {
        return (
            StageOutcome::Incomplete {
                reason: IncompleteReason::SolverBudget,
                milestone: "probe",
                notes: "work unit budget exhausted before differential probe".to_owned(),
            },
            stats,
        );
    }
    let (max_cases, max_branch_runs) = arm_a_search_bounds(remaining_work);
    let limits = IoSearchLimits {
        max_cases,
        max_input_len: DEFAULT_MAX_INPUT_LEN,
        steps_per_run: DEFAULT_STEPS_PER_RUN,
        max_branch_runs,
    };
    let seeds = default_seeds(input.domain, limits.max_input_len);
    let falsify_res = with_contract(input.domain, input.ranges, |contract| {
        let diff = IoDifferential::new(input.functions, contract, input.placement)?;
        Ok::<_, String>(diff.falsify(&seeds, limits))
    });
    match falsify_res {
        Ok(Ok(search)) => {
            let spent = (search.cases + search.branch_runs + search.branch_proposals).max(1) as u64;
            stats.work_units = stats.work_units.saturating_add(spent);
            stats.membership_queries = stats.membership_queries.saturating_add(search.cases as u64);
            stats.inconclusive_replays = stats
                .inconclusive_replays
                .saturating_add(search.invalid_trials as u64);
            if let Some(witness) = search.witness
                && witness.replay.refutes()
            {
                if !input.domain.admits_length(witness.input.len() as u64) {
                    stats.out_of_domain_models = stats.out_of_domain_models.saturating_add(1);
                } else if let Ok(encoded) = make_witness(input.spec, &witness.input, &witness.replay)
                {
                    return (
                        StageOutcome::ReplayedDifference {
                            witness: encoded,
                            notes: format!(
                                "arm A differential search refuted equivalence in {} cases",
                                search.cases
                            ),
                        },
                        stats,
                    );
                }
            }
        }
        Ok(Err(err)) | Err(err) => {
            stats.work_units = stats.work_units.saturating_add(1);
            return (
                StageOutcome::Incomplete {
                    reason: IncompleteReason::UnsupportedEnvironment,
                    milestone: "probe",
                    notes: format!("differential setup failed: {err}"),
                },
                stats,
            );
        }
    }

    if Instant::now() >= deadline {
        return (
            StageOutcome::Incomplete {
                reason: IncompleteReason::Timeout,
                milestone: "check",
                notes: "deadline reached after differential probe".to_owned(),
            },
            stats,
        );
    }

    // Never narrow unbounded `max_len: None`. Only run complete path checking when
    // the contract itself specifies a small finite upper bound.
    if input
        .domain
        .max_len()
        .is_some_and(|m| m <= BOUNDED_COMPLETE_MAX_LEN)
    {
        let left_budget = remaining_work.saturating_sub(stats.work_units);
        if left_budget == 0 {
            return (
                StageOutcome::Incomplete {
                    reason: IncompleteReason::SolverBudget,
                    milestone: "check",
                    notes: "work unit budget exhausted before bounded symbolic check".to_owned(),
                },
                stats,
            );
        }
        let ram_limits = ram_limits_for_budget(left_budget);
        let cmp = with_contract(input.domain, input.ranges, |contract| {
            compare_with_stats(input.functions[0], input.functions[1], contract, ram_limits)
        });
        match cmp {
            Ok((verdict, cstats)) => {
                stats.sat_gates = stats.sat_gates.saturating_add(cstats.gates);
                stats.work_units = stats.work_units.saturating_add(cstats.gates.max(1));
                return finish_compare_verdict("A", input, None, verdict, cstats.gates, &mut stats);
            }
            Err(err) => {
                stats.work_units = stats.work_units.saturating_add(1);
                return (
                    StageOutcome::Incomplete {
                        reason: IncompleteReason::DriverFailed,
                        milestone: "check",
                        notes: err,
                    },
                    stats,
                );
            }
        }
    }

    (
        StageOutcome::Incomplete {
            reason: IncompleteReason::NoApplicableTheory,
            milestone: "construct",
            notes: "no discrepancy found; unbounded or large domain requires transition reasoning"
                .to_owned(),
        },
        stats,
    )
}

/// Run structural transition recovery (`ir-analysis::transition`) on both sides.
pub fn analyze_pair_transitions(
    functions: [&Function; 2],
) -> Result<[TransitionSummary; 2], AdmitFailure> {
    let mut out = Vec::with_capacity(2);
    for (idx, func) in functions.iter().enumerate() {
        let report = analyze_transitions(func, None, None).map_err(|err| AdmitFailure {
            reason: IncompleteReason::TransitionRecovery,
            milestone: "fit",
            work_units: 1,
            detail: format!("side {idx} transition analysis failed: {err}"),
        })?;
        let work_units = (func.blocks.len() + report.candidates.len()).max(1) as u64;
        out.push(TransitionSummary { report, work_units });
    }
    out.try_into().map_err(|_| AdmitFailure {
        reason: IncompleteReason::DriverFailed,
        milestone: "fit",
        work_units: 1,
        detail: "expected 2 transition summaries".to_owned(),
    })
}

fn loop_registers(f: &Function, header_blocks: &BTreeSet<usize>) -> BTreeSet<ir_core::ast::RegId> {
    let mut regs = BTreeSet::new();
    for (bi, block) in f.blocks.iter().enumerate() {
        if !header_blocks.is_empty() && !header_blocks.contains(&bi) {
            continue;
        }
        for inst in &block.insts {
            if let Op::ReadReg(r, _) | Op::WriteReg(r, _) = inst.op {
                regs.insert(r);
            }
        }
    }
    regs
}

fn candidate_stream_schedules(
    scalar: &Function,
    wide: &Function,
    wide_report: &TransitionReport,
    domain: DisjointIoDomain,
) -> Vec<StreamSchedule> {
    let mut widths = BTreeSet::new();
    for cand in &wide_report.candidates {
        let w = cand.max_consumption_width as usize;
        if (2..=64).contains(&w) {
            widths.insert(w);
        }
        for rec in &cand.recurrences {
            let step = rec.step.unsigned_abs();
            if (2..=64).contains(&(step as usize)) {
                widths.insert(step as usize);
            }
        }
    }
    let excluded = [
        domain.input_pointer(),
        domain.input_length(),
        domain.stack_pointer(),
        x86::CF,
        x86::PF,
        x86::AF,
        x86::ZF,
        x86::SF,
        x86::OF,
        x86::DF,
        x86::MXCSR,
    ];
    let wide_blocks: BTreeSet<usize> = wide_report
        .candidates
        .iter()
        .flat_map(|c| c.region.body.iter().map(|b| b.0 as usize))
        .collect();
    let scalar_written: BTreeSet<_> = loop_registers(scalar, &BTreeSet::new())
        .into_iter()
        .filter(|r| !excluded.contains(r))
        .collect();
    let wide_written: BTreeSet<_> = loop_registers(wide, &wide_blocks)
        .into_iter()
        .filter(|r| !excluded.contains(r))
        .collect();
    let shared_carried: BTreeSet<_> = scalar_written.intersection(&wide_written).copied().collect();
    let mut carried_sets = vec![shared_carried.clone()];
    let mut minimal_carried = BTreeSet::new();
    for r in [domain.output_pointer(), domain.observation().result] {
        if shared_carried.contains(&r) {
            minimal_carried.insert(r);
        }
    }
    if minimal_carried != shared_carried && !minimal_carried.is_empty() {
        carried_sets.push(minimal_carried);
    }

    let mut out = Vec::new();
    for width in widths.into_iter().take(4) {
        for carried in &carried_sets {
            out.push(StreamSchedule {
                cursor: domain.input_pointer(),
                remaining: domain.input_length(),
                carried: carried.clone(),
                width,
            });
        }
    }
    out
}

/// Core Arm `B` (`+T`): structural transition alignment and total lockstep/stream check.
pub fn run_arm_b_core(
    input: &StageInput<'_>,
    transitions: &[TransitionSummary; 2],
    pair_opt: Option<&AdmittedPair>,
    deadline: Instant,
    remaining_work: u64,
) -> (StageOutcome, StageStats) {
    let mut stats = StageStats::default();
    if Instant::now() >= deadline {
        return (
            StageOutcome::Incomplete {
                reason: IncompleteReason::Timeout,
                milestone: "construct",
                notes: "deadline reached before transition equivalence check".to_owned(),
            },
            stats,
        );
    }
    if remaining_work == 0 {
        return (
            StageOutcome::Incomplete {
                reason: IncompleteReason::SolverBudget,
                milestone: "construct",
                notes: "work unit budget exhausted before transition equivalence check".to_owned(),
            },
            stats,
        );
    }
    for (idx, summary) in transitions.iter().enumerate() {
        for cand in &summary.report.candidates {
            if cand.irreducible || cand.has_unresolved_call || cand.has_opaque_effect {
                return (
                    StageOutcome::Incomplete {
                        reason: IncompleteReason::TransitionRecovery,
                        milestone: "fit",
                        notes: format!(
                            "side {idx} loop header {:?} has irreducible/call/opaque effect",
                            cand.header
                        ),
                    },
                    stats,
                );
            }
        }
    }

    let c0 = transitions[0].report.candidates.len();
    let c1 = transitions[1].report.candidates.len();

    // Case 1: both acyclic -> direct complete check over full domain.
    if c0 == 0 && c1 == 0 {
        let ram_limits = ram_limits_for_budget(remaining_work);
        let cmp = with_contract(input.domain, input.ranges, |contract| {
            compare_with_stats(input.functions[0], input.functions[1], contract, ram_limits)
        });
        return match cmp {
            Ok((verdict, cstats)) => {
                stats.sat_gates = stats.sat_gates.saturating_add(cstats.gates);
                stats.work_units = stats.work_units.saturating_add(cstats.gates.max(1));
                finish_compare_verdict("B", input, pair_opt, verdict, cstats.gates, &mut stats)
            }
            Err(err) => {
                stats.work_units = stats.work_units.saturating_add(1);
                (
                    StageOutcome::Incomplete {
                        reason: IncompleteReason::DriverFailed,
                        milestone: "check",
                        notes: err,
                    },
                    stats,
                )
            }
        };
    }

    // Case 2: one scalar loop vs two sequential bulk+tail loops.
    let orientation = match (c0, c1) {
        (1, 2) => Some((0usize, 1usize)),
        (2, 1) => Some((1usize, 0usize)),
        _ => None,
    };
    if let Some((scalar_idx, wide_idx)) = orientation {
        let schedules = candidate_stream_schedules(
            input.functions[scalar_idx],
            input.functions[wide_idx],
            &transitions[wide_idx].report,
            input.domain,
        );
        if schedules.is_empty() {
            return (
                StageOutcome::Incomplete {
                    reason: IncompleteReason::TransitionRecovery,
                    milestone: "construct",
                    notes: "no admissible stream consumption rate derived from transitions"
                        .to_owned(),
                },
                stats,
            );
        }
        let ordered_funcs = [input.functions[scalar_idx], input.functions[wide_idx]];
        let ordered_ranges = [input.ranges[scalar_idx], input.ranges[wide_idx]];
        let mut last_note = String::from("no candidate stream schedule discharged equivalence");
        let mut last_reason = IncompleteReason::NoApplicableTheory;
        for sched in schedules {
            if Instant::now() >= deadline {
                return (
                    StageOutcome::Incomplete {
                        reason: IncompleteReason::Timeout,
                        milestone: "check",
                        notes: "deadline reached during stream schedule search".to_owned(),
                    },
                    stats,
                );
            }
            let budget_left = remaining_work.saturating_sub(stats.work_units);
            if budget_left == 0 {
                last_reason = IncompleteReason::SolverBudget;
                last_note = "work unit budget exhausted during stream schedule search".to_owned();
                break;
            }
            let ram_limits = ram_limits_for_budget(budget_left);
            let res = with_contract(input.domain, ordered_ranges, |contract| {
                compare_stream(
                    ordered_funcs[0],
                    ordered_funcs[1],
                    contract,
                    &sched,
                    ram_limits,
                )
            });
            match res {
                Ok((verdict, cstats)) => {
                    stats.sat_gates = stats.sat_gates.saturating_add(cstats.gates);
                    stats.work_units = stats.work_units.saturating_add(cstats.gates.max(1));
                    match verdict {
                        Verdict::Equivalent(Proof::Conditional { .. }) => {
                            last_reason = IncompleteReason::UnsupportedEnvironment;
                            last_note = "refusing conditional stream proof".to_owned();
                        }
                        Verdict::Equivalent(proof) => {
                            let evidence_bytes = match pair_opt {
                                Some(pair) => {
                                    live_evidence("B", input.spec, pair, &proof, cstats.gates)
                                }
                                None => serde_json::to_vec(&serde_json::json!({
                                    "schema": "w7_live_kernel_evidence_v1",
                                    "arm_stage": "B",
                                    "task_id": input.spec.task_id,
                                    "domain_min_len": input.spec.min_len,
                                    "domain_max_len": input.spec.max_len,
                                    "proof_kind": format!("{proof:?}"),
                                    "is_total": input.spec.requires_total,
                                    "sat_gates": cstats.gates,
                                }))
                                .unwrap_or_else(|_| b"{}".to_vec()),
                            };
                            return (
                                StageOutcome::LiveTheorem {
                                    theorem_scope: TheoremScope::PortableMachine,
                                    evidence_bytes,
                                    notes: format!(
                                        "arm B stream equivalence proved with width={} in live kernel; export_v2 certificate not yet produced",
                                        sched.width
                                    ),
                                },
                                stats,
                            );
                        }
                        Verdict::Divergent(div) => {
                            if let Some(div_input) = extract_divergence_input(input.domain, &div) {
                                match verify_replay_witness_detailed(
                                    input,
                                    &div_input,
                                    DEFAULT_STEPS_PER_RUN,
                                    &mut stats,
                                ) {
                                    ReplayCheck::Refuted(witness) => {
                                        return (
                                            StageOutcome::ReplayedDifference {
                                                witness,
                                                notes: "arm B stream check found replayed difference"
                                                    .to_owned(),
                                            },
                                            stats,
                                        );
                                    }
                                    ReplayCheck::BudgetExhausted => {
                                        last_reason = IncompleteReason::ReplayBudget;
                                        last_note =
                                            "stream countermodel replay hit execution budget"
                                                .to_owned();
                                        continue;
                                    }
                                    ReplayCheck::Inconclusive => {}
                                }
                            }
                            last_reason = IncompleteReason::ReplayInconclusive;
                            last_note = "stream countermodel failed multi-fill replay".to_owned();
                        }
                        Verdict::Unknown { kind, reason } => {
                            last_reason = map_compare_unknown(kind);
                            last_note = reason;
                        }
                    }
                }
                Err(err) => {
                    stats.work_units = stats.work_units.saturating_add(1);
                    last_reason = IncompleteReason::DriverFailed;
                    last_note = err;
                }
            }
        }
        return (
            StageOutcome::Incomplete {
                reason: last_reason,
                milestone: "check",
                notes: last_note,
            },
            stats,
        );
    }

    (
        StageOutcome::Incomplete {
            reason: IncompleteReason::NoApplicableTheory,
            milestone: "construct",
            notes: format!(
                "transition alignment found ({c0}, {c1}) recurrent regions without total lockstep rule"
            ),
        },
        stats,
    )
}

fn finish_compare_verdict(
    stage: &str,
    input: &StageInput<'_>,
    pair_opt: Option<&AdmittedPair>,
    verdict: Verdict,
    sat_gates: u64,
    stats: &mut StageStats,
) -> (StageOutcome, StageStats) {
    match verdict {
        Verdict::Equivalent(Proof::Conditional { .. }) => (
            StageOutcome::Incomplete {
                reason: IncompleteReason::UnsupportedEnvironment,
                milestone: "check",
                notes: "refusing conditional proof under unconditional contract".to_owned(),
            },
            stats.clone(),
        ),
        Verdict::Equivalent(proof) => {
            let evidence_bytes = match pair_opt {
                Some(pair) => live_evidence(stage, input.spec, pair, &proof, sat_gates),
                None => serde_json::to_vec(&serde_json::json!({
                    "schema": "w7_live_kernel_evidence_v1",
                    "arm_stage": stage,
                    "task_id": input.spec.task_id,
                    "domain_min_len": input.spec.min_len,
                    "domain_max_len": input.spec.max_len,
                    "proof_kind": format!("{proof:?}"),
                    "is_total": input.spec.requires_total,
                    "sat_gates": sat_gates,
                }))
                .unwrap_or_else(|_| b"{}".to_vec()),
            };
            (
                StageOutcome::LiveTheorem {
                    theorem_scope: TheoremScope::PortableMachine,
                    evidence_bytes,
                    notes: format!(
                        "arm {stage} equivalence proved in live kernel; export_v2 certificate not yet produced"
                    ),
                },
                stats.clone(),
            )
        }
        Verdict::Divergent(div) => {
            if let Some(div_input) = extract_divergence_input(input.domain, &div) {
                match verify_replay_witness_detailed(
                    input,
                    &div_input,
                    DEFAULT_STEPS_PER_RUN,
                    stats,
                ) {
                    ReplayCheck::Refuted(witness) => {
                        return (
                            StageOutcome::ReplayedDifference {
                                witness,
                                notes: format!("arm {stage} check found replayed difference"),
                            },
                            stats.clone(),
                        );
                    }
                    ReplayCheck::BudgetExhausted => {
                        return (
                            StageOutcome::Incomplete {
                                reason: IncompleteReason::ReplayBudget,
                                milestone: "replay",
                                notes: "symbolic countermodel replay hit execution budget"
                                    .to_owned(),
                            },
                            stats.clone(),
                        );
                    }
                    ReplayCheck::Inconclusive => {}
                }
            }
            (
                StageOutcome::Incomplete {
                    reason: IncompleteReason::ReplayInconclusive,
                    milestone: "replay",
                    notes: "symbolic countermodel could not be replayed across fills".to_owned(),
                },
                stats.clone(),
            )
        }
        Verdict::Unknown { kind, reason } => (
            StageOutcome::Incomplete {
                reason: map_compare_unknown(kind),
                milestone: "check",
                notes: reason,
            },
            stats.clone(),
        ),
    }
}

/// Generic single-byte summary probe adapter over concrete disjoint-I/O execution.
struct ByteWindowAction<'a> {
    sample_block: &'a [u8],
}

impl SummaryAction for ByteWindowAction<'_> {
    type Symbol = u8;
    type State = u64;
    type Summary = Vec<u8>;
    const EMITS_PREFIX: bool = false;

    fn restrictions(&self) -> ActionRestrictions {
        ActionRestrictions {
            unmodeled_effects: false,
            requires_unestablished_domain: self.sample_block.is_empty(),
            ..ActionRestrictions::default()
        }
    }

    fn identity(&self) -> Self::Summary {
        Vec::new()
    }

    fn singleton(&self, symbol: Self::Symbol) -> Result<Self::Summary, Decline> {
        Ok(vec![symbol])
    }

    fn combine(
        &self,
        first: &Self::Summary,
        second: &Self::Summary,
    ) -> Result<Self::Summary, Decline> {
        let mut joined = Vec::with_capacity(first.len().saturating_add(second.len()));
        joined.extend_from_slice(first);
        joined.extend_from_slice(second);
        Ok(joined)
    }

    fn apply(
        &self,
        _summary: &Self::Summary,
        _incoming: Self::State,
    ) -> Result<Self::State, Decline> {
        // Non-empty incoming states cannot be synthesized without a verified
        // accumulator coordinate map.
        Err(Decline::UnestablishedDomain)
    }

    fn step(&self, _state: Self::State, _symbol: Self::Symbol) -> Result<Self::State, Decline> {
        Err(Decline::UnestablishedDomain)
    }
}

/// Core Arm `C` (`+L`): generic GF(2)/modular/monoid hypothesis probes with zero task hints.
pub fn run_arm_c_probes(
    input: &StageInput<'_>,
    deadline: Instant,
    remaining_work: u64,
) -> (AlgebraSummary, Option<BlindWitness>, StageStats, bool) {
    let mut summary = AlgebraSummary::default();
    let mut stats = StageStats::default();
    let mut timed_out = false;

    let Some(byte_width) = WordWidth::new(8) else {
        return (summary, None, stats, false);
    };
    let probe_len = if input.domain.admits_length(1) {
        1usize
    } else if input.domain.admits_length(4) {
        4usize
    } else {
        summary.monoid_declined = Some("domain_lacks_1_or_4_byte_probe_length".to_owned());
        return (summary, None, stats, false);
    };

    let replay_res = with_contract(input.domain, input.ranges, |contract| {
        let diff = IoDifferential::new(input.functions, contract, input.placement)?;
        let mut budget_left = remaining_work;
        let mut cache: BTreeMap<u128, [u64; 2]> = BTreeMap::new();
        let mut witness_found = None;

        let mut check_and_get = |x: u128,
                                 timed_out: &mut bool,
                                 witness_found: &mut Option<BlindWitness>|
         -> Option<[u64; 2]> {
            if let Some(&vals) = cache.get(&x) {
                return Some(vals);
            }
            let probe_bytes = if probe_len == 1 {
                vec![x as u8]
            } else {
                (x as u32).to_le_bytes().to_vec()
            };
            if budget_left < 3 || Instant::now() >= deadline {
                *timed_out = true;
                return None;
            }
            budget_left = budget_left.saturating_sub(3);
            summary.membership_queries = summary.membership_queries.saturating_add(3);
            stats.membership_queries = stats.membership_queries.saturating_add(3);
            stats.work_units = stats.work_units.saturating_add(3);
            let replay = match diff.replay(&probe_bytes, DEFAULT_STEPS_PER_RUN) {
                Ok(replay) => replay,
                Err(_) => {
                    stats.inconclusive_replays = stats.inconclusive_replays.saturating_add(3);
                    return None;
                }
            };
            let trial_errs = replay.trials.iter().filter(|t| t.is_err()).count() as u64;
            if trial_errs > 0 {
                stats.inconclusive_replays = stats.inconclusive_replays.saturating_add(trial_errs);
            }
            if replay.refutes() {
                if let Ok(w) = make_witness(input.spec, &probe_bytes, &replay) {
                    *witness_found = Some(w);
                }
                return None;
            }
            if trial_errs > 0 {
                return None;
            }
            let Ok([a, b]) = replay.trials[0].as_ref() else {
                return None;
            };
            let fold_obs = |o: &ir_sat::compare::IoOutcome| -> u64 {
                let mut acc = o.rax;
                for (i, &byte) in o.output.iter().take(8).enumerate() {
                    // Cancel the constant initial fill byte of the first schedule slot
                    // so untouched output bytes do not perturb modular linearity probes.
                    let delta = byte ^ 0xa5;
                    acc ^= u64::from(delta) << (i * 8);
                }
                acc
            };
            let vals = [fold_obs(a), fold_obs(b)];
            cache.insert(x, vals);
            Some(vals)
        };

        let width = if probe_len == 1 {
            byte_width
        } else {
            WordWidth::new(32).unwrap_or(byte_width)
        };

        for algebra in [Algebra::Gf2, Algebra::Modular] {
            let mut left_ok = true;
            let mut right_ok = true;
            let mut ran_any = false;
            for probe in structured_probes(algebra, width).take(MAX_ALGEBRA_PROBES_PER_FAMILY) {
                if timed_out || witness_found.is_some() {
                    break;
                }
                let mut pts_l = [0u128; 4];
                let mut pts_r = [0u128; 4];
                let mut all_ok = true;
                for (slot, &p) in probe.points().iter().enumerate() {
                    let Some([vl, vr]) = check_and_get(p, &mut timed_out, &mut witness_found)
                    else {
                        all_ok = false;
                        break;
                    };
                    pts_l[slot] = u128::from(vl) & width.mask();
                    pts_r[slot] = u128::from(vr) & width.mask();
                }
                if !all_ok {
                    continue;
                }
                ran_any = true;
                summary.probes_run = summary.probes_run.saturating_add(1);
                let sample_l = probe.sample(|_| true, |p| {
                    let idx = probe.points().iter().position(|&q| q == p).unwrap_or(0);
                    pts_l[idx]
                });
                let sample_r = probe.sample(|_| true, |p| {
                    let idx = probe.points().iter().position(|&q| q == p).unwrap_or(0);
                    pts_r[idx]
                });
                if sample_l.is_some_and(|s| s.residual() != 0) {
                    left_ok = false;
                }
                if sample_r.is_some_and(|s| s.residual() != 0) {
                    right_ok = false;
                }
            }
            if ran_any {
                match algebra {
                    Algebra::Gf2 => {
                        summary.gf2_linear_left = Some(left_ok);
                        summary.gf2_linear_right = Some(right_ok);
                    }
                    Algebra::Modular => {
                        summary.modular_linear_left = Some(left_ok);
                        summary.modular_linear_right = Some(right_ok);
                    }
                }
            }
            if witness_found.is_some() {
                return Ok::<_, String>(witness_found);
            }
        }

        // Fit an untrusted affine hypothesis on 8-bit domain only after every
        // required basis point succeeds; never substitute 0 for a failed probe.
        if probe_len == 1 && !timed_out {
            let linear_alg = if summary.gf2_linear_left == Some(true)
                && summary.gf2_linear_right == Some(true)
            {
                Some(Algebra::Gf2)
            } else if summary.modular_linear_left == Some(true)
                && summary.modular_linear_right == Some(true)
            {
                Some(Algebra::Modular)
            } else {
                None
            };
            if let Some(alg) = linear_alg {
                let dims = match alg {
                    Algebra::Gf2 => byte_width.bits(),
                    Algebra::Modular => 1,
                };
                let mut basis_ready =
                    check_and_get(0, &mut timed_out, &mut witness_found).is_some();
                if basis_ready {
                    for i in 0..dims {
                        if check_and_get(1u128 << i, &mut timed_out, &mut witness_found).is_none() {
                            basis_ready = false;
                            break;
                        }
                    }
                }
                if witness_found.is_some() {
                    return Ok(witness_found);
                }
                if basis_ready {
                    let fit_l = AffineFit::fit(alg, byte_width, |_| true, |p| {
                        cache.get(&p).map_or(0, |[vl, _]| u128::from(*vl))
                    });
                    let fit_r = AffineFit::fit(alg, byte_width, |_| true, |p| {
                        cache.get(&p).map_or(0, |[_, vr]| u128::from(*vr))
                    });
                    if let (Some(fl), Some(fr)) = (fit_l, fit_r) {
                        summary.affine_fit_matched = Some(fl == fr);
                    }
                }
            }
        }

        // Generic monoid composition preflight probe via `ir_sat::discovery::monoid::probe_action`.
        if budget_left > 0 && !timed_out {
            let block: Vec<u8> = if input.domain.admits_length(4) {
                vec![0x01, 0x02, 0x03, 0x04]
            } else {
                Vec::new()
            };
            let action = ByteWindowAction {
                sample_block: &block,
            };
            stats.work_units = stats.work_units.saturating_add(1);
            match probe_action(&action, &block, 0, 65_536) {
                Ok(report) => {
                    summary.monoid_splits_checked = report.splits;
                    summary.monoid_noncommuting_split = report.noncommuting_split;
                }
                Err(err) => {
                    summary.monoid_declined = Some(format!("{err:?}"));
                }
            }
        } else {
            summary.monoid_declined = Some("work_or_time_budget_exhausted".to_owned());
        }

        Ok(witness_found)
    });

    let witness = match replay_res {
        Ok(Ok(w)) => w,
        Ok(Err(err)) | Err(err) => {
            summary.monoid_declined = Some(err);
            None
        }
    };
    (summary, witness, stats, timed_out)
}

/// Format an outcome note when Arm `C` finishes without a proof or counterexample.
pub fn algebra_incomplete_note(summary: &AlgebraSummary) -> String {
    format!(
        "arm C generic probes (heuristic projection=rax^out[0..8], not full out[0..64]): probes={}, gf2=({:?},{:?}), mod=({:?},{:?}), affine_match={:?}, monoid_splits={}, monoid_declined={:?}",
        summary.probes_run,
        summary.gf2_linear_left,
        summary.gf2_linear_right,
        summary.modular_linear_left,
        summary.modular_linear_right,
        summary.affine_fit_matched,
        summary.monoid_splits_checked,
        summary.monoid_declined,
    )
}

/// Convert a [`StageOutcome`] into `(BlindOutcome, Option<TheoremScope>, Option<BlindWitness>, Option<IncompleteReason>, Option<String>, String)`.
#[allow(dead_code)]
pub(crate) fn stage_to_fields(
    outcome: StageOutcome,
) -> (
    BlindOutcome,
    Option<TheoremScope>,
    Option<BlindWitness>,
    Option<IncompleteReason>,
    Option<String>,
    String,
) {
    match outcome {
        StageOutcome::LiveTheorem {
            theorem_scope,
            notes,
            ..
        } => (
            BlindOutcome::LiveTheoremOnly,
            Some(theorem_scope),
            None,
            None,
            Some("export".to_owned()),
            notes,
        ),
        StageOutcome::ReplayedDifference { witness, notes } => (
            BlindOutcome::ReplayedDifference,
            None,
            Some(witness),
            None,
            None,
            notes,
        ),
        StageOutcome::Incomplete {
            reason,
            milestone,
            notes,
        } => (
            BlindOutcome::Incomplete,
            None,
            None,
            Some(reason),
            Some(milestone.to_owned()),
            notes,
        ),
    }
}
