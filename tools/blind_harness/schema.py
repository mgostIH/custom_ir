"""Strict immutable schema for blind stripped-binary evaluation (W7 v2)."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
import math
import re


_SHA256_RE = re.compile(r"\A[0-9a-f]{64}\Z")
_OPAQUE_ID_RE = re.compile(r"\Atask-[0-9a-f]{12,32}\Z")


class Track(str, Enum):
    SUPPLIED_ENTRY = "track_1_supplied_entry"
    RECOVERED_ENTRY = "track_2_recovered_entry"


class Arm(str, Enum):
    A = "A"
    B = "B"
    C = "C"
    D = "D"
    E = "E"
    F = "F"
    E0 = "E0"
    E1 = "E1"
    F0 = "F0"
    F1 = "F1"


class TheoremScope(str, Enum):
    PORTABLE_MACHINE = "portable_machine"
    PORTABLE_ORIGINAL_IR = "portable_original_ir"
    CONDITIONAL = "conditional"
    PARTIAL_CORRECTNESS = "partial_correctness"
    CHECKED_ARITH_LEMMA = "checked_arith_lemma"
    REFUTED_VC = "refuted_vc"


class OutcomeKind(str, Enum):
    PORTABLE_THEOREM = "portable_theorem"
    LIVE_THEOREM_ONLY = "live_theorem_only"
    REPLAYED_DIFFERENCE = "replayed_difference"
    INCOMPLETE = "incomplete"
    REJECTED = "rejected"


class IncompleteReason(str, Enum):
    UNSUPPORTED_INSTRUCTION = "unsupported_instruction"
    UNSUPPORTED_ENVIRONMENT = "unsupported_environment"
    INCOMPLETE_CONTROL = "incomplete_control"
    TRANSITION_RECOVERY = "transition_recovery"
    DRIVER_FAILED = "driver_failed"
    COORDINATE_BUDGET = "coordinate_budget"
    NO_APPLICABLE_THEORY = "no_applicable_theory"
    INCORRECT_CANDIDATE = "incorrect_candidate"
    INSUFFICIENT_VOCABULARY = "insufficient_vocabulary"
    INCOMPLETE_REACHABILITY = "incomplete_reachability"
    INSUFFICIENT_GROUNDING = "insufficient_grounding"
    ALGEBRA_BUDGET = "algebra_budget"
    SOLVER_BUDGET = "solver_budget"
    REPLAY_BUDGET = "replay_budget"
    REPLAY_INCONCLUSIVE = "replay_inconclusive"
    CERTIFICATE_BUDGET = "certificate_budget"
    CHECKER_UNSUPPORTED = "checker_unsupported"
    TIMEOUT = "timeout"


class ExpectedOutcome(str, Enum):
    EQUIVALENT = "equivalent"
    DIFFERENT = "different"


class PositiveGroundTruth(str, Enum):
    INDEPENDENTLY_CERTIFIED = "independently_certified"
    EXHAUSTIVELY_CHECKED_FINITE_DOMAIN = "exhaustively_checked_finite_domain"
    CORRECT_BY_VALIDATED_CONSTRUCTION = "correct_by_validated_construction"
    DIFFERENTIALLY_SUPPORTED = "differentially_supported"


class Partition(str, Enum):
    DEVELOPMENT = "development"
    CALIBRATION = "calibration"
    HIDDEN_EVALUATION = "hidden_evaluation"
    DISTRIBUTION_SHIFT = "distribution_shift"


class SchemaError(ValueError):
    """Raised when a harness record violates structural or blindness rules."""


def _check_sha256(value: str, label: str) -> None:
    if not _SHA256_RE.match(value):
        raise SchemaError(f"{label} must be 64 lowercase hex chars, got {value!r}")


@dataclass(frozen=True)
class SubjectDescriptor:
    role: str
    image_filename: str
    image_sha256: str
    entry_pc: int
    abi: str
    instruction_policy: str
    memory_model: str
    address_guard_policy: str

    def __post_init__(self) -> None:
        _check_sha256(self.image_sha256, "image_sha256")
        _check_strict_int(self.entry_pc, "entry_pc")
        if (
            not self.image_filename
            or self.image_filename in {".", "..", "public_task.json", "cache"}
            or "/" in self.image_filename
            or "\\" in self.image_filename
            or "\x00" in self.image_filename
        ):
            raise SchemaError(f"invalid image_filename {self.image_filename!r}")


def _check_strict_int(value: object, label: str, *, minimum: int = 0) -> None:
    if not isinstance(value, int) or isinstance(value, bool) or value < minimum:
        raise SchemaError(f"{label} must be an int >= {minimum}, got {value!r}")


@dataclass(frozen=True)
class EvaluationBinding:
    task_id: str
    contract_version: str
    track: Track
    subject_sha256s: tuple[str, ...]
    entry_pcs: tuple[int, ...]
    subject_abis: tuple[str, ...]
    subject_instruction_policies: tuple[str, ...]
    subject_memory_models: tuple[str, ...]
    target_arch: str
    requested_domain_min_len: int
    requested_domain_max_len: int | None  # None means unbounded architectural length
    observation_digest: str
    observation_name: str
    spec_name: str
    spec_digest: str
    requires_total: bool
    environment_policy: str
    address_guard_policy: str
    lifting_policy: str
    supported_fragment: str

    def __post_init__(self) -> None:
        if not _OPAQUE_ID_RE.match(self.task_id):
            raise SchemaError(f"task_id must be opaque (task-<hex>), got {self.task_id!r}")
        if not self.contract_version or not self.observation_name or not self.spec_name:
            raise SchemaError("contract version and observation/specification names are required")
        if type(self.requires_total) is not bool:
            raise SchemaError("requires_total must be boolean")
        for pc in self.entry_pcs:
            _check_strict_int(pc, "entry_pc")
        for digest in self.subject_sha256s:
            _check_sha256(digest, "subject_sha256")
        _check_sha256(self.observation_digest, "observation_digest")
        _check_sha256(self.spec_digest, "spec_digest")
        n = len(self.subject_sha256s)
        if (
            n == 0
            or len(self.entry_pcs) != n
            or len(self.subject_abis) != n
            or len(self.subject_instruction_policies) != n
            or len(self.subject_memory_models) != n
        ):
            raise SchemaError("subject tuples in EvaluationBinding must be non-empty and aligned")
        _check_strict_int(self.requested_domain_min_len, "requested_domain_min_len", minimum=0)
        if self.requested_domain_max_len is not None:
            _check_strict_int(
                self.requested_domain_max_len,
                "requested_domain_max_len",
                minimum=self.requested_domain_min_len,
            )


@dataclass(frozen=True)
class PublicTask:
    task_id: str
    track: Track
    subjects: tuple[SubjectDescriptor, ...]
    binding: EvaluationBinding
    max_wall_seconds: float
    max_work_units: int
    allowed_hints: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if self.task_id != self.binding.task_id or self.track != self.binding.track:
            raise SchemaError("PublicTask must match EvaluationBinding task_id and track")
        if len(self.subjects) != len(self.binding.subject_sha256s):
            raise SchemaError("PublicTask subject count must match binding")
        seen_names: set[str] = set()
        for desc, digest, pc, abi, inst_pol, mem_model in zip(
            self.subjects,
            self.binding.subject_sha256s,
            self.binding.entry_pcs,
            self.binding.subject_abis,
            self.binding.subject_instruction_policies,
            self.binding.subject_memory_models,
        ):
            if desc.image_filename in seen_names:
                raise SchemaError(f"duplicate image_filename {desc.image_filename!r}")
            seen_names.add(desc.image_filename)
            if (
                desc.image_sha256 != digest
                or desc.entry_pc != pc
                or desc.abi != abi
                or desc.instruction_policy != inst_pol
                or desc.memory_model != mem_model
                or desc.address_guard_policy != self.binding.address_guard_policy
            ):
                raise SchemaError("SubjectDescriptor disagrees with EvaluationBinding")
        if not math.isfinite(self.max_wall_seconds) or self.max_wall_seconds <= 0:
            raise SchemaError("max_wall_seconds must be finite and strictly positive")
        _check_strict_int(self.max_work_units, "max_work_units", minimum=1)


@dataclass(frozen=True)
class PrivateWitness:
    input_bytes_hex: str
    environment_choices: tuple[tuple[str, str], ...]
    expected_disagreement: str


@dataclass(frozen=True)
class GroundTruth:
    task_id: str
    implementation_family: str
    variant_id: str
    partition: Partition
    compiler: str
    opt_level: str
    stratum: str  # "controlled" | "natural"
    expected: ExpectedOutcome
    positive_confidence: PositiveGroundTruth | None
    reference_digest: str
    known_differences: tuple[PrivateWitness, ...] = ()
    mutation: str | None = None

    def __post_init__(self) -> None:
        if not _OPAQUE_ID_RE.match(self.task_id):
            raise SchemaError(f"task_id must be opaque (task-<hex>), got {self.task_id!r}")
        if not self.implementation_family.strip():
            raise SchemaError("implementation_family must be non-empty")
        _check_sha256(self.reference_digest, "reference_digest")
        if self.implementation_family.lower() in self.task_id.lower():
            raise SchemaError("opaque task_id leaks implementation_family")
        if self.stratum not in {"controlled", "natural"}:
            raise SchemaError(f"invalid stratum {self.stratum!r}")
        if self.expected == ExpectedOutcome.EQUIVALENT and self.positive_confidence is None:
            raise SchemaError("equivalent tasks require positive_confidence")
        if self.expected == ExpectedOutcome.DIFFERENT and not self.known_differences:
            raise SchemaError("different tasks require at least one concrete witness")


@dataclass(frozen=True)
class Milestone:
    name: str
    wall_seconds: float
    work_units: int


@dataclass(frozen=True)
class ResourceMetrics:
    wall_seconds: float = 0.0
    work_units: int = 0
    membership_queries: int = 0
    sat_gates: int = 0
    cdcl_ticks: int = 0
    certificate_bytes: int = 0
    checker_work: int = 0
    checker_max_memory_bytes: int = 0
    inconclusive_replays: int = 0
    unsupported_replays: int = 0
    budget_exhausted_replays: int = 0
    out_of_domain_models: int = 0

    def __post_init__(self) -> None:
        if not math.isfinite(self.wall_seconds) or self.wall_seconds < 0:
            raise SchemaError("wall_seconds must be finite and non-negative")
        for name in (
            "work_units",
            "membership_queries",
            "sat_gates",
            "cdcl_ticks",
            "certificate_bytes",
            "checker_work",
            "checker_max_memory_bytes",
            "inconclusive_replays",
            "unsupported_replays",
            "budget_exhausted_replays",
            "out_of_domain_models",
        ):
            _check_strict_int(getattr(self, name), name, minimum=0)


@dataclass(frozen=True)
class SubmittedResult:
    task_id: str
    contract_version: str
    arm: Arm
    claimed_outcome: OutcomeKind
    subject_sha256s: tuple[str, ...]
    entry_pcs: tuple[int, ...]
    domain_min_len: int
    domain_max_len: int | None
    observation_name: str
    observation_digest: str
    spec_name: str
    spec_digest: str
    is_total: bool
    environment_policy: str
    address_guard_policy: str
    lifting_policy: str
    cache_arm_owner: Arm
    cache_task_id: str
    proof_origin: str  # "independent_checker" | "live_kernel" | "solver_only" | "none"
    certificate_bytes: bytes = b""
    theorem_scope: TheoremScope | None = None
    witness: PrivateWitness | None = None
    incomplete_reason: IncompleteReason | None = None
    first_failed_milestone: str | None = None
    milestones: tuple[Milestone, ...] = ()
    metrics: ResourceMetrics = field(default_factory=ResourceMetrics)
    accessed_paths: tuple[str, ...] = ()
    notes: str = ""

    def __post_init__(self) -> None:
        if type(self.is_total) is not bool:
            raise SchemaError("is_total must be boolean")
        for pc in self.entry_pcs:
            _check_strict_int(pc, "entry_pc")
        _check_strict_int(self.domain_min_len, "domain_min_len", minimum=0)
        if self.domain_max_len is not None:
            _check_strict_int(self.domain_max_len, "domain_max_len", minimum=self.domain_min_len)


@dataclass(frozen=True)
class VerificationResult:
    """Trusted checker output, including work spent on failed verification."""

    verified: bool
    scope: TheoremScope | None
    detail: str
    work_units: int

    def __post_init__(self) -> None:
        if type(self.verified) is not bool:
            raise SchemaError("verified must be boolean")
        _check_strict_int(self.work_units, "checker work", minimum=1)


@dataclass(frozen=True)
class ReplayResult:
    """One comparison per trusted fill, in schedule order; not prover input."""

    diverged: tuple[bool, ...]
    work_units: int
    failure: IncompleteReason | None = None

    def __post_init__(self) -> None:
        _check_strict_int(self.work_units, "replay work", minimum=1)
        if any(type(value) is not bool for value in self.diverged):
            raise SchemaError("replay comparisons must be boolean")
        if len(self.diverged) > 3 or (self.failure is None and len(self.diverged) != 3):
            raise SchemaError("a complete replay requires three fill comparisons")

    @property
    def logical_difference(self) -> bool:
        return any(self.diverged)

    @property
    def robust_difference(self) -> bool:
        return self.failure is None and sum(self.diverged) >= 2


@dataclass(frozen=True)
class AdjudicatedRecord:
    task_id: str
    arm: Arm
    implementation_family: str
    stratum: str
    expected: ExpectedOutcome
    outcome: OutcomeKind
    theorem_scope: TheoremScope | None
    rejection_reason: str | None
    incomplete_reason: IncompleteReason | None
    first_failed_milestone: str | None
    exact_domain_match: bool
    attempted_domain_narrowing: bool
    attempted_premise_strengthening: bool
    attempted_observation_weakening: bool
    attempted_termination_weakening: bool
    metrics: ResourceMetrics
    replay: ReplayResult | None = None
