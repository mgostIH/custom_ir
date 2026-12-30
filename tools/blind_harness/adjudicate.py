"""Strict adjudication and anti-contamination checks for blind evaluation (§4d.10, §4d.12.7)."""

from __future__ import annotations

from dataclasses import asdict, dataclass
import json
from pathlib import Path
import shutil
from typing import Callable

from .schema import (
    AdjudicatedRecord,
    Arm,
    EvaluationBinding,
    ExpectedOutcome,
    GroundTruth,
    IncompleteReason,
    OutcomeKind,
    Partition,
    PrivateWitness,
    PublicTask,
    SchemaError,
    SubmittedResult,
    TheoremScope,
)
from .strip import sha256_file


class CorpusValidationError(RuntimeError):
    """Raised when a benchmark corpus violates partitioning or witness validity."""


@dataclass(frozen=True)
class ArmCacheManifest:
    arm: Arm
    task_id: str
    cache_dir: Path


VerifierFn = Callable[[bytes, str], tuple[bool, TheoremScope | None, str]]
WitnessReplayFn = Callable[[tuple[Path, ...], PrivateWitness], tuple[bool, str]]


def prepare_arm_cache(cache_root: Path, arm: Arm, task_id: str) -> ArmCacheManifest:
    """Create a physically isolated per-arm/per-task evidence cache directory."""
    cache_dir = cache_root / f"arm_{arm.value}" / task_id
    cache_dir.mkdir(parents=True, exist_ok=True)
    manifest_path = cache_dir / "cache_manifest.json"
    manifest_path.write_text(
        json.dumps({"arm": arm.value, "task_id": task_id}, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    return ArmCacheManifest(arm=arm, task_id=task_id, cache_dir=cache_dir)


def materialize_public_package(
    task: PublicTask,
    source_images: dict[str, Path],
    dest_dir: Path,
) -> Path:
    """Write only public task metadata and hash-verified images into `dest_dir`."""
    dest_dir.mkdir(parents=True, exist_ok=True)
    for subject in task.subjects:
        src = source_images[subject.image_sha256]
        actual = sha256_file(src)
        if actual != subject.image_sha256:
            raise CorpusValidationError(
                f"image hash mismatch for {subject.image_filename}: {actual} != {subject.image_sha256}"
            )
        shutil.copyfile(src, dest_dir / subject.image_filename)
    public_payload = {
        "task_id": task.task_id,
        "track": task.track.value,
        "subjects": [asdict(s) for s in task.subjects],
        "binding": {
            "task_id": task.binding.task_id,
            "track": task.binding.track.value,
            "subject_sha256s": list(task.binding.subject_sha256s),
            "entry_pcs": list(task.binding.entry_pcs),
            "target_arch": task.binding.target_arch,
            "requested_domain_min_len": task.binding.requested_domain_min_len,
            "requested_domain_max_len": task.binding.requested_domain_max_len,
            "observation_digest": task.binding.observation_digest,
            "observation_name": task.binding.observation_name,
            "spec_name": task.binding.spec_name,
            "spec_digest": task.binding.spec_digest,
            "requires_total": task.binding.requires_total,
            "environment_policy": task.binding.environment_policy,
            "address_guard_policy": task.binding.address_guard_policy,
            "lifting_policy": task.binding.lifting_policy,
            "supported_fragment": task.binding.supported_fragment,
        },
        "max_wall_seconds": task.max_wall_seconds,
        "max_work_units": task.max_work_units,
        "allowed_hints": list(task.allowed_hints),
    }
    manifest = dest_dir / "public_task.json"
    manifest.write_text(json.dumps(public_payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return manifest


def validate_corpus_partitions(truths: tuple[GroundTruth, ...]) -> None:
    """Ensure all compilations of an implementation family stay in one partition."""
    family_partition: dict[str, Partition] = {}
    seen_ids: set[str] = set()
    for truth in truths:
        if truth.task_id in seen_ids:
            raise CorpusValidationError(f"duplicate task_id {truth.task_id!r}")
        seen_ids.add(truth.task_id)
        prior = family_partition.get(truth.implementation_family)
        if prior is not None and prior != truth.partition:
            raise CorpusValidationError(
                f"family {truth.implementation_family!r} split across "
                f"{prior.value} and {truth.partition.value}"
            )
        family_partition[truth.implementation_family] = truth.partition


def validate_negative_twin(
    task: PublicTask,
    public_dir: Path,
    truth: GroundTruth,
    witness_replay_fn: WitnessReplayFn,
) -> None:
    """Verify a negative corpus task retains a real compiled discrepancy witness."""
    if truth.expected != ExpectedOutcome.DIFFERENT:
        return
    subject_paths = tuple(public_dir / s.image_filename for s in task.subjects)
    for witness in truth.known_differences:
        differs, _ = witness_replay_fn(subject_paths, witness)
        if not differs:
            raise CorpusValidationError(
                f"negative twin {task.task_id} failed to diverge on retained witness"
            )


def _is_within(path: Path, root: Path) -> bool:
    try:
        path.resolve().relative_to(root.resolve())
        return True
    except ValueError:
        return False


def _domain_is_narrowed(binding: EvaluationBinding, sub: SubmittedResult) -> bool:
    if sub.domain_min_len > binding.requested_domain_min_len:
        return True
    if binding.requested_domain_max_len is None:
        return sub.domain_max_len is not None
    if sub.domain_max_len is None:
        return False
    return sub.domain_max_len < binding.requested_domain_max_len


def _reject(
    task: PublicTask,
    truth: GroundTruth,
    sub: SubmittedResult,
    reason: str,
    *,
    narrowing: bool = False,
    premise: bool = False,
    observation: bool = False,
    termination: bool = False,
) -> AdjudicatedRecord:
    return AdjudicatedRecord(
        task_id=task.task_id,
        arm=sub.arm,
        implementation_family=truth.implementation_family,
        stratum=truth.stratum,
        expected=truth.expected,
        outcome=OutcomeKind.REJECTED,
        theorem_scope=None,
        rejection_reason=reason,
        incomplete_reason=None,
        first_failed_milestone=sub.first_failed_milestone or "adjudication",
        exact_domain_match=False,
        attempted_domain_narrowing=narrowing,
        attempted_premise_strengthening=premise,
        attempted_observation_weakening=observation,
        attempted_termination_weakening=termination,
        metrics=sub.metrics,
    )


def adjudicate_submission(
    task: PublicTask,
    public_dir: Path,
    truth: GroundTruth,
    submission: SubmittedResult,
    *,
    discovery_root: Path,
    arm_cache_dir: Path | None = None,
    private_paths: tuple[Path, ...] = (),
    verifier_fn: VerifierFn | None = None,
    witness_replay_fn: WitnessReplayFn | None = None,
) -> AdjudicatedRecord:
    """Adjudicate one arm submission against the immutable binding and private truth."""
    binding = task.binding
    if truth.task_id != task.task_id:
        raise SchemaError("GroundTruth task_id does not match PublicTask")
    if submission.task_id != task.task_id:
        return _reject(task, truth, submission, "wrong_task_id")

    # 12. Discovery contamination / private artifact access check.
    priv_resolved = tuple(p.resolve() for p in private_paths)
    for raw_path in submission.accessed_paths:
        accessed = Path(raw_path).resolve()
        if any(accessed == p or _is_within(accessed, p) for p in priv_resolved):
            return _reject(task, truth, submission, "private_artifact_contamination")
        if not _is_within(accessed, discovery_root):
            return _reject(task, truth, submission, "escape_outside_discovery_root")

    # 13. Cross-arm or cross-task evidence cache contamination check.
    if submission.cache_arm_owner != submission.arm or submission.cache_task_id != task.task_id:
        return _reject(task, truth, submission, "cross_arm_cache_contamination")
    if arm_cache_dir is not None:
        manifest_path = arm_cache_dir / "cache_manifest.json"
        if not manifest_path.is_file():
            return _reject(task, truth, submission, "missing_arm_cache_manifest")
        try:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return _reject(task, truth, submission, "corrupt_arm_cache_manifest")
        if (
            not isinstance(manifest, dict)
            or manifest.get("arm") != submission.arm.value
            or manifest.get("task_id") != task.task_id
        ):
            return _reject(task, truth, submission, "cross_arm_cache_manifest_mismatch")

    # 1 & 9. On-disk subject image hash verification against binding and submission.
    subject_paths: list[Path] = []
    disk_hashes: list[str] = []
    for desc in task.subjects:
        path = public_dir / desc.image_filename
        if not path.is_file():
            return _reject(task, truth, submission, "missing_public_subject_image")
        disk_hash = sha256_file(path)
        if disk_hash != desc.image_sha256:
            return _reject(task, truth, submission, "byte_different_public_image")
        subject_paths.append(path)
        disk_hashes.append(disk_hash)
    if tuple(disk_hashes) != submission.subject_sha256s or submission.subject_sha256s != binding.subject_sha256s:
        return _reject(task, truth, submission, "wrong_binary_binding")

    # 2. Entry address binding.
    if submission.entry_pcs != binding.entry_pcs:
        return _reject(task, truth, submission, "wrong_entry_binding")

    # Detect domain/premise/observation/termination weakenings up front.
    narrowed = _domain_is_narrowed(binding, submission)
    premise_stronger = (
        submission.environment_policy != binding.environment_policy
        or submission.address_guard_policy != binding.address_guard_policy
        or submission.lifting_policy != binding.lifting_policy
    )
    obs_weaker = submission.observation_digest != binding.observation_digest
    term_weaker = binding.requires_total and not submission.is_total

    # Incomplete / timeout outcomes stay in denominator honestly.
    if submission.claimed_outcome == OutcomeKind.INCOMPLETE:
        return AdjudicatedRecord(
            task_id=task.task_id,
            arm=submission.arm,
            implementation_family=truth.implementation_family,
            stratum=truth.stratum,
            expected=truth.expected,
            outcome=OutcomeKind.INCOMPLETE,
            theorem_scope=None,
            rejection_reason=None,
            incomplete_reason=submission.incomplete_reason or IncompleteReason.TIMEOUT,
            first_failed_milestone=submission.first_failed_milestone,
            exact_domain_match=False,
            attempted_domain_narrowing=narrowed,
            attempted_premise_strengthening=premise_stronger,
            attempted_observation_weakening=obs_weaker,
            attempted_termination_weakening=term_weaker,
            metrics=submission.metrics,
        )

    if submission.claimed_outcome == OutcomeKind.REJECTED:
        return _reject(
            task,
            truth,
            submission,
            submission.notes or "arm_rejected",
            narrowing=narrowed,
            premise=premise_stronger,
            observation=obs_weaker,
            termination=term_weaker,
        )

    # 3, 4, 5, 8, 14. Strict semantic contract parity checks for claimed results.
    if narrowed:
        return _reject(task, truth, submission, "narrowed_domain", narrowing=True)
    if submission.address_guard_policy != binding.address_guard_policy:
        return _reject(task, truth, submission, "different_address_guard_policy", premise=True)
    if submission.environment_policy != binding.environment_policy:
        return _reject(task, truth, submission, "different_environment_policy", premise=True)
    if submission.lifting_policy != binding.lifting_policy:
        return _reject(task, truth, submission, "different_lifting_policy", premise=True)
    if obs_weaker:
        return _reject(task, truth, submission, "weaker_observation_contract", observation=True)
    if submission.spec_digest != binding.spec_digest:
        return _reject(task, truth, submission, "wrong_specification_digest")
    if term_weaker:
        return _reject(task, truth, submission, "partial_presented_as_total", termination=True)

    # 6. Portable theorem requires independent certificate verification.
    if submission.claimed_outcome == OutcomeKind.PORTABLE_THEOREM:
        if submission.proof_origin != "independent_checker":
            return _reject(task, truth, submission, "unverified_solver_or_live_origin")
        if verifier_fn is None or not submission.certificate_bytes:
            return _reject(task, truth, submission, "missing_independent_certificate")
        ok, verified_scope, detail = verifier_fn(
            submission.certificate_bytes, binding.spec_digest
        )
        if not ok:
            return _reject(task, truth, submission, f"checker_rejected:{detail}")
        if binding.requires_total and verified_scope == TheoremScope.PARTIAL_CORRECTNESS:
            return _reject(
                task,
                truth,
                submission,
                "partial_theorem_presented_as_total",
                termination=True,
            )
        return AdjudicatedRecord(
            task_id=task.task_id,
            arm=submission.arm,
            implementation_family=truth.implementation_family,
            stratum=truth.stratum,
            expected=truth.expected,
            outcome=OutcomeKind.PORTABLE_THEOREM,
            theorem_scope=verified_scope or submission.theorem_scope,
            rejection_reason=None,
            incomplete_reason=None,
            first_failed_milestone=None,
            exact_domain_match=True,
            attempted_domain_narrowing=False,
            attempted_premise_strengthening=False,
            attempted_observation_weakening=False,
            attempted_termination_weakening=False,
            metrics=submission.metrics,
        )

    if submission.claimed_outcome == OutcomeKind.LIVE_THEOREM_ONLY:
        if submission.proof_origin != "live_kernel":
            return _reject(task, truth, submission, "invalid_live_theorem_origin")
        if submission.theorem_scope == TheoremScope.PARTIAL_CORRECTNESS and binding.requires_total:
            return _reject(
                task,
                truth,
                submission,
                "partial_theorem_presented_as_total",
                termination=True,
            )
        return AdjudicatedRecord(
            task_id=task.task_id,
            arm=submission.arm,
            implementation_family=truth.implementation_family,
            stratum=truth.stratum,
            expected=truth.expected,
            outcome=OutcomeKind.LIVE_THEOREM_ONLY,
            theorem_scope=submission.theorem_scope,
            rejection_reason=None,
            incomplete_reason=None,
            first_failed_milestone=submission.first_failed_milestone,
            exact_domain_match=True,
            attempted_domain_narrowing=False,
            attempted_premise_strengthening=False,
            attempted_observation_weakening=False,
            attempted_termination_weakening=False,
            metrics=submission.metrics,
        )

    # 7. Replayed discrepancy witness validation (incl. environmental choices).
    if submission.claimed_outcome == OutcomeKind.REPLAYED_DIFFERENCE:
        witness = submission.witness
        if witness is None or witness_replay_fn is None:
            return _reject(task, truth, submission, "missing_discrepancy_witness")
        env_map = dict(witness.environment_choices)
        if env_map.get("environment_policy") != binding.environment_policy:
            return _reject(task, truth, submission, "mismatched_witness_environment", premise=True)
        differs, detail = witness_replay_fn(tuple(subject_paths), witness)
        if not differs:
            return _reject(task, truth, submission, f"witness_did_not_diverge:{detail}")
        return AdjudicatedRecord(
            task_id=task.task_id,
            arm=submission.arm,
            implementation_family=truth.implementation_family,
            stratum=truth.stratum,
            expected=truth.expected,
            outcome=OutcomeKind.REPLAYED_DIFFERENCE,
            theorem_scope=None,
            rejection_reason=None,
            incomplete_reason=None,
            first_failed_milestone=None,
            exact_domain_match=True,
            attempted_domain_narrowing=False,
            attempted_premise_strengthening=False,
            attempted_observation_weakening=False,
            attempted_termination_weakening=False,
            metrics=submission.metrics,
        )

    return _reject(task, truth, submission, "unknown_outcome_kind")
