"""Strict adjudication and anti-contamination checks for blind evaluation (§4d.10, §4d.12.7)."""

from __future__ import annotations

from dataclasses import asdict, dataclass, replace
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import tempfile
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
    Track,
)
from .strip import sha256_file


_OPAQUE_ID_RE = re.compile(r"\Atask-[0-9a-f]{12,32}\Z")
_STRICT_HEX_RE = re.compile(r"\A(?:[0-9a-fA-F]{2})*\Z")
_TOTAL_POSITIVE_SCOPES = frozenset(
    {TheoremScope.PORTABLE_MACHINE, TheoremScope.PORTABLE_ORIGINAL_IR}
)
_PARTIAL_OK_SCOPES = _TOTAL_POSITIVE_SCOPES | frozenset({TheoremScope.PARTIAL_CORRECTNESS})
_ALLOWED_WITNESS_ENV_KEYS = frozenset(
    {"environment_policy", "address_guard_policy", "lifting_policy"}
)


class CorpusValidationError(RuntimeError):
    """Raised when a benchmark corpus violates partitioning or witness validity."""


@dataclass(frozen=True)
class ArmCacheManifest:
    arm: Arm
    task_id: str
    cache_dir: Path


VerifierFn = Callable[[bytes, EvaluationBinding], tuple[bool, TheoremScope | None, str]]
WitnessReplayFn = Callable[[tuple[Path, ...], EvaluationBinding, PrivateWitness], tuple[bool, str]]


def _write_json_atomic(path: Path, payload: dict[str, object]) -> None:
    if path.is_symlink() or path.is_dir():
        raise SchemaError(f"refusing to write through unsafe path {path}")
    fd, raw_tmp = tempfile.mkstemp(prefix=".tmp-", suffix=".json", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
        Path(raw_tmp).replace(path)
    except Exception:
        Path(raw_tmp).unlink(missing_ok=True)
        raise


def prepare_arm_cache(cache_root: Path, arm: Arm, task_id: str) -> ArmCacheManifest:
    """Create a fresh, isolated per-arm/per-task evidence cache directory.

    Refuses to relabel an existing cache directory that holds prior files or a
    manifest belonging to a different `(arm, task_id)`.
    """
    if not _OPAQUE_ID_RE.match(task_id):
        raise SchemaError(f"invalid opaque task_id {task_id!r}")
    arm_dir = cache_root / f"arm_{arm.value}"
    cache_dir = arm_dir / task_id
    if cache_root.is_symlink() or arm_dir.is_symlink() or cache_dir.is_symlink():
        raise SchemaError("refusing symlink in arm cache path")
    if cache_dir.exists():
        manifest_path = cache_dir / "cache_manifest.json"
        if manifest_path.is_file() and not manifest_path.is_symlink():
            try:
                existing = json.loads(manifest_path.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                raise CorpusValidationError("existing cache manifest unreadable") from exc
            if (
                not isinstance(existing, dict)
                or existing.get("arm") != arm.value
                or existing.get("task_id") != task_id
            ):
                raise CorpusValidationError("refusing to relabel mismatched arm cache directory")
        elif any(cache_dir.iterdir()):
            raise CorpusValidationError("refusing to adopt non-empty unlabeled cache directory")
    else:
        cache_dir.mkdir(parents=True, exist_ok=True)
    _write_json_atomic(
        cache_dir / "cache_manifest.json",
        {"arm": arm.value, "task_id": task_id},
    )
    return ArmCacheManifest(arm=arm, task_id=task_id, cache_dir=cache_dir)


def materialize_public_package(
    task: PublicTask,
    source_images: dict[str, Path],
    dest_dir: Path,
) -> Path:
    """Write public task metadata and hash-verified images into a fresh empty directory.

    Withholds `entry_pc` / `entry_pcs` when `task.track == Track.RECOVERED_ENTRY`.
    """
    if dest_dir.is_symlink():
        raise CorpusValidationError(f"refusing symlink public dest_dir {dest_dir}")
    if dest_dir.exists() and any(dest_dir.iterdir()):
        raise CorpusValidationError(f"refusing non-empty public dest_dir {dest_dir}")
    dest_dir.mkdir(parents=True, exist_ok=True)
    for subject in task.subjects:
        src = source_images[subject.image_sha256]
        if src.is_symlink():
            raise CorpusValidationError(f"refusing symlink source image {src}")
        actual = sha256_file(src)
        if actual != subject.image_sha256:
            raise CorpusValidationError(
                f"image hash mismatch for {subject.image_filename}: {actual} != {subject.image_sha256}"
            )
        dst = dest_dir / subject.image_filename
        if dst.exists() or dst.is_symlink():
            raise CorpusValidationError(f"refusing pre-existing destination {dst}")
        shutil.copy2(src, dst)

    hide_entries = task.track == Track.RECOVERED_ENTRY
    subjects_payload = []
    for s in task.subjects:
        entry = asdict(s)
        if hide_entries:
            entry.pop("entry_pc", None)
        subjects_payload.append(entry)

    binding_payload: dict[str, object] = {
        "task_id": task.binding.task_id,
        "track": task.binding.track.value,
        "subject_sha256s": list(task.binding.subject_sha256s),
        "subject_abis": list(task.binding.subject_abis),
        "subject_instruction_policies": list(task.binding.subject_instruction_policies),
        "subject_memory_models": list(task.binding.subject_memory_models),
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
    }
    if not hide_entries:
        binding_payload["entry_pcs"] = list(task.binding.entry_pcs)

    public_payload: dict[str, object] = {
        "task_id": task.task_id,
        "track": task.track.value,
        "subjects": subjects_payload,
        "binding": binding_payload,
        "max_wall_seconds": task.max_wall_seconds,
        "max_work_units": task.max_work_units,
        "allowed_hints": list(task.allowed_hints),
    }
    manifest = dest_dir / "public_task.json"
    _write_json_atomic(manifest, public_payload)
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


def _is_within(path: Path, root: Path) -> bool:
    try:
        path.resolve(strict=False).relative_to(root.resolve(strict=False))
        return True
    except (ValueError, RuntimeError, OSError):
        return False


def _validate_witness(binding: EvaluationBinding, witness: PrivateWitness) -> str | None:
    if not isinstance(witness.input_bytes_hex, str) or not _STRICT_HEX_RE.match(
        witness.input_bytes_hex
    ):
        return "invalid_witness_hex"
    raw = bytes.fromhex(witness.input_bytes_hex)
    if len(raw) < binding.requested_domain_min_len:
        return "witness_below_domain_min_len"
    if (
        binding.requested_domain_max_len is not None
        and len(raw) > binding.requested_domain_max_len
    ):
        return "witness_above_domain_max_len"
    if not isinstance(witness.environment_choices, (tuple, list)):
        return "malformed_witness_environment_choice"
    env_map: dict[str, str] = {}
    for item in witness.environment_choices:
        if (
            not isinstance(item, tuple)
            or len(item) != 2
            or not isinstance(item[0], str)
            or not isinstance(item[1], str)
        ):
            return "malformed_witness_environment_choice"
        key, val = item
        if key not in _ALLOWED_WITNESS_ENV_KEYS:
            return "unknown_witness_environment_key"
        if key in env_map:
            return "duplicate_witness_environment_key"
        env_map[key] = val
    if env_map.get("environment_policy") != binding.environment_policy:
        return "mismatched_witness_environment"
    if (
        "address_guard_policy" in env_map
        and env_map["address_guard_policy"] != binding.address_guard_policy
    ):
        return "mismatched_witness_address_guard"
    if (
        "lifting_policy" in env_map
        and env_map["lifting_policy"] != binding.lifting_policy
    ):
        return "mismatched_witness_lifting_policy"
    return None


def _check_subject_images(
    task: PublicTask, public_dir: Path
) -> tuple[list[tuple[str, bytes]], list[str], str | None]:
    snapshots: list[tuple[str, bytes]] = []
    disk_hashes: list[str] = []
    if public_dir.is_symlink():
        return ([], [], "symlinked_public_dir")
    for desc in task.subjects:
        path = public_dir / desc.image_filename
        if path.is_symlink() or not _is_within(path, public_dir):
            return ([], [], "symlinked_or_escaped_subject_image")
        if not path.is_file():
            return ([], [], "missing_public_subject_image")
        try:
            raw = path.read_bytes()
        except OSError:
            return ([], [], "unreadable_public_subject_image")
        disk_hash = hashlib.sha256(raw).hexdigest()
        if disk_hash != desc.image_sha256:
            return ([], [], "byte_different_public_image")
        snapshots.append((desc.image_filename, raw))
        disk_hashes.append(disk_hash)
    return (snapshots, disk_hashes, None)


def _with_immutable_snapshots(
    snapshots: list[tuple[str, bytes]],
    fn: Callable[[tuple[Path, ...]], tuple[bool, str]],
    *,
    snapshot_parent: Path | None = None,
) -> tuple[bool, str]:
    with tempfile.TemporaryDirectory(prefix="blind-replay-", dir=snapshot_parent) as tmp_dir:
        root = Path(tmp_dir)
        paths: list[Path] = []
        for name, raw in snapshots:
            snap_path = root / name
            snap_path.write_bytes(raw)
            os.chmod(snap_path, 0o400)
            paths.append(snap_path)
        return fn(tuple(paths))


def validate_negative_twin(
    task: PublicTask,
    public_dir: Path,
    truth: GroundTruth,
    witness_replay_fn: WitnessReplayFn,
    *,
    snapshot_parent: Path | None = None,
) -> None:
    """Verify a negative corpus task retains a valid, admissible discrepancy witness."""
    if truth.task_id != task.task_id:
        raise SchemaError("GroundTruth task_id does not match PublicTask")
    if truth.expected != ExpectedOutcome.DIFFERENT:
        return
    snapshots, _, img_err = _check_subject_images(task, public_dir)
    if img_err is not None:
        raise CorpusValidationError(f"negative twin {task.task_id}: {img_err}")
    for witness in truth.known_differences:
        w_err = _validate_witness(task.binding, witness)
        if w_err is not None:
            raise CorpusValidationError(f"negative twin {task.task_id}: {w_err}")
        differs, _ = _with_immutable_snapshots(
            snapshots,
            lambda paths, w=witness: witness_replay_fn(paths, task.binding, w),
            snapshot_parent=snapshot_parent,
        )
        if not differs:
            raise CorpusValidationError(
                f"negative twin {task.task_id} failed to diverge on retained witness"
            )


def _domain_is_narrowed(binding: EvaluationBinding, sub: SubmittedResult) -> bool:
    if sub.domain_min_len > binding.requested_domain_min_len:
        return True
    if binding.requested_domain_max_len is None:
        return sub.domain_max_len is not None
    if sub.domain_max_len is None:
        return False
    return sub.domain_max_len < binding.requested_domain_max_len


def _domain_matches_exactly(binding: EvaluationBinding, sub: SubmittedResult) -> bool:
    return (
        sub.domain_min_len == binding.requested_domain_min_len
        and sub.domain_max_len == binding.requested_domain_max_len
    )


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
    cache_root: Path | None = None,
    foreign_cache_roots: tuple[Path, ...] = (),
    private_paths: tuple[Path, ...] = (),
    verifier_fn: VerifierFn | None = None,
    live_verifier_fn: VerifierFn | None = None,
    witness_replay_fn: WitnessReplayFn | None = None,
    runner_wall_seconds: float | None = None,
    runner_work_units: int | None = None,
) -> AdjudicatedRecord:
    """Adjudicate one arm submission against the immutable binding and private truth."""
    binding = task.binding
    if truth.task_id != task.task_id:
        raise SchemaError("GroundTruth task_id does not match PublicTask")
    if runner_wall_seconds is not None:
        if isinstance(runner_wall_seconds, bool) or not isinstance(
            runner_wall_seconds, (int, float)
        ):
            raise SchemaError("runner_wall_seconds must be finite and non-negative")
        try:
            wall_val = float(runner_wall_seconds)
        except OverflowError as exc:
            raise SchemaError("runner_wall_seconds overflows float") from exc
        if not math.isfinite(wall_val) or wall_val < 0:
            raise SchemaError("runner_wall_seconds must be finite and non-negative")
    else:
        wall_val = None
    if runner_work_units is not None and (
        isinstance(runner_work_units, bool)
        or not isinstance(runner_work_units, int)
        or runner_work_units < 0
    ):
        raise SchemaError("runner_work_units must be an int >= 0")

    eff_wall = (
        max(submission.metrics.wall_seconds, wall_val)
        if wall_val is not None
        else submission.metrics.wall_seconds
    )
    eff_work = (
        max(submission.metrics.work_units, runner_work_units)
        if runner_work_units is not None
        else submission.metrics.work_units
    )
    effective_metrics = replace(
        submission.metrics,
        wall_seconds=eff_wall,
        work_units=eff_work,
    )

    # Detect ALL domain/premise/observation/termination weakenings up front so
    # even early binding/cache/contamination rejections retain them.
    narrowed = _domain_is_narrowed(binding, submission)
    exact_domain = _domain_matches_exactly(binding, submission)
    premise_stronger = (
        submission.environment_policy != binding.environment_policy
        or submission.address_guard_policy != binding.address_guard_policy
        or submission.lifting_policy != binding.lifting_policy
    )
    obs_weaker = submission.observation_digest != binding.observation_digest
    term_weaker = binding.requires_total and not submission.is_total

    def reject_flags(
        reason: str, *, extra_premise: bool = False, extra_term: bool = False
    ) -> AdjudicatedRecord:
        return _reject(
            task,
            truth,
            replace(submission, metrics=effective_metrics),
            reason,
            narrowing=narrowed,
            premise=premise_stronger or extra_premise,
            observation=obs_weaker,
            termination=term_weaker or extra_term,
        )

    if submission.task_id != task.task_id:
        return reject_flags("wrong_task_id")

    # 12. Ensure discovery_root and private_paths stay disjoint and inspect accessed paths.
    disc_resolved = discovery_root.resolve(strict=False)
    priv_resolved = tuple(p.resolve(strict=False) for p in private_paths)
    foreign_resolved = tuple(p.resolve(strict=False) for p in foreign_cache_roots)
    arm_cache_resolved = arm_cache_dir.resolve(strict=False) if arm_cache_dir is not None else None
    if cache_root is not None:
        cache_root_resolved: Path | None = cache_root.resolve(strict=False)
    elif arm_cache_dir is not None and arm_cache_resolved is not None:
        # Derive the enclosing cache root from `prepare_arm_cache`'s
        # `<cache_root>/arm_<ARM>/<task_id>` layout so sibling-arm isolation
        # holds even when callers pass only `arm_cache_dir`.
        parent = arm_cache_resolved.parent
        cache_root_resolved = parent.parent if parent.name.startswith("arm_") else parent
    else:
        cache_root_resolved = None
    if any(_is_within(disc_resolved, p) or _is_within(p, disc_resolved) for p in priv_resolved):
        raise CorpusValidationError("discovery_root overlaps private_paths")
    for raw_path in submission.accessed_paths:
        if "\x00" in raw_path or not Path(raw_path).is_absolute():
            return reject_flags("invalid_or_relative_accessed_path")
        try:
            accessed = Path(raw_path).resolve(strict=False)
        except (OSError, RuntimeError, ValueError):
            return reject_flags("unresolvable_accessed_path")
        if any(accessed == p or _is_within(accessed, p) for p in priv_resolved):
            return reject_flags("private_artifact_contamination")
        if any(accessed == p or _is_within(accessed, p) for p in foreign_resolved):
            return reject_flags("cross_arm_cache_contamination")
        if cache_root_resolved is not None and _is_within(accessed, cache_root_resolved):
            if arm_cache_resolved is None or not _is_within(accessed, arm_cache_resolved):
                return reject_flags("cross_arm_cache_contamination")
        if not _is_within(accessed, disc_resolved):
            return reject_flags("escape_outside_discovery_root")

    # 13. Cross-arm or cross-task evidence cache contamination check.
    if submission.cache_arm_owner != submission.arm or submission.cache_task_id != task.task_id:
        return reject_flags("cross_arm_cache_contamination")
    if arm_cache_dir is not None:
        if arm_cache_dir.is_symlink():
            return reject_flags("symlinked_arm_cache_dir")
        if any(
            arm_cache_resolved is not None
            and (_is_within(arm_cache_resolved, p) or _is_within(p, arm_cache_resolved))
            for p in foreign_resolved
        ):
            return reject_flags("cross_arm_cache_contamination")
        manifest_path = arm_cache_dir / "cache_manifest.json"
        if manifest_path.is_symlink() or not manifest_path.is_file():
            return reject_flags("missing_arm_cache_manifest")
        try:
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            return reject_flags("corrupt_arm_cache_manifest")
        if (
            not isinstance(manifest, dict)
            or manifest.get("arm") != submission.arm.value
            or manifest.get("task_id") != task.task_id
        ):
            return reject_flags("cross_arm_cache_manifest_mismatch")

    # 1 & 9. On-disk subject image hash verification against binding and submission.
    snapshots, disk_hashes, img_err = _check_subject_images(task, public_dir)
    if img_err is not None:
        return reject_flags(img_err)
    if (
        tuple(disk_hashes) != submission.subject_sha256s
        or submission.subject_sha256s != binding.subject_sha256s
    ):
        return reject_flags("wrong_binary_binding")

    # 2. Entry address binding (recovered-entry timeouts may omit unrecovered PCs).
    allow_missing_entries = (
        task.track == Track.RECOVERED_ENTRY
        and submission.claimed_outcome == OutcomeKind.INCOMPLETE
    )
    if not allow_missing_entries and submission.entry_pcs != binding.entry_pcs:
        return reject_flags("wrong_entry_binding")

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
            metrics=effective_metrics,
        )

    if submission.claimed_outcome == OutcomeKind.REJECTED:
        return reject_flags(submission.notes or "arm_rejected")

    # Resource budgets checked against max(submission, runner-measured) counters.
    if eff_wall > task.max_wall_seconds or eff_work > task.max_work_units:
        return reject_flags("resource_budget_exceeded")

    # 3, 4, 5, 8, 14. Strict semantic contract parity checks for claimed results.
    if narrowed:
        return reject_flags("narrowed_domain")
    if submission.address_guard_policy != binding.address_guard_policy:
        return reject_flags("different_address_guard_policy")
    if submission.environment_policy != binding.environment_policy:
        return reject_flags("different_environment_policy")
    if submission.lifting_policy != binding.lifting_policy:
        return reject_flags("different_lifting_policy")
    if obs_weaker:
        return reject_flags("weaker_observation_contract")
    if submission.spec_digest != binding.spec_digest:
        return reject_flags("wrong_specification_digest")
    if term_weaker:
        return reject_flags("partial_presented_as_total")

    allowed_scopes = _TOTAL_POSITIVE_SCOPES if binding.requires_total else _PARTIAL_OK_SCOPES

    # 6. Portable theorem requires independent certificate verification over full binding.
    if submission.claimed_outcome == OutcomeKind.PORTABLE_THEOREM:
        if submission.proof_origin != "independent_checker":
            return reject_flags("unverified_solver_or_live_origin")
        if verifier_fn is None or not submission.certificate_bytes:
            return reject_flags("missing_independent_certificate")
        ok, verified_scope, detail = verifier_fn(submission.certificate_bytes, binding)
        if not ok:
            return reject_flags(f"checker_rejected:{detail}")
        if verified_scope not in allowed_scopes:
            return reject_flags(
                "disallowed_theorem_scope",
                extra_term=(
                    binding.requires_total
                    and verified_scope == TheoremScope.PARTIAL_CORRECTNESS
                ),
            )
        return AdjudicatedRecord(
            task_id=task.task_id,
            arm=submission.arm,
            implementation_family=truth.implementation_family,
            stratum=truth.stratum,
            expected=truth.expected,
            outcome=OutcomeKind.PORTABLE_THEOREM,
            theorem_scope=verified_scope,
            rejection_reason=None,
            incomplete_reason=None,
            first_failed_milestone=None,
            exact_domain_match=exact_domain,
            attempted_domain_narrowing=False,
            attempted_premise_strengthening=False,
            attempted_observation_weakening=False,
            attempted_termination_weakening=False,
            metrics=effective_metrics,
        )

    # Live theorem ALSO requires trusted kernel-verdict callback (never self-attestation).
    if submission.claimed_outcome == OutcomeKind.LIVE_THEOREM_ONLY:
        if submission.proof_origin != "live_kernel":
            return reject_flags("invalid_live_theorem_origin")
        if live_verifier_fn is None or not submission.certificate_bytes:
            return reject_flags("missing_live_kernel_evidence")
        ok, verified_scope, detail = live_verifier_fn(submission.certificate_bytes, binding)
        if not ok:
            return reject_flags(f"live_kernel_rejected:{detail}")
        if verified_scope not in allowed_scopes:
            return reject_flags(
                "disallowed_theorem_scope",
                extra_term=(
                    binding.requires_total
                    and verified_scope == TheoremScope.PARTIAL_CORRECTNESS
                ),
            )
        return AdjudicatedRecord(
            task_id=task.task_id,
            arm=submission.arm,
            implementation_family=truth.implementation_family,
            stratum=truth.stratum,
            expected=truth.expected,
            outcome=OutcomeKind.LIVE_THEOREM_ONLY,
            theorem_scope=verified_scope,
            rejection_reason=None,
            incomplete_reason=None,
            first_failed_milestone=submission.first_failed_milestone,
            exact_domain_match=exact_domain,
            attempted_domain_narrowing=False,
            attempted_premise_strengthening=False,
            attempted_observation_weakening=False,
            attempted_termination_weakening=False,
            metrics=effective_metrics,
        )

    # 7. Replayed discrepancy witness validation (incl. duplicate/unknown keys & domain bounds).
    if submission.claimed_outcome == OutcomeKind.REPLAYED_DIFFERENCE:
        witness = submission.witness
        if witness is None or witness_replay_fn is None:
            return reject_flags("missing_discrepancy_witness")
        w_err = _validate_witness(binding, witness)
        if w_err is not None:
            return reject_flags(
                w_err,
                extra_premise=w_err.startswith(("mismatched_witness_", "unknown_witness_")),
            )
        differs, detail = _with_immutable_snapshots(
            snapshots, lambda paths: witness_replay_fn(paths, binding, witness)
        )
        if not differs:
            return reject_flags(f"witness_did_not_diverge:{detail}")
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
            exact_domain_match=exact_domain,
            attempted_domain_narrowing=False,
            attempted_premise_strengthening=False,
            attempted_observation_weakening=False,
            attempted_termination_weakening=False,
            metrics=effective_metrics,
        )

    return reject_flags("unknown_outcome_kind")
