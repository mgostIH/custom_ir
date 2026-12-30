"""Honest blind A-F (+ E0/E1/F0/F1) evaluation runner atop `tools/blind_harness/`.

Indexes every stripped ELF inside a fresh isolated per-arm/per-task cache using
the frozen `custom-ir` release binary, adjudicates strictly via
`adjudicate_submission`, and reports real admission/lifting telemetry without
spoofing unimplemented autonomous discovery-to-cert-v2 CLI verdicts.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import tempfile
import time
from typing import Any

from tools.blind_harness.adjudicate import (
    CorpusValidationError,
    adjudicate_submission,
    prepare_arm_cache,
)
from tools.blind_harness.metrics import (
    compute_metrics,
    compute_paired_transitions,
    family_bootstrap_rate_ci,
)
from tools.blind_harness.schema import (
    AdjudicatedRecord,
    Arm,
    IncompleteReason,
    Milestone,
    OutcomeKind,
    ResourceMetrics,
    SchemaError,
    SubmittedResult,
)

from .corpus import BuiltCorpus, CorpusTask


ALL_ARMS: tuple[Arm, ...] = (
    Arm.A,
    Arm.B,
    Arm.C,
    Arm.D,
    Arm.E,
    Arm.F,
    Arm.E0,
    Arm.E1,
    Arm.F0,
    Arm.F1,
)

PAIRED_EDGES: tuple[tuple[Arm, Arm], ...] = (
    (Arm.A, Arm.B),
    (Arm.B, Arm.C),
    (Arm.C, Arm.D),
    (Arm.D, Arm.E),
    (Arm.E, Arm.F),
    (Arm.E0, Arm.E1),
    (Arm.E0, Arm.F0),
    (Arm.E1, Arm.F1),
    (Arm.F0, Arm.F1),
)


@dataclass(frozen=True)
class EvalReport:
    arm_metrics: dict[str, dict[str, Any]]
    arm_bootstrap_ci: dict[str, tuple[float, float]]
    paired: list[dict[str, Any]]
    index_summary: dict[str, Any]
    index_failures: list[dict[str, str]]
    rejected_count: int
    records_by_arm: dict[str, tuple[AdjudicatedRecord, ...]]
    any_release_blocker: bool


def _checked_abs_root(path: Path, label: str) -> Path:
    """Make `path` absolute without collapsing `link/..` or following a final symlink."""
    if ".." in path.parts:
        raise SchemaError(f"refusing parent-traversal component in {label}: {path}")
    if path.is_symlink():
        raise SchemaError(f"refusing symlink {label}: {path}")
    return path if path.is_absolute() else (Path.cwd() / path)


def _kernel_overflow_uid() -> int | None:
    try:
        return int(Path("/proc/sys/kernel/overflowuid").read_text(encoding="utf-8").strip())
    except (OSError, ValueError):
        return None


def _ancestors_safe(candidate: Path, uid: int, overflow_uid: int | None) -> bool:
    """Ensure every path component from `candidate` up to `/` resists directory swaps."""
    # If the kernel's overflowuid equals our euid, ownership cannot be distinguished
    # from unmapped foreign owners.
    if overflow_uid is not None and uid == overflow_uid:
        return False
    # Check the leaf strictly: must be owned by root (0) or euid, non-symlink, and
    # either owner-private (no group/other write) or sticky.
    for depth, node in enumerate((candidate, *candidate.parents)):
        if node.is_symlink() or not node.is_dir():
            return False
        try:
            st = os.lstat(node)
        except OSError:
            return False
        is_leaf = depth == 0
        sticky = bool(st.st_mode & stat.S_ISVTX)
        owner_private = (st.st_mode & 0o022) == 0
        if is_leaf:
            if st.st_uid not in (0, uid):
                return False
            if not (owner_private or sticky):
                return False
        else:
            # Ancestors must be non-writable by others unless sticky; reject unmapped
            # owners except sticky system `/tmp` where unprivileged user namespaces map
            # host root to overflowuid.
            if not (owner_private or sticky):
                return False
            if st.st_uid not in (0, uid):
                is_sticky_sys_tmp = (
                    overflow_uid is not None
                    and st.st_uid == overflow_uid
                    and sticky
                    and node in (Path("/tmp"), Path("/var/tmp"))
                )
                if not is_sticky_sys_tmp:
                    return False
    return True


def _trusted_snapshot_parent(cache_root: Path, explicit: Path | None = None) -> Path:
    """Select an explicit verifiably-owned temp parent outside `cache_root`."""
    uid = os.geteuid()
    overflow_uid = _kernel_overflow_uid()
    resolved_cache = cache_root.resolve(strict=False)
    candidates = (explicit,) if explicit is not None else (Path("/tmp"), Path("/var/tmp"), cache_root.parent)
    for candidate in candidates:
        if candidate is None or candidate.is_symlink() or not candidate.is_dir():
            continue
        resolved = candidate.resolve(strict=False)
        if resolved == resolved_cache or resolved_cache in resolved.parents:
            continue
        if not _ancestors_safe(candidate, uid, overflow_uid):
            continue
        if os.access(candidate, os.W_OK | os.X_OK):
            return candidate
    raise SchemaError("no verifiably owned sticky or owner-only temp parent available")


def _read_regular_nofollow(path: Path) -> bytes:
    """Open and read a regular file without following symlinks or blocking on FIFOs."""
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(path, flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise OSError("not a regular file")
        chunks: list[bytes] = []
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _index_subject(
    custom_ir_bin: Path,
    elf_path: Path,
    entry_pc: int,
    out_dir: Path,
    tag: str,
    timeout_s: float,
) -> tuple[str, float, int, dict[str, Any]]:
    """Run real `custom-ir index elf` inside the arm's isolated cache dir.

    Returns status in `{"ok", "timeout", "failed"}`.
    """
    idx_path = out_dir / f"{tag}.index"
    prof_path = out_dir / f"{tag}.profile.json"
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            [
                str(custom_ir_bin),
                "index",
                "elf",
                str(elf_path),
                "--index-out",
                str(idx_path),
                "--entry",
                hex(entry_pc),
                "--profile-out",
                str(prof_path),
                "--jobs",
                "1",
            ],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return ("timeout", time.monotonic() - t0, 0, {"error": f"timeout_after_{timeout_s:.3f}s"})
    except OSError as exc:
        return ("failed", time.monotonic() - t0, 0, {"error": str(exc)[:240]})
    elapsed = time.monotonic() - t0
    if proc.returncode != 0:
        return ("failed", elapsed, 0, {"error": proc.stderr.strip()[:240] or f"rc={proc.returncode}"})
    if not idx_path.is_file() or idx_path.stat().st_size == 0:
        return ("failed", elapsed, 0, {"error": "missing_or_empty_index"})
    idx_bytes = idx_path.stat().st_size
    if not prof_path.is_file():
        return ("failed", elapsed, idx_bytes, {"error": "missing_profile_json"})
    try:
        loaded = json.loads(prof_path.read_text(encoding="utf-8"))
        if not isinstance(loaded, dict):
            return ("failed", elapsed, idx_bytes, {"error": "non_object_profile_json"})
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        return ("failed", elapsed, idx_bytes, {"error": f"corrupt_profile_json:{exc}"[:240]})
    return ("ok", elapsed, idx_bytes, loaded)


def run_blind_eval(
    corpus: BuiltCorpus,
    custom_ir_bin: Path,
    cache_root: Path,
    *,
    arms: tuple[Arm, ...] = ALL_ARMS,
    tasks: tuple[CorpusTask, ...] | None = None,
    bootstrap_resamples: int = 200,
    snapshot_parent: Path | None = None,
) -> EvalReport:
    """Execute real stripped-ELF indexing and honest adjudication per arm."""
    resolved_bin = custom_ir_bin.resolve()
    if not resolved_bin.is_file() or not os.access(resolved_bin, os.X_OK):
        raise FileNotFoundError(f"executable custom-ir binary not found: {resolved_bin}")
    if len(set(arms)) != len(arms):
        raise SchemaError("duplicate arms supplied to run_blind_eval")
    if not arms:
        raise SchemaError("at least one arm is required")

    abs_cache_root = _checked_abs_root(cache_root, "cache_root")
    abs_private_root = _checked_abs_root(corpus.private_root, "private_root")
    explicit_snap = _checked_abs_root(snapshot_parent, "snapshot_parent") if snapshot_parent is not None else None
    snap_parent = _trusted_snapshot_parent(abs_cache_root, explicit_snap)
    selected = corpus.tasks if tasks is None else tasks
    expected_ids = frozenset(ct.task.task_id for ct in selected)

    records_by_arm: dict[str, tuple[AdjudicatedRecord, ...]] = {}
    arm_metrics: dict[str, dict[str, Any]] = {}
    arm_ci: dict[str, tuple[float, float]] = {}

    indexed_ok = 0
    indexed_fail = 0
    subjects_attempted = 0
    subjects_skipped = 0
    subjects_timed_out = 0
    rejected_count = 0
    index_times: list[float] = []
    index_sizes: list[int] = []
    profile_keys: set[str] = set()
    index_failures: list[dict[str, str]] = []

    for arm in arms:
        arm_records: list[AdjudicatedRecord] = []
        for ct in selected:
            pub = ct.task
            binding = pub.binding
            abs_pub_dir = _checked_abs_root(ct.public_dir, "public_dir")
            cache_manifest = prepare_arm_cache(abs_cache_root, arm, pub.task_id)
            cdir = cache_manifest.cache_dir
            if cdir.is_symlink():
                raise CorpusValidationError(f"refusing symlink arm cache dir {cdir}")
            # Refuse pre-populated arm caches so implicit files such as
            # `accepted_premises.json` cannot leak state across runs or arms.
            existing_entries = {p.name for p in cdir.iterdir()}
            if existing_entries != {"cache_manifest.json"}:
                raise CorpusValidationError(
                    f"arm cache dir is not fresh for ({arm.value}, {pub.task_id}): {sorted(existing_entries)}"
                )

            accessed: list[str] = []
            total_wall = 0.0
            total_idx_bytes = 0
            all_indexed = True
            saw_timeout = False
            fail_details: list[str] = []
            for idx, subj in enumerate(pub.subjects):
                raw_elf = abs_pub_dir / subj.image_filename
                if raw_elf.is_symlink():
                    indexed_fail += 1
                    all_indexed = False
                    err = f"symlinked_subject_image_s{idx}"
                    fail_details.append(err)
                    index_failures.append(
                        {"arm": arm.value, "task_id": pub.task_id, "subject": f"s{idx}", "error": err}
                    )
                    continue
                elf_path = raw_elf.resolve()
                try:
                    elf_path.relative_to(abs_pub_dir.resolve())
                except ValueError:
                    indexed_fail += 1
                    all_indexed = False
                    err = f"escaped_subject_image_s{idx}"
                    fail_details.append(err)
                    index_failures.append(
                        {"arm": arm.value, "task_id": pub.task_id, "subject": f"s{idx}", "error": err}
                    )
                    continue
                accessed.append(str(raw_elf))
                try:
                    raw_bytes = _read_regular_nofollow(raw_elf)
                except OSError as exc:
                    indexed_fail += 1
                    all_indexed = False
                    err = f"unreadable_subject_image_s{idx}:{type(exc).__name__}"
                    fail_details.append(err)
                    index_failures.append(
                        {"arm": arm.value, "task_id": pub.task_id, "subject": f"s{idx}", "error": err}
                    )
                    continue
                if hashlib.sha256(raw_bytes).hexdigest() != subj.image_sha256:
                    indexed_fail += 1
                    all_indexed = False
                    err = f"subject_hash_mismatch_before_index_s{idx}"
                    fail_details.append(err)
                    index_failures.append(
                        {"arm": arm.value, "task_id": pub.task_id, "subject": f"s{idx}", "error": err}
                    )
                    continue

                remaining_s = pub.max_wall_seconds - total_wall
                if remaining_s <= 0.0:
                    indexed_fail += 1
                    subjects_skipped += 1
                    saw_timeout = True
                    all_indexed = False
                    err = f"timeout_budget_exhausted_before_s{idx}"
                    fail_details.append(f"s{idx}:{err}")
                    index_failures.append(
                        {"arm": arm.value, "task_id": pub.task_id, "subject": f"s{idx}", "error": err}
                    )
                    continue

                # Write verified bytes into an exclusive 0o700 temp directory (not the
                # shared cache directory) so another cache writer cannot swap the file.
                subjects_attempted += 1
                with tempfile.TemporaryDirectory(prefix="blind-idx-", dir=snap_parent) as snap_dir:
                    snap_path = Path(snap_dir) / f"s{idx}.input.bin"
                    snap_path.write_bytes(raw_bytes)
                    os.chmod(snap_path, 0o400)
                    status, dt, sz, prof = _index_subject(
                        resolved_bin, snap_path, subj.entry_pc, cdir, f"s{idx}", remaining_s
                    )
                total_wall += dt
                total_idx_bytes += sz
                index_times.append(dt)
                if status == "ok":
                    indexed_ok += 1
                    index_sizes.append(sz)
                    profile_keys.update(str(k) for k in prof.keys())
                else:
                    indexed_fail += 1
                    all_indexed = False
                    if status == "timeout":
                        subjects_timed_out += 1
                        saw_timeout = True
                    err = str(prof.get("error", "index_failed"))
                    fail_details.append(f"s{idx}:{err}")
                    index_failures.append(
                        {"arm": arm.value, "task_id": pub.task_id, "subject": f"s{idx}", "error": err}
                    )

            # Honest verdict: `custom-ir` exposes `index`/`trace-audit`/`pseudo`/`self-test`,
            # not an autonomous stripped-ELF -> discovery -> cert-v2 CLI driver yet.
            # Work units remain 0 (output `.index` byte size is reported separately in
            # `index_summary.total_index_bytes`, never conflated with solver work).
            if not all_indexed:
                if saw_timeout:
                    inc_reason = IncompleteReason.TIMEOUT
                    milestone = "index_timeout"
                else:
                    inc_reason = IncompleteReason.TRANSITION_RECOVERY
                    milestone = "custom_ir_index_elf"
                note = f"index_failed: {'; '.join(fail_details)}"
            else:
                inc_reason = IncompleteReason.NO_APPLICABLE_THEORY
                milestone = "autonomous_discovery_cli_missing"
                note = (
                    f"stripped ELF indexed ({total_idx_bytes} B); no autonomous "
                    "blind discovery->cert-v2 CLI driver yet"
                )

            sub = SubmittedResult(
                task_id=pub.task_id,
                arm=arm,
                claimed_outcome=OutcomeKind.INCOMPLETE,
                subject_sha256s=binding.subject_sha256s,
                entry_pcs=binding.entry_pcs,
                domain_min_len=binding.requested_domain_min_len,
                domain_max_len=binding.requested_domain_max_len,
                observation_name=binding.observation_name,
                observation_digest=binding.observation_digest,
                spec_name=binding.spec_name,
                spec_digest=binding.spec_digest,
                is_total=binding.requires_total,
                environment_policy=binding.environment_policy,
                address_guard_policy=binding.address_guard_policy,
                lifting_policy=binding.lifting_policy,
                cache_arm_owner=arm,
                cache_task_id=pub.task_id,
                proof_origin="none",
                incomplete_reason=inc_reason,
                first_failed_milestone=milestone,
                milestones=(
                    Milestone(name="index_stripped_elf", wall_seconds=total_wall, work_units=0),
                ),
                metrics=ResourceMetrics(
                    wall_seconds=total_wall,
                    work_units=0,
                ),
                accessed_paths=tuple(accessed),
                notes=note,
            )
            rec = adjudicate_submission(
                pub,
                abs_pub_dir,
                ct.truth,
                sub,
                discovery_root=abs_pub_dir,
                arm_cache_dir=cdir,
                cache_root=abs_cache_root,
                private_paths=(abs_private_root,),
                runner_wall_seconds=total_wall,
                runner_work_units=0,
            )
            if rec.outcome == OutcomeKind.REJECTED:
                rejected_count += 1
            arm_records.append(rec)

        rec_tuple = tuple(arm_records)
        records_by_arm[arm.value] = rec_tuple
        arm_metrics[arm.value] = compute_metrics(expected_ids, rec_tuple)
        arm_ci[arm.value] = family_bootstrap_rate_ci(
            rec_tuple, seed=0, resamples=bootstrap_resamples
        )

    paired: list[dict[str, Any]] = []
    arm_set = set(arms)
    for left, right in PAIRED_EDGES:
        if left in arm_set and right in arm_set:
            paired.append(
                compute_paired_transitions(
                    left, records_by_arm[left.value], right, records_by_arm[right.value]
                )
            )

    any_blocker = any(m["release_blocker"] for m in arm_metrics.values())
    index_summary = {
        "arms_executed": len(arms),
        "subjects_attempted": subjects_attempted,
        "subjects_skipped": subjects_skipped,
        "subjects_timed_out": subjects_timed_out,
        "subjects_indexed_ok": indexed_ok,
        "subjects_indexed_fail": indexed_fail,
        "rejected_count": rejected_count,
        "total_index_seconds": round(sum(index_times), 4),
        "mean_index_seconds_per_attempted_subject": (
            round(sum(index_times) / subjects_attempted, 4) if subjects_attempted else 0.0
        ),
        "total_index_bytes": sum(index_sizes),
        "observed_profile_keys": sorted(profile_keys),
    }
    return EvalReport(
        arm_metrics=arm_metrics,
        arm_bootstrap_ci=arm_ci,
        paired=paired,
        index_summary=index_summary,
        index_failures=index_failures,
        rejected_count=rejected_count,
        records_by_arm=records_by_arm,
        any_release_blocker=any_blocker,
    )
