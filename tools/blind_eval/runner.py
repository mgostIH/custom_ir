"""Honest blind A-F (+ E0/E1/F0/F1) evaluation runner atop `tools/blind_harness/`.

Indexes every stripped ELF inside a fresh isolated per-arm/per-task cache using
the frozen `custom-ir` release binary, adjudicates strictly via
`adjudicate_submission`, and reports real admission/lifting telemetry without
spoofing unimplemented autonomous discovery-to-cert-v2 CLI verdicts.
"""

from __future__ import annotations

from collections.abc import Callable
from contextlib import nullcontext
from dataclasses import dataclass, replace
import os
from pathlib import Path
import selectors
import stat
import subprocess
import tempfile
import time
from typing import Any

from tools.blind_harness.adjudicate import (
    CorpusValidationError,
    VerifierFn,
    WitnessReplayFn,
    _check_subject_images,
    _immutable_snapshots,
    _strict_json,
    _write_public_task,
    adjudicate_submission,
    prepare_arm_cache,
)
from tools.blind_harness.files import ancestors_safe, kernel_overflow_uid
from tools.blind_harness.metrics import (
    compute_metrics,
    compute_paired_transitions,
    family_bootstrap_rate_ci,
)
from tools.blind_harness.schema import (
    AdjudicatedRecord,
    Arm,
    EvaluationBinding,
    IncompleteReason,
    Milestone,
    OutcomeKind,
    PrivateWitness,
    ReplayResult,
    ResourceMetrics,
    SchemaError,
    SubmittedResult,
    Track,
    VerificationResult,
)
from tools.blind_harness.verify import (
    ExpectedProblemBuilder,
    _pin_checker_abs_path,
    decode_submission,
    make_live_verifier,
    make_standalone_verifier,
)

from .corpus import BuiltCorpus, CorpusTask, _build_stripped_elf_loader, _replay_input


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
class ArmDriver:
    """Optional standalone discovery executable and trusted stdout decoder.

    The executable receives `(*base_args, "--arm", NAME)`, reads
    `public_task.json`, and can write only `cache/`. The decoder parses a
    submission, never an expected problem.
    """

    executable: Path
    decode: Callable[[bytes], SubmittedResult] | None = None
    base_args: tuple[str, ...] = ()
    decode_with_context: Callable[[bytes, Path, Arm], SubmittedResult] | None = None
    pinned_output: bool = False

    def __post_init__(self) -> None:
        if (self.decode is None) == (self.decode_with_context is None):
            raise SchemaError("ArmDriver requires exactly one of decode or decode_with_context")
        if not isinstance(self.base_args, tuple) or any(
            not isinstance(arg, str) or "\x00" in arg for arg in self.base_args
        ):
            raise SchemaError("ArmDriver.base_args must be a tuple of NUL-free strings")
        if type(self.pinned_output) is not bool:
            raise SchemaError("ArmDriver.pinned_output must be boolean")


def make_blind_equiv_driver(
    custom_ir_bin: Path,
    cache_dir_name: str = "cache",
    *,
    pinned_output: bool = False,
) -> ArmDriver:
    """Create an `ArmDriver` invoking `<custom_ir_bin> blind-equiv --arm <ARM>`."""
    if cache_dir_name != "cache":
        raise SchemaError(
            f"unsupported cache_dir_name {cache_dir_name!r}; isolated mount exposes only 'cache'"
        )
    return ArmDriver(
        executable=custom_ir_bin,
        decode=None,
        base_args=("blind-equiv",),
        decode_with_context=lambda raw, cache_dir, arm: decode_submission(
            raw, cache_dir=cache_dir, expected_arm=arm
        ),
        pinned_output=pinned_output,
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


def _trusted_snapshot_parent(cache_root: Path, explicit: Path | None = None) -> Path:
    """Select an explicit verifiably-owned temp parent outside `cache_root`."""
    uid = os.geteuid()
    overflow_uid = kernel_overflow_uid()
    resolved_cache = cache_root.resolve(strict=False)
    candidates = (explicit,) if explicit is not None else (Path("/tmp"), Path("/var/tmp"), cache_root.parent)
    for candidate in candidates:
        if candidate is None or candidate.is_symlink() or not candidate.is_dir():
            continue
        resolved = candidate.resolve(strict=False)
        if resolved == resolved_cache or resolved_cache in resolved.parents:
            continue
        if not ancestors_safe(candidate, uid, overflow_uid):
            continue
        if os.access(candidate, os.W_OK | os.X_OK):
            return candidate
    raise SchemaError("no verifiably owned sticky or owner-only temp parent available")


class _OutputLimitExceeded(OSError):
    """The isolated process exceeded its per-stream output limit."""


def _run_isolated(
    executable: Path, args: list[str], view: Path, cache: Path, timeout: float,
    *, pinned_output: bool = False, max_output_bytes: int = 1 << 20,
) -> subprocess.CompletedProcess[bytes]:
    """Fail closed if a private mount/user/PID/network namespace cannot be created."""
    # Do not expose host /proc, /tmp, cwd, environment, corpus roots, or even
    # the directory containing the executable. Only the native runtime is shared.
    command = [
        "bwrap", "--unshare-user", "--disable-userns", "--unshare-pid", "--unshare-net",
        "--unshare-ipc", "--unshare-uts", "--unshare-cgroup-try", "--new-session", "--die-with-parent",
        "--cap-drop", "ALL", "--clearenv", "--ro-bind", str(executable), "/program",
        "--ro-bind", "/lib64/ld-linux-x86-64.so.2", "/lib64/ld-linux-x86-64.so.2",
    ]
    if pinned_output:
        # ir_core::io::PinnedOutput requires /proc/self/fd for atomic writes.
        # Mount a fresh procfs in the indexer's PID namespace only.
        command.extend(("--proc", "/proc"))
    for root in ("/lib64", "/lib/x86_64-linux-gnu"):
        for lib in ("libc.so.6", "libm.so.6", "libgcc_s.so.1"):
            command.extend(("--ro-bind-try", f"{root}/{lib}", f"{root}/{lib}"))
    command.extend((
        "--ro-bind", str(view), "/task", "--bind", str(cache), "/task/cache",
        "--remount-ro", "/", "--chdir", "/task", "--", "/program", *args,
    ))
    deadline = time.monotonic() + timeout
    stdout, stderr = bytearray(), bytearray()
    with subprocess.Popen(
        command, cwd=view, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, bufsize=0, env={"PATH": os.defpath},
    ) as proc, selectors.DefaultSelector() as reader:
        try:
            reader.register(proc.stdout, selectors.EVENT_READ, ("stdout", stdout))
            reader.register(proc.stderr, selectors.EVENT_READ, ("stderr", stderr))
            while reader.get_map():
                remaining = deadline - time.monotonic()
                if remaining <= 0 or not (ready := reader.select(remaining)):
                    raise subprocess.TimeoutExpired(command, timeout)
                for key, _ in ready:
                    name, buf = key.data
                    room = max_output_bytes - len(buf)
                    chunk = os.read(key.fd, min(65536, room + 1))
                    if not chunk:
                        reader.unregister(key.fd)
                    elif len(chunk) > room:
                        raise _OutputLimitExceeded(f"{name} exceeds {max_output_bytes} bytes")
                    else:
                        buf.extend(chunk)
            code = proc.wait(timeout=max(0.0, deadline - time.monotonic()))
        finally:
            # Never communicate() with an unbounded writer. On error, kill the
            # namespace supervisor; Popen closes both pipes and reaps it on exit.
            if proc.returncode is None:
                proc.kill()
    return subprocess.CompletedProcess(command, code, bytes(stdout), bytes(stderr))


def _index_subject(
    custom_ir_bin: Path,
    elf_path: Path,
    entry_pc: int | None,
    out_dir: Path,
    tag: str,
    timeout_s: float,
) -> tuple[str, float, int, dict[str, Any]]:
    """Run real `custom-ir index elf` inside the arm's isolated cache dir.

    Returns status in `{"ok", "timeout", "failed"}`.
    """
    idx_path = out_dir / f"{tag}.index"
    prof_path = out_dir / f"{tag}.profile.json"
    args = ["index", "elf", f"./{elf_path.name}", "--index-out", f"cache/{idx_path.name}",
            "--profile-out", f"cache/{prof_path.name}", "--jobs", "1"]
    if entry_pc is not None:
        args.extend(("--entry", hex(entry_pc)))
    t0 = time.monotonic()
    try:
        proc = _run_isolated(custom_ir_bin, args, elf_path.parent, out_dir, timeout_s, pinned_output=True)
    except subprocess.TimeoutExpired:
        return ("timeout", time.monotonic() - t0, 0, {"error": f"timeout_after_{timeout_s:.3f}s"})
    except OSError as exc:
        return ("failed", time.monotonic() - t0, 0, {"error": str(exc)[:240]})
    elapsed = time.monotonic() - t0
    if proc.returncode != 0:
        error = proc.stderr[:240].decode("utf-8", "replace").strip()
        return ("failed", elapsed, 0, {"error": error or f"rc={proc.returncode}"})
    try:
        index = idx_path.lstat()
    except OSError:
        return ("failed", elapsed, 0, {"error": "missing_index"})
    if not stat.S_ISREG(index.st_mode) or not index.st_size:
        return ("failed", elapsed, 0, {"error": "invalid_or_empty_index"})
    idx_bytes = index.st_size
    try:
        loaded = _strict_json(prof_path)
        if not isinstance(loaded, dict):
            return ("failed", elapsed, idx_bytes, {"error": "non_object_profile_json"})
    except (OSError, ValueError) as exc:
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
    driver: ArmDriver | None = None,
    verifier_fn: VerifierFn | None = None,
    live_verifier_fn: VerifierFn | None = None,
    checker_bin: Path | None = None,
    expected_problem_builder: ExpectedProblemBuilder | None = None,
    live_check_fn: VerifierFn | None = None,
) -> EvalReport:
    """Execute real stripped-ELF indexing and honest adjudication per arm."""
    resolved_bin = custom_ir_bin.resolve()
    if not resolved_bin.is_file() or not os.access(resolved_bin, os.X_OK):
        raise FileNotFoundError(f"executable custom-ir binary not found: {resolved_bin}")
    if len(set(arms)) != len(arms):
        raise SchemaError("duplicate arms supplied to run_blind_eval")
    if not arms:
        raise SchemaError("at least one arm is required")

    if verifier_fn is not None and (checker_bin is not None or expected_problem_builder is not None):
        raise SchemaError("cannot combine verifier_fn with checker_bin or expected_problem_builder")
    if checker_bin is None and expected_problem_builder is not None:
        raise SchemaError("expected_problem_builder requires checker_bin")
    if live_verifier_fn is not None and live_check_fn is not None:
        raise SchemaError("cannot combine live_verifier_fn with live_check_fn")

    effective_live_verifier = (
        live_verifier_fn
        if live_verifier_fn is not None
        else make_live_verifier(live_check_fn)
    )

    abs_cache_root = _checked_abs_root(cache_root, "cache_root")
    abs_private_root = _checked_abs_root(corpus.private_root, "private_root")
    explicit_snap = _checked_abs_root(snapshot_parent, "snapshot_parent") if snapshot_parent is not None else None
    snap_parent = _trusted_snapshot_parent(abs_cache_root, explicit_snap)

    # Toolchain startup is harness setup, not witness work. Index-only runs
    # never submit witnesses and should not require a compiler.
    with (tempfile.TemporaryDirectory(prefix="blind-loader-", dir=snap_parent)
          if driver is not None else nullcontext()) as work:
        replay = None
        if work is not None:
            loader = _build_stripped_elf_loader(Path(work))

            def replay(paths: tuple[Path, ...], binding: EvaluationBinding, witness: PrivateWitness) -> ReplayResult:
                return _replay_input(loader, paths, binding, witness.input_bytes_hex)

        return _run_arms(
            corpus.tasks if tasks is None else tasks, arms, resolved_bin, abs_cache_root,
            abs_private_root, snap_parent, bootstrap_resamples, driver,
            verifier_fn, effective_live_verifier, replay,
            checker_bin=checker_bin,
            expected_problem_builder=expected_problem_builder,
        )


def _run_arms(
    tasks: tuple[CorpusTask, ...], arms: tuple[Arm, ...], resolved_bin: Path,
    abs_cache_root: Path, abs_private_root: Path, snap_parent: Path, bootstrap_resamples: int,
    driver: ArmDriver | None, verifier_fn: VerifierFn | None,
    live_verifier_fn: VerifierFn | None, replay: WitnessReplayFn | None,
    *,
    checker_bin: Path | None = None,
    expected_problem_builder: ExpectedProblemBuilder | None = None,
) -> EvalReport:
    # Execute strictly in opaque `task_id` order so evaluation schedule never
    # leaks corpus construction or polarity ordering across arms.
    selected = sorted(tasks, key=lambda ct: ct.task.task_id)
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

            snapshots, _, img_err = _check_subject_images(pub, abs_pub_dir)
            total_wall = 0.0
            all_indexed = True
            saw_timeout = False
            submission = None
            milestone = "custom_ir_index_elf"
            inc_reason = IncompleteReason.TRANSITION_RECOVERY
            with _immutable_snapshots(snapshots, snapshot_parent=snap_parent) as paths:
                if not img_err:
                    view = paths[0].parent
                    _write_public_task(pub, view).chmod(0o400)
                    (view / "cache").mkdir(mode=0o700)
                for idx, subj in enumerate(pub.subjects):
                    remaining_s = pub.max_wall_seconds - total_wall
                    if img_err:
                        status, prof = "failed", {"error": img_err}
                        subjects_skipped += 1
                    elif remaining_s <= 0.0:
                        status, prof = "timeout", {"error": "timeout_budget_exhausted"}
                        subjects_skipped += 1
                    else:
                        subjects_attempted += 1
                        entry = subj.entry_pc if pub.track == Track.SUPPLIED_ENTRY else None
                        status, dt, sz, prof = _index_subject(
                            resolved_bin, paths[idx], entry, cdir, f"s{idx}", remaining_s
                        )
                        total_wall += dt
                        index_times.append(dt)
                        if status == "ok":
                            indexed_ok += 1
                            index_sizes.append(sz)
                            profile_keys.update(str(k) for k in prof)
                            continue
                        if status == "timeout":
                            subjects_timed_out += 1
                    indexed_fail += 1
                    all_indexed = False
                    saw_timeout |= status == "timeout"
                    index_failures.append({
                        "arm": arm.value, "task_id": pub.task_id, "subject": f"s{idx}",
                        "error": str(prof["error"]),
                    })

                if saw_timeout:
                    inc_reason, milestone = IncompleteReason.TIMEOUT, "index_timeout"
                elif all_indexed and driver is None:
                    # Indexing alone establishes no theorem and no discrepancy.
                    inc_reason = IncompleteReason.NO_APPLICABLE_THEORY
                    milestone = "autonomous_discovery_cli_missing"
                elif all_indexed and driver is not None:
                    milestone = "discovery"
                    started = time.monotonic()
                    try:
                        proc = _run_isolated(
                            driver.executable.resolve(),
                            [*driver.base_args, "--arm", arm.value],
                            view,
                            cdir,
                            max(0.0, pub.max_wall_seconds - total_wall),
                            pinned_output=driver.pinned_output,
                        )
                        if proc.returncode != 0:
                            inc_reason = IncompleteReason.DRIVER_FAILED
                            milestone = f"driver_exit_{proc.returncode}"
                        else:
                            if driver.decode_with_context is not None:
                                submission = driver.decode_with_context(proc.stdout, cdir, arm)
                            else:
                                assert driver.decode is not None
                                submission = driver.decode(proc.stdout)
                            if submission.arm != arm:
                                submission = replace(submission, arm=arm, claimed_outcome=OutcomeKind.REJECTED,
                                                     notes="wrong_arm")
                    except subprocess.TimeoutExpired:
                        inc_reason = IncompleteReason.TIMEOUT
                    except _OutputLimitExceeded:
                        inc_reason, milestone = IncompleteReason.DRIVER_FAILED, "driver_output_limit"
                    except OSError:
                        inc_reason, milestone = IncompleteReason.DRIVER_FAILED, "driver_execution_failed"
                    except (ValueError, RecursionError):
                        milestone = "malformed_submission"
                    total_wall += time.monotonic() - started

            if submission is None:
                submission = SubmittedResult(
                    task_id=pub.task_id,
                    contract_version=binding.contract_version,
                    arm=arm,
                    claimed_outcome=(OutcomeKind.REJECTED if milestone == "malformed_submission"
                                     else OutcomeKind.INCOMPLETE),
                    subject_sha256s=binding.subject_sha256s,
                    entry_pcs=binding.entry_pcs if pub.track == Track.SUPPLIED_ENTRY else (),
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
                    milestones=(Milestone(name=milestone, wall_seconds=total_wall, work_units=0),),
                    metrics=ResourceMetrics(wall_seconds=total_wall),
                    notes=milestone,
                )
            if verifier_fn is not None:
                task_verifier: VerifierFn | None = verifier_fn
            elif checker_bin is not None:
                eff_wall = max(submission.metrics.wall_seconds, total_wall)
                eff_work = max(submission.metrics.work_units, 0)
                remaining_wall = max(0.0, pub.max_wall_seconds - eff_wall)
                remaining_work = max(0, pub.max_work_units - eff_work)
                if remaining_wall <= 0.0:
                    pinned_checker = _pin_checker_abs_path(checker_bin)
                    pinned_cmd = [str(pinned_checker if pinned_checker is not None else checker_bin), "lifted"]

                    def task_verifier(_p: tuple[Path, ...], _b: EvaluationBinding, _c: bytes) -> VerificationResult:
                        raise subprocess.TimeoutExpired(pinned_cmd, pub.max_wall_seconds)
                else:
                    task_verifier = make_standalone_verifier(
                        checker_bin,
                        expected_problem_builder=expected_problem_builder,
                        timeout_s=remaining_wall,
                        max_work_units=remaining_work,
                    )
            else:
                task_verifier = None
            rec = adjudicate_submission(
                pub, abs_pub_dir, ct.truth, submission,
                discovery_root=Path("/task"),
                arm_cache_dir=cdir,
                cache_root=abs_cache_root,
                private_paths=(abs_private_root,),
                runner_wall_seconds=total_wall,
                runner_work_units=0,
                verifier_fn=task_verifier,
                live_verifier_fn=live_verifier_fn,
                witness_replay_fn=replay,
                snapshot_parent=snap_parent,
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
