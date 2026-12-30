"""Strict `w7_submission_v2` decoder and trusted verifier factories for blind evaluation."""

from __future__ import annotations

from collections.abc import Callable
import errno
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import selectors
import signal
import stat
import struct
import subprocess
import threading
import time
from typing import Any

from .adjudicate import VerifierFn
from .schema import (
    Arm,
    EvaluationBinding,
    IncompleteReason,
    Milestone,
    OutcomeKind,
    PrivateWitness,
    ResourceMetrics,
    SchemaError,
    SubmittedResult,
    TheoremScope,
    VerificationResult,
)


SUBMISSION_SCHEMA = "w7_submission_v2"
MAX_JSON_DEPTH = 64
DEFAULT_MAX_JSON_BYTES = 1 << 20
DEFAULT_MAX_CERT_BYTES = 128 << 20
DEFAULT_MAX_EXPECTED_BYTES = 64 << 20
DEFAULT_MAX_STDERR_BYTES = 64 << 10
ORIGINAL_IR_SCOPE_TAG = "original_ir"
MACHINE_SCOPE_TAG = "machine"

ExpectedProblemBuilder = Callable[[tuple[Path, ...], EvaluationBinding], bytes]

_ALLOWED_PROOF_ORIGINS = frozenset({"independent_checker", "live_kernel", "solver_only", "none"})
_REQUIRED_SUBMISSION_KEYS = frozenset(
    {
        "schema",
        "task_id",
        "contract_version",
        "arm",
        "claimed_outcome",
        "subject_sha256s",
        "entry_pcs",
        "domain_min_len",
        "domain_max_len",
        "observation_name",
        "observation_digest",
        "spec_name",
        "spec_digest",
        "is_total",
        "environment_policy",
        "address_guard_policy",
        "lifting_policy",
        "cache_arm_owner",
        "cache_task_id",
        "proof_origin",
    }
)
_OPTIONAL_SUBMISSION_KEYS = frozenset(
    {
        "certificate_path",
        "theorem_scope",
        "witness",
        "incomplete_reason",
        "first_failed_milestone",
        "milestones",
        "metrics",
        "accessed_paths",
        "notes",
    }
)
_ALLOWED_SUBMISSION_KEYS = _REQUIRED_SUBMISSION_KEYS | _OPTIONAL_SUBMISSION_KEYS
_WITNESS_KEYS = frozenset({"input_bytes_hex", "environment_choices", "expected_disagreement"})
_MILESTONE_KEYS = frozenset({"name", "wall_seconds", "work_units"})
_METRIC_INT_KEYS = (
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
)
_METRIC_KEYS = frozenset(("wall_seconds", *_METRIC_INT_KEYS))
_SUPPORTED_VERIFIER_SCOPES = frozenset(
    {TheoremScope.PORTABLE_MACHINE, TheoremScope.PORTABLE_ORIGINAL_IR}
)


def _require_strict_int(value: Any, label: str, *, minimum: int = 0) -> int:
    if not isinstance(value, int) or isinstance(value, bool) or value < minimum:
        raise SchemaError(f"{label} must be an int >= {minimum}, got {value!r}")
    return value


def _require_nonneg_float(value: Any, label: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise SchemaError(f"{label} must be a finite number >= 0, got {value!r}")
    try:
        out = float(value)
    except OverflowError as exc:
        raise SchemaError(f"{label} overflows float") from exc
    if not math.isfinite(out) or out < 0.0:
        raise SchemaError(f"{label} must be finite and >= 0, got {value!r}")
    return out


def _require_str(value: Any, label: str, *, reject_nul: bool = True) -> str:
    if not isinstance(value, str):
        raise SchemaError(f"{label} must be a string, got {type(value).__name__}")
    if reject_nul and "\x00" in value:
        raise SchemaError(f"{label} contains NUL byte")
    return value


def _require_enum(value: Any, enum_cls: type[Any], label: str) -> Any:
    raw = _require_str(value, label)
    try:
        return enum_cls(raw)
    except ValueError as exc:
        raise SchemaError(f"invalid {label}: {raw!r}") from exc


def _check_keys(obj: dict[str, Any], required: frozenset[str], allowed: frozenset[str], label: str) -> None:
    keys = set(obj)
    unknown = sorted(keys - allowed)
    if unknown:
        raise SchemaError(f"unknown {label} keys: {unknown}")
    missing = sorted(required - keys)
    if missing:
        raise SchemaError(f"missing required {label} keys: {missing}")


def _decode_strict_json_object(raw: bytes, *, max_json_bytes: int) -> dict[str, Any]:
    if not isinstance(raw, bytes):
        raise SchemaError("submission payload must be bytes")
    if len(raw) > max_json_bytes:
        raise SchemaError(f"submission JSON exceeds {max_json_bytes} bytes")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise SchemaError("submission JSON is not valid UTF-8") from exc

    def reject_constant(value: str) -> None:
        raise SchemaError(f"non-finite JSON constant: {value}")

    def parse_finite_float(value: str) -> float:
        number = float(value)
        if not math.isfinite(number):
            raise SchemaError(f"non-finite JSON number: {value}")
        return number

    def reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for key, val in pairs:
            if key in obj:
                raise SchemaError(f"duplicate JSON object key: {key!r}")
            obj[key] = val
        return obj

    def check_depth(value: Any, depth: int) -> None:
        if isinstance(value, (dict, list)):
            if depth >= MAX_JSON_DEPTH:
                raise SchemaError(f"JSON nesting exceeds {MAX_JSON_DEPTH} levels")
            for child in value.values() if isinstance(value, dict) else value:
                check_depth(child, depth + 1)

    try:
        payload = json.loads(
            text,
            parse_constant=reject_constant,
            parse_float=parse_finite_float,
            object_pairs_hook=reject_duplicate_keys,
        )
    except SchemaError:
        raise
    except RecursionError as exc:
        raise SchemaError("JSON nesting exceeds decoder limit") from exc
    except ValueError as exc:
        raise SchemaError(f"invalid submission JSON: {exc}") from exc
    check_depth(payload, 0)
    if not isinstance(payload, dict):
        raise SchemaError("submission JSON must be an object")
    return payload


def _read_certificate_from_cache(cache_dir: Path, raw_name: Any, *, max_cert_bytes: int) -> bytes:
    if raw_name is None:
        return b""
    name = _require_str(raw_name, "certificate_path")
    if (
        not name
        or name in {".", ".."}
        or "/" in name
        or "\\" in name
        or "\n" in name
        or "\r" in name
    ):
        raise SchemaError(f"invalid relative certificate_path: {name!r}")
    if not isinstance(cache_dir, Path):
        raise SchemaError("invalid cache_dir for certificate loading")
    try:
        cache_fd = os.open(cache_dir, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    except (OSError, ValueError) as exc:
        raise SchemaError(f"invalid cache_dir for certificate loading: {exc}") from exc
    try:
        try:
            cert_fd = os.open(
                name,
                os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK,
                dir_fd=cache_fd,
            )
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise SchemaError(f"refusing symlink certificate_path: {name!r}") from exc
            if exc.errno == errno.ENOENT:
                raise SchemaError(f"missing certificate_path in cache_dir: {name!r}") from exc
            raise SchemaError(f"failed to read regular certificate_path {name!r}: {exc}") from exc
        except ValueError as exc:
            raise SchemaError(f"invalid certificate_path {name!r}: {exc}") from exc
        try:
            st = os.fstat(cert_fd)
            if not stat.S_ISREG(st.st_mode):
                raise SchemaError(f"failed to read regular certificate_path {name!r}: not a regular file")
            if st.st_nlink != 1:
                raise SchemaError(f"refusing hardlinked certificate_path: {name!r}")
            with os.fdopen(cert_fd, "rb", closefd=False) as stream:
                raw = stream.read(max_cert_bytes + 1)
            if len(raw) > max_cert_bytes:
                raise SchemaError(f"certificate_path {name!r} exceeds {max_cert_bytes} byte limit")
            return raw
        except OSError as exc:
            raise SchemaError(f"failed to read regular certificate_path {name!r}: {exc}") from exc
        finally:
            os.close(cert_fd)
    finally:
        os.close(cache_fd)


def _decode_witness(raw: Any) -> PrivateWitness | None:
    if raw is None:
        return None
    if not isinstance(raw, dict):
        raise SchemaError("witness must be an object or null")
    _check_keys(raw, _WITNESS_KEYS, _WITNESS_KEYS, "witness")
    input_hex = _require_str(raw["input_bytes_hex"], "witness.input_bytes_hex")
    expected_disagreement = _require_str(
        raw["expected_disagreement"], "witness.expected_disagreement"
    )
    raw_choices = raw["environment_choices"]
    if not isinstance(raw_choices, list):
        raise SchemaError("witness.environment_choices must be a list of [key, value] pairs")
    choices: list[tuple[str, str]] = []
    for idx, entry in enumerate(raw_choices):
        if not isinstance(entry, list) or len(entry) != 2:
            raise SchemaError(f"witness.environment_choices[{idx}] must be a 2-element list")
        key = _require_str(entry[0], f"witness.environment_choices[{idx}][0]")
        val = _require_str(entry[1], f"witness.environment_choices[{idx}][1]")
        choices.append((key, val))
    return PrivateWitness(
        input_bytes_hex=input_hex,
        environment_choices=tuple(choices),
        expected_disagreement=expected_disagreement,
    )


def _decode_milestones(raw: Any) -> tuple[Milestone, ...]:
    if not isinstance(raw, list):
        raise SchemaError("milestones must be a list")
    out: list[Milestone] = []
    for idx, entry in enumerate(raw):
        if not isinstance(entry, dict):
            raise SchemaError(f"milestones[{idx}] must be an object")
        _check_keys(entry, _MILESTONE_KEYS, _MILESTONE_KEYS, f"milestones[{idx}]")
        out.append(
            Milestone(
                name=_require_str(entry["name"], f"milestones[{idx}].name"),
                wall_seconds=_require_nonneg_float(
                    entry["wall_seconds"], f"milestones[{idx}].wall_seconds"
                ),
                work_units=_require_strict_int(
                    entry["work_units"], f"milestones[{idx}].work_units", minimum=0
                ),
            )
        )
    return tuple(out)


def _decode_metrics(raw: Any) -> ResourceMetrics:
    if not isinstance(raw, dict):
        raise SchemaError("metrics must be an object")
    _check_keys(raw, frozenset(), _METRIC_KEYS, "metrics")
    kwargs: dict[str, Any] = {}
    if "wall_seconds" in raw:
        kwargs["wall_seconds"] = _require_nonneg_float(raw["wall_seconds"], "metrics.wall_seconds")
    for key in _METRIC_INT_KEYS:
        if key in raw:
            kwargs[key] = _require_strict_int(raw[key], f"metrics.{key}", minimum=0)
    return ResourceMetrics(**kwargs)


def _decode_str_tuple(raw: Any, label: str) -> tuple[str, ...]:
    if not isinstance(raw, list):
        raise SchemaError(f"{label} must be a list of strings")
    return tuple(_require_str(item, f"{label}[{idx}]") for idx, item in enumerate(raw))


def decode_submission(
    raw: bytes,
    *,
    cache_dir: Path,
    expected_arm: Arm,
    max_json_bytes: int = DEFAULT_MAX_JSON_BYTES,
    max_cert_bytes: int = DEFAULT_MAX_CERT_BYTES,
) -> SubmittedResult:
    """Strictly decode a `w7_submission_v2` JSON payload into `SubmittedResult`."""
    _require_strict_int(max_json_bytes, "max_json_bytes", minimum=0)
    _require_strict_int(max_cert_bytes, "max_cert_bytes", minimum=0)
    if not isinstance(expected_arm, Arm):
        raise SchemaError("expected_arm must be an Arm enum member")

    data = _decode_strict_json_object(raw, max_json_bytes=max_json_bytes)
    _check_keys(data, _REQUIRED_SUBMISSION_KEYS, _ALLOWED_SUBMISSION_KEYS, "submission")

    schema = _require_str(data["schema"], "schema")
    if schema != SUBMISSION_SCHEMA:
        raise SchemaError(f"unsupported submission schema {schema!r}; expected {SUBMISSION_SCHEMA!r}")

    arm = _require_enum(data["arm"], Arm, "arm")
    if arm != expected_arm:
        raise SchemaError(f"wrong arm {arm.value!r}; expected {expected_arm.value!r}")

    claimed_outcome = _require_enum(data["claimed_outcome"], OutcomeKind, "claimed_outcome")
    cache_arm_owner = _require_enum(data["cache_arm_owner"], Arm, "cache_arm_owner")
    proof_origin = _require_str(data["proof_origin"], "proof_origin")
    if proof_origin not in _ALLOWED_PROOF_ORIGINS:
        raise SchemaError(f"invalid proof_origin {proof_origin!r}")

    is_total = data["is_total"]
    if type(is_total) is not bool:
        raise SchemaError("is_total must be boolean")

    raw_pcs = data["entry_pcs"]
    if not isinstance(raw_pcs, list):
        raise SchemaError("entry_pcs must be a list of integers")
    entry_pcs = tuple(
        _require_strict_int(pc, f"entry_pcs[{idx}]", minimum=0) for idx, pc in enumerate(raw_pcs)
    )

    domain_min_len = _require_strict_int(data["domain_min_len"], "domain_min_len", minimum=0)
    raw_max_len = data["domain_max_len"]
    domain_max_len = (
        None
        if raw_max_len is None
        else _require_strict_int(raw_max_len, "domain_max_len", minimum=domain_min_len)
    )

    theorem_scope = (
        None
        if data.get("theorem_scope") is None
        else _require_enum(data["theorem_scope"], TheoremScope, "theorem_scope")
    )
    incomplete_reason = (
        None
        if data.get("incomplete_reason") is None
        else _require_enum(data["incomplete_reason"], IncompleteReason, "incomplete_reason")
    )
    raw_milestone = data.get("first_failed_milestone")
    first_failed_milestone = (
        None if raw_milestone is None else _require_str(raw_milestone, "first_failed_milestone")
    )
    witness = _decode_witness(data.get("witness"))
    milestones = _decode_milestones(data["milestones"]) if "milestones" in data else ()
    metrics = _decode_metrics(data["metrics"]) if "metrics" in data else ResourceMetrics()
    accessed_paths = (
        _decode_str_tuple(data["accessed_paths"], "accessed_paths")
        if "accessed_paths" in data
        else ()
    )
    notes = _require_str(data["notes"], "notes") if "notes" in data else ""

    certificate_bytes = _read_certificate_from_cache(
        cache_dir, data.get("certificate_path"), max_cert_bytes=max_cert_bytes
    )

    return SubmittedResult(
        task_id=_require_str(data["task_id"], "task_id"),
        contract_version=_require_str(data["contract_version"], "contract_version"),
        arm=arm,
        claimed_outcome=claimed_outcome,
        subject_sha256s=_decode_str_tuple(data["subject_sha256s"], "subject_sha256s"),
        entry_pcs=entry_pcs,
        domain_min_len=domain_min_len,
        domain_max_len=domain_max_len,
        observation_name=_require_str(data["observation_name"], "observation_name"),
        observation_digest=_require_str(data["observation_digest"], "observation_digest"),
        spec_name=_require_str(data["spec_name"], "spec_name"),
        spec_digest=_require_str(data["spec_digest"], "spec_digest"),
        is_total=is_total,
        environment_policy=_require_str(data["environment_policy"], "environment_policy"),
        address_guard_policy=_require_str(data["address_guard_policy"], "address_guard_policy"),
        lifting_policy=_require_str(data["lifting_policy"], "lifting_policy"),
        cache_arm_owner=cache_arm_owner,
        cache_task_id=_require_str(data["cache_task_id"], "cache_task_id"),
        proof_origin=proof_origin,
        certificate_bytes=certificate_bytes,
        theorem_scope=theorem_scope,
        witness=witness,
        incomplete_reason=incomplete_reason,
        first_failed_milestone=first_failed_milestone,
        milestones=milestones,
        metrics=metrics,
        accessed_paths=accessed_paths,
        notes=notes,
    )


def parse_framed_certificate(
    certificate_bytes: bytes,
    *,
    max_expected_bytes: int = DEFAULT_MAX_EXPECTED_BYTES,
    max_certificate_bytes: int = DEFAULT_MAX_CERT_BYTES,
) -> tuple[bytes, bytes] | str:
    """Parse `LE64(expected_len) || expected || packet`, returning `(expected, packet)` or error code."""
    _require_strict_int(max_expected_bytes, "max_expected_bytes", minimum=0)
    _require_strict_int(max_certificate_bytes, "max_certificate_bytes", minimum=0)
    if not isinstance(certificate_bytes, bytes):
        return "invalid_certificate_type"
    if not certificate_bytes:
        return "empty_certificate"
    if len(certificate_bytes) > max_certificate_bytes:
        return "certificate_too_large"
    if len(certificate_bytes) < 8:
        return "truncated_certificate_header"
    expected_len = int.from_bytes(certificate_bytes[:8], "little", signed=False)
    if expected_len == 0:
        return "empty_expected_problem"
    if expected_len > max_expected_bytes:
        return "oversize_expected_problem"
    if len(certificate_bytes) < 8 + expected_len:
        return "truncated_expected_problem"
    packet_len = len(certificate_bytes) - 8 - expected_len
    if packet_len <= 0:
        return "empty_certificate_packet"
    expected = certificate_bytes[8 : 8 + expected_len]
    packet = certificate_bytes[8 + expected_len :]
    if len(certificate_bytes) != 8 + len(expected) + len(packet):
        return "certificate_framing_mismatch"
    return (expected, packet)


def _verify_subject_snapshots(paths: tuple[Path, ...], binding: EvaluationBinding) -> str | None:
    if not isinstance(paths, (tuple, list)) or len(paths) != len(binding.subject_sha256s):
        return "subject_snapshot_count_mismatch"
    for path, expected_sha in zip(paths, binding.subject_sha256s, strict=True):
        if not isinstance(path, Path):
            return "invalid_subject_snapshot_path"
        try:
            if path.is_symlink():
                return "invalid_subject_snapshot_path"
            fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        except ValueError:
            return "invalid_subject_snapshot_path"
        except OSError:
            return "unreadable_subject_snapshot"
        try:
            with os.fdopen(fd, "rb") as stream:
                st = os.fstat(fd)
                if not stat.S_ISREG(st.st_mode):
                    return "non_regular_subject_snapshot"
                if st.st_uid != os.geteuid():
                    return "unowned_subject_snapshot"
                if st.st_nlink != 1:
                    return "hardlinked_subject_snapshot"
                if stat.S_IMODE(st.st_mode) != 0o400:
                    return "mutable_subject_snapshot"
                digest = hashlib.sha256()
                while chunk := stream.read(65536):
                    digest.update(chunk)
        except OSError:
            return "unreadable_subject_snapshot"
        if not hmac.compare_digest(digest.hexdigest(), expected_sha):
            return "subject_snapshot_hash_mismatch"
    return None


def _sanitize_stderr(stderr: bytes | None, *, limit: int = 200) -> str:
    if not stderr:
        return ""
    text = stderr[:limit].decode("utf-8", errors="replace")
    return " ".join(text.split())


def _kill_process_group(proc: subprocess.Popen[bytes]) -> None:
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    except OSError:
        proc.kill()


def _run_checker_bounded(
    checker_abs: Path,
    framed: bytes,
    *,
    timeout_s: float,
    max_stderr_bytes: int,
    deadline: float | None = None,
) -> tuple[int, bytes, bool, BaseException | None]:
    """Run `[checker_abs, 'lifted']` with bounded stderr, clean env, and process-group kill."""
    cmd = [str(checker_abs), "lifted"]
    eff_deadline = time.monotonic() + timeout_s if deadline is None else deadline
    if eff_deadline - time.monotonic() <= 0:
        raise subprocess.TimeoutExpired(cmd, timeout_s)
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        bufsize=0,
        env={"PATH": os.defpath},
        shell=False,
        start_new_session=True,
    )
    write_err: list[BaseException] = []

    def _write_stdin() -> None:
        pipe = proc.stdin
        if pipe is None:
            return
        try:
            view = memoryview(framed)
            offset = 0
            while offset < len(view):
                written = pipe.write(view[offset : offset + 65536])
                if not written:
                    break
                offset += written
        except BrokenPipeError:
            pass
        except OSError as exc:
            write_err.append(exc)
        finally:
            try:
                pipe.close()
            except OSError:
                pass

    writer = threading.Thread(target=_write_stdin, daemon=True)
    stderr = bytearray()
    stderr_exceeded = False
    try:
        writer.start()
        assert proc.stderr is not None
        with selectors.DefaultSelector() as reader:
            reader.register(proc.stderr, selectors.EVENT_READ)
            while reader.get_map():
                remaining = eff_deadline - time.monotonic()
                if remaining <= 0 or not (ready := reader.select(remaining)):
                    raise subprocess.TimeoutExpired(cmd, timeout_s)
                for key, _ in ready:
                    room = max_stderr_bytes - len(stderr)
                    chunk = os.read(key.fd, min(65536, room + 1))
                    if not chunk:
                        reader.unregister(key.fd)
                    elif len(chunk) > room:
                        stderr_exceeded = True
                        _kill_process_group(proc)
                        reader.unregister(key.fd)
                    else:
                        stderr.extend(chunk)
        if not stderr_exceeded:
            if eff_deadline - time.monotonic() <= 0:
                raise subprocess.TimeoutExpired(cmd, timeout_s)
            # Wait until `proc` has exited WITHOUT reaping so its PGID cannot be
            # reused before we kill any surviving same-group grandchildren.
            sleep_s = 0.001
            while os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG) is None:
                remaining = eff_deadline - time.monotonic()
                if remaining <= 0:
                    raise subprocess.TimeoutExpired(cmd, timeout_s)
                time.sleep(min(sleep_s, remaining))
                sleep_s = min(sleep_s * 2, 0.01)
            if eff_deadline - time.monotonic() <= 0:
                raise subprocess.TimeoutExpired(cmd, timeout_s)
        _kill_process_group(proc)
        code = proc.wait()
    finally:
        if proc.returncode is None:
            _kill_process_group(proc)
            proc.wait()
        if proc.stdin is not None and not writer.is_alive():
            try:
                proc.stdin.close()
            except OSError:
                pass
        if proc.stderr is not None:
            try:
                proc.stderr.close()
            except OSError:
                pass
        if writer.is_alive():
            writer.join(timeout=1.0)
    return (code, bytes(stderr), stderr_exceeded, write_err[0] if write_err else None)


def _pin_checker_abs_path(checker_bin: Path) -> Path | None:
    try:
        decoded = os.fsdecode(checker_bin)
        abs_path = Path(decoded).absolute()
        abs_str = os.fspath(abs_path)
    except (TypeError, ValueError, OSError):
        return None
    if "\x00" in abs_str or not abs_path.is_absolute():
        return None
    return abs_path


def make_standalone_verifier(
    checker_bin: Path,
    *,
    expected_problem_builder: ExpectedProblemBuilder | None = None,
    expected_scope: TheoremScope = TheoremScope.PORTABLE_MACHINE,
    timeout_s: float = 30.0,
    max_expected_bytes: int = DEFAULT_MAX_EXPECTED_BYTES,
    max_certificate_bytes: int = DEFAULT_MAX_CERT_BYTES,
    max_stderr_bytes: int = DEFAULT_MAX_STDERR_BYTES,
    max_work_units: int | None = None,
) -> VerifierFn:
    """Build a fail-closed standalone checker verifier invoking `<checker_bin> lifted`.

    Never trusts prover-supplied `ExpectedProblem` bytes: `expected_problem_builder`
    must recompute the exact expected problem from immutable `0o400` subject snapshots
    and `EvaluationBinding`, and byte-equal `expected` is required before invoking the
    checker. `TheoremScope.PORTABLE_ORIGINAL_IR` is accepted only when explicitly
    requested alongside a builder tagged `scope_tag == "original_ir"`.
    `subprocess.TimeoutExpired` propagates so `adjudicate_submission` records
    `INCOMPLETE/TIMEOUT` instead of `REJECTED`.
    """
    if expected_scope not in _SUPPORTED_VERIFIER_SCOPES:
        raise SchemaError(f"unsupported standalone verifier scope: {expected_scope!r}")
    _require_strict_int(max_expected_bytes, "max_expected_bytes", minimum=0)
    _require_strict_int(max_certificate_bytes, "max_certificate_bytes", minimum=0)
    _require_strict_int(max_stderr_bytes, "max_stderr_bytes", minimum=0)
    if max_work_units is not None:
        _require_strict_int(max_work_units, "max_work_units", minimum=0)
    timeout_val = _require_nonneg_float(timeout_s, "timeout_s")
    if timeout_val <= 0.0:
        raise SchemaError("timeout_s must be strictly positive")
    checker_abs = _pin_checker_abs_path(checker_bin)

    def verify(
        paths: tuple[Path, ...],
        binding: EvaluationBinding,
        certificate_bytes: bytes,
    ) -> VerificationResult:
        deadline = time.monotonic() + timeout_val
        work = max(1, len(certificate_bytes)) if isinstance(certificate_bytes, bytes) else 1
        parsed = parse_framed_certificate(
            certificate_bytes,
            max_expected_bytes=max_expected_bytes,
            max_certificate_bytes=max_certificate_bytes,
        )
        if isinstance(parsed, str):
            return VerificationResult(False, None, parsed, work)
        expected, packet = parsed
        if max_work_units is not None and work > max_work_units:
            return VerificationResult(False, None, "checker_work_budget_exceeded", work)

        if expected_problem_builder is None:
            return VerificationResult(False, None, "missing_trusted_expected_builder", work)
        builder_tag = getattr(expected_problem_builder, "scope_tag", None)
        if expected_scope == TheoremScope.PORTABLE_ORIGINAL_IR and builder_tag != ORIGINAL_IR_SCOPE_TAG:
            return VerificationResult(False, None, "original_ir_builder_untagged", work)
        if expected_scope == TheoremScope.PORTABLE_MACHINE and builder_tag not in (None, MACHINE_SCOPE_TAG):
            return VerificationResult(False, None, "builder_scope_tag_mismatch", work)

        snap_err = _verify_subject_snapshots(paths, binding)
        if snap_err is not None:
            return VerificationResult(False, None, snap_err, work)

        if checker_abs is None:
            return VerificationResult(False, None, "checker_bin_unavailable", work)
        try:
            st = os.stat(checker_abs)
        except OSError:
            return VerificationResult(False, None, "checker_bin_unavailable", work)
        if not stat.S_ISREG(st.st_mode) or not os.access(checker_abs, os.X_OK):
            return VerificationResult(False, None, "checker_bin_unavailable", work)

        try:
            built_expected = expected_problem_builder(paths, binding)
        except (TimeoutError, subprocess.TimeoutExpired):
            raise
        except Exception as exc:
            return VerificationResult(False, None, f"expected_builder_failed:{type(exc).__name__}", work)

        if not isinstance(built_expected, bytes) or not built_expected:
            return VerificationResult(False, None, "invalid_built_expected", work)
        if len(built_expected) > max_expected_bytes:
            return VerificationResult(False, None, "oversize_built_expected", work)
        if not hmac.compare_digest(expected, built_expected):
            return VerificationResult(False, None, "expected_problem_mismatch", work)

        framed = struct.pack("<Q", len(built_expected)) + built_expected + packet
        if deadline - time.monotonic() <= 0.0:
            raise subprocess.TimeoutExpired([str(checker_abs), "lifted"], timeout_val)
        try:
            returncode, stderr, stderr_exceeded, stdin_err = _run_checker_bounded(
                checker_abs,
                framed,
                timeout_s=timeout_val,
                max_stderr_bytes=max_stderr_bytes,
                deadline=deadline,
            )
        except subprocess.TimeoutExpired:
            raise
        except OSError as exc:
            return VerificationResult(False, None, f"checker_exec_failed:{type(exc).__name__}", work)

        if stderr_exceeded:
            return VerificationResult(False, None, "checker_stderr_limit_exceeded", work)
        if returncode != 0:
            err = _sanitize_stderr(stderr)
            detail = f"checker_exit_{returncode}" + (f":{err}" if err else "")
            return VerificationResult(False, None, detail, work)
        if stdin_err is not None:
            return VerificationResult(False, None, f"checker_stdin_failed:{type(stdin_err).__name__}", work)
        return VerificationResult(True, expected_scope, "standalone_checker_ok", work)

    return verify


def make_live_verifier(live_check_fn: VerifierFn | None = None) -> VerifierFn:
    """Build a fail-closed live-kernel verifier enforcing immutable subject snapshots."""

    def verify_live(
        paths: tuple[Path, ...],
        binding: EvaluationBinding,
        certificate_bytes: bytes,
    ) -> VerificationResult:
        work = max(1, len(certificate_bytes)) if isinstance(certificate_bytes, bytes) else 1
        if live_check_fn is None:
            return VerificationResult(False, None, "live_verifier_unconfigured", work)
        if not isinstance(certificate_bytes, bytes) or not certificate_bytes:
            return VerificationResult(False, None, "empty_live_evidence", work)
        snap_err = _verify_subject_snapshots(paths, binding)
        if snap_err is not None:
            return VerificationResult(False, None, snap_err, work)
        result = live_check_fn(paths, binding, certificate_bytes)
        if not isinstance(result, VerificationResult):
            return VerificationResult(False, None, "invalid_live_verifier_result", work)
        return VerificationResult(
            verified=result.verified,
            scope=result.scope,
            detail=result.detail,
            work_units=max(1, result.work_units),
        )

    return verify_live
