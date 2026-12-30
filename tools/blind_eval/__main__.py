#!/usr/bin/env python3
"""CLI driver to build the 12-family blind corpus and run the honest 10-arm evaluation."""

from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path
import shutil
import sys
import tempfile
from typing import Any

from .corpus import CONTRACT_VERSION, REPLAY_POLICY, _validate_target_path_before_create, build_corpus
from .runner import ALL_ARMS, run_blind_eval


_CACHE_MARKER = ".blind_eval_cache_v2"


def _json_sanitize(value: Any) -> Any:
    """Convert non-finite floats to RFC-8259 strings so `allow_nan=False` succeeds."""
    if isinstance(value, float):
        if math.isinf(value):
            return "inf" if value > 0 else "-inf"
        if math.isnan(value):
            return "nan"
        return value
    if isinstance(value, dict):
        return {k: _json_sanitize(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_json_sanitize(v) for v in value]
    return value


def _safe_reset_cache_root(cache_root: Path) -> None:
    if cache_root.is_symlink():
        raise RuntimeError(f"refusing symlink cache_root {cache_root}")
    if cache_root.exists():
        if not cache_root.is_dir():
            raise RuntimeError(f"refusing non-directory cache_root {cache_root}")
        marker = cache_root / _CACHE_MARKER
        if any(cache_root.iterdir()) and (marker.is_symlink() or not marker.is_file()):
            raise RuntimeError(f"refusing to wipe non-empty cache_root without {_CACHE_MARKER}")
        shutil.rmtree(cache_root)
    cache_root.mkdir(mode=0o700, parents=True, exist_ok=True)
    (cache_root / _CACHE_MARKER).write_text("blind-eval-cache-v2\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build and evaluate the W7 v2 blind stripped corpus")
    parser.add_argument("--out", type=Path, required=True, help="Output directory for corpus/caches/report")
    parser.add_argument("--custom-ir", type=Path, required=True, help="Path to frozen custom-ir release binary")
    parser.add_argument("--bootstrap-resamples", type=int, default=200)
    args = parser.parse_args(argv)

    out_root = _validate_target_path_before_create(args.out, "out")
    out_root.mkdir(mode=0o700, parents=True, exist_ok=True)
    # Re-validate after mkdir to confirm no swap occurred on creation.
    _validate_target_path_before_create(out_root, "out")
    cache_root = out_root / "caches"
    _safe_reset_cache_root(cache_root)

    corpus = build_corpus(out_root / "corpus")
    # Create an exclusive 0o700 staging parent inside the validated `out_root`;
    # `TemporaryDirectory` creates and removes only its own directory (no chmod race).
    with tempfile.TemporaryDirectory(prefix=".blind-snap-", dir=out_root) as snap_tmp:
        snap_root = Path(snap_tmp)
        report = run_blind_eval(
            corpus,
            args.custom_ir.resolve(),
            cache_root,
            arms=ALL_ARMS,
            bootstrap_resamples=args.bootstrap_resamples,
            snapshot_parent=snap_root,
        )
    payload = _json_sanitize(
        {
            "schema": "w7_report_v2",
            "contract_version": CONTRACT_VERSION,
            "replay_policy": REPLAY_POLICY,
            "corpus_tasks": len(corpus.tasks),
            "corpus_manifest_sha256": corpus.manifest_sha256,
            "any_release_blocker": report.any_release_blocker,
            "index_summary": report.index_summary,
            "index_failures": report.index_failures,
            "arm_metrics": report.arm_metrics,
            "arm_bootstrap_ci": {k: list(v) for k, v in report.arm_bootstrap_ci.items()},
            "paired": report.paired,
        }
    )
    report_path = out_root / "report.json"
    if report_path.is_symlink() or report_path.is_dir():
        raise RuntimeError(f"refusing to write through unsafe report path {report_path}")
    serialized = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"
    fd, raw_tmp = tempfile.mkstemp(prefix=".report-", suffix=".json", dir=out_root)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(serialized)
        Path(raw_tmp).replace(report_path)
    except Exception:
        Path(raw_tmp).unlink(missing_ok=True)
        raise
    failed = report.index_summary["subjects_indexed_fail"]
    rejected = report.rejected_count
    status = (
        "BLIND_EVAL_FAIL"
        if (report.any_release_blocker or failed > 0 or rejected > 0)
        else "BLIND_EVAL_OK"
    )
    print(
        f"{status} tasks={len(corpus.tasks)} arms={len(ALL_ARMS)} "
        f"indexed_ok={report.index_summary['subjects_indexed_ok']} "
        f"indexed_fail={failed} "
        f"rejected={rejected} "
        f"release_blocker={report.any_release_blocker} "
        f"manifest={corpus.manifest_sha256[:16]}"
    )
    return 1 if (report.any_release_blocker or failed > 0 or rejected > 0) else 0


if __name__ == "__main__":
    sys.exit(main())
