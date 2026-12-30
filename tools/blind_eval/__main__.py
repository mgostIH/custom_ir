#!/usr/bin/env python3
"""CLI driver to build the 12-family blind corpus and run the honest 10-arm evaluation."""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import shutil
import sys
from typing import Any

from .corpus import build_corpus
from .runner import ALL_ARMS, run_blind_eval


_CACHE_MARKER = ".blind_eval_cache_v1"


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
    cache_root.mkdir(parents=True, exist_ok=True)
    (cache_root / _CACHE_MARKER).write_text("blind-eval-cache-v1\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build and evaluate the R101 W7 blind stripped corpus")
    parser.add_argument("--out", type=Path, required=True, help="Output directory for corpus/caches/report")
    parser.add_argument("--custom-ir", type=Path, required=True, help="Path to frozen custom-ir release binary")
    parser.add_argument("--bootstrap-resamples", type=int, default=200)
    args = parser.parse_args(argv)

    out_root = args.out.resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    cache_root = out_root / "caches"
    _safe_reset_cache_root(cache_root)

    corpus = build_corpus(out_root / "corpus")
    report = run_blind_eval(
        corpus,
        args.custom_ir.resolve(),
        cache_root,
        arms=ALL_ARMS,
        bootstrap_resamples=args.bootstrap_resamples,
    )
    payload = _json_sanitize(
        {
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
    report_path.write_text(
        json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    failed = report.index_summary["subjects_indexed_fail"]
    status = "BLIND_EVAL_FAIL" if (report.any_release_blocker or failed > 0) else "BLIND_EVAL_OK"
    print(
        f"{status} tasks={len(corpus.tasks)} arms={len(ALL_ARMS)} "
        f"indexed_ok={report.index_summary['subjects_indexed_ok']} "
        f"indexed_fail={failed} "
        f"release_blocker={report.any_release_blocker} "
        f"manifest={corpus.manifest_sha256[:16]}"
    )
    return 1 if (report.any_release_blocker or failed > 0) else 0


if __name__ == "__main__":
    sys.exit(main())
