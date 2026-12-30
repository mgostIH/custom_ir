#!/usr/bin/env python3
"""End-to-end tests for the 12-family blind stripped-binary corpus and A-F runner."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from tools.blind_eval import FAMILIES, build_corpus, run_blind_eval
from tools.blind_eval.__main__ import main as cli_main
from tools.blind_eval.corpus import CorpusValidationError
from tools.blind_harness.schema import Arm, ExpectedOutcome, OutcomeKind, Partition


REPO_ROOT = Path(__file__).resolve().parent.parent
CUSTOM_IR_BIN = REPO_ROOT / "target" / "release" / "custom-ir"


class BlindEvalTests(unittest.TestCase):
    def test_twelve_families_four_partitions_stripped_exec_and_honest_eval(self) -> None:
        self.assertEqual(len(FAMILIES), 12)
        self.assertEqual(
            {f.partition for f in FAMILIES},
            {
                Partition.DEVELOPMENT,
                Partition.CALIBRATION,
                Partition.HIDDEN_EVALUATION,
                Partition.DISTRIBUTION_SHIFT,
            },
        )
        with tempfile.TemporaryDirectory(prefix="r101c-test-") as td:
            root = Path(td)
            corpus = build_corpus(root / "corpus")
            # 12 families x 4 (compiler, opt_level) cells x 2 polarities = 96 tasks.
            self.assertEqual(len(corpus.tasks), 96)
            pos = [t for t in corpus.tasks if t.truth.expected == ExpectedOutcome.EQUIVALENT]
            neg = [t for t in corpus.tasks if t.truth.expected == ExpectedOutcome.DIFFERENT]
            self.assertEqual(len(pos), 48)
            self.assertEqual(len(neg), 48)
            self.assertEqual({t.truth.compiler for t in corpus.tasks}, {"gcc", "clang"})
            self.assertEqual({t.truth.opt_level for t in corpus.tasks}, {"-O2", "-O3"})
            self.assertEqual({t.truth.stratum for t in corpus.tasks}, {"controlled"})
            # Ensure public_task.json uses opaque spec_name and observation_name.
            for ct in corpus.tasks:
                pj = json.loads((ct.public_dir / "public_task.json").read_text(encoding="utf-8"))
                self.assertTrue(pj["binding"]["spec_name"].startswith("spec-"))
                self.assertTrue(pj["binding"]["observation_name"].startswith("obs-"))
                self.assertNotIn("entry_pc", pj)

            self.assertTrue(CUSTOM_IR_BIN.is_file(), f"missing {CUSTOM_IR_BIN}")
            report = run_blind_eval(
                corpus,
                CUSTOM_IR_BIN,
                root / "caches",
                arms=(Arm.A, Arm.B, Arm.F),
                tasks=corpus.tasks[:16],
                bootstrap_resamples=50,
            )
            self.assertFalse(report.any_release_blocker)
            self.assertEqual(report.index_summary["subjects_indexed_fail"], 0)
            self.assertEqual(report.index_summary["subjects_indexed_ok"], 96)
            self.assertEqual(report.index_failures, [])
            for arm_key in ("A", "B", "F"):
                m = report.arm_metrics[arm_key]
                self.assertEqual(m["total_tasks"], 16)
                self.assertEqual(m["false_equivalence_count"], 0)
                self.assertEqual(m["false_discrepancy_rate"], 0.0)
                self.assertEqual(m["outcome_counts"], {OutcomeKind.INCOMPLETE.value: 16})

    def test_refuses_unmarked_nonempty_output_root(self) -> None:
        with tempfile.TemporaryDirectory(prefix="r101c-guard-") as td:
            unowned = Path(td) / "existing"
            unowned.mkdir()
            (unowned / "keep.txt").write_text("do not delete", encoding="utf-8")
            with self.assertRaises(CorpusValidationError):
                build_corpus(unowned)
            self.assertTrue((unowned / "keep.txt").is_file())

    def test_cli_emits_strict_rfc8259_json(self) -> None:
        with tempfile.TemporaryDirectory(prefix="r101c-cli-") as td:
            out = Path(td) / "run"
            rc = cli_main(["--out", str(out), "--custom-ir", str(CUSTOM_IR_BIN), "--bootstrap-resamples", "20"])
            self.assertEqual(rc, 0)
            text = (out / "report.json").read_text(encoding="utf-8")
            parsed = json.loads(
                text,
                parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"non-RFC8259 constant: {c}")),
            )
            self.assertEqual(parsed["corpus_tasks"], 96)
            self.assertEqual(parsed["index_summary"]["subjects_indexed_ok"], 1920)
            self.assertEqual(parsed["index_summary"]["subjects_indexed_fail"], 0)
            self.assertEqual(parsed["arm_metrics"]["A"]["time_median_s"], "inf")
            self.assertFalse(parsed["any_release_blocker"])


if __name__ == "__main__":
    unittest.main()
