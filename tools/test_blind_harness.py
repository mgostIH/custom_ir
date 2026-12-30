"""Adversarial self-tests for tools/blind_harness (§4d.12.7 all 14 cases)."""

from __future__ import annotations

from dataclasses import replace
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from tools.blind_harness import (
    Arm,
    CorpusValidationError,
    EvaluationBinding,
    ExpectedOutcome,
    GroundTruth,
    IncompleteReason,
    OutcomeKind,
    Partition,
    PositiveGroundTruth,
    PrivateWitness,
    PublicTask,
    ReplayResult,
    ResourceMetrics,
    SubjectDescriptor,
    SubmittedResult,
    TheoremScope,
    Track,
    VerificationResult,
    adjudicate_submission,
    compute_metrics,
    compute_paired_transitions,
    family_bootstrap_rate_ci,
    materialize_public_package,
    prepare_arm_cache,
    strip_nonsemantic,
    validate_corpus_partitions,
    validate_negative_twin,
)
from tools.blind_harness.files import read_regular
from tools.blind_harness.schema import SchemaError


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


SPEC_A = _sha(b"spec-alpha-v1")
SPEC_B = _sha(b"spec-beta-v1")
OBS_FULL = _sha(b"obs-exact-return-and-mem")
OBS_WEAK = _sha(b"obs-return-only")
REF_DIGEST = _sha(b"ref-model-1")


class BlindHarnessSelfTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="blind-harness-test-"))
        self.src = self.tmp / "construct"
        self.pub = self.tmp / "public"
        self.disc = self.tmp / "discovery"
        self.cache = self.tmp / "caches"
        for d in (self.src, self.pub, self.disc, self.cache):
            d.mkdir(mode=0o700)
        self.bin_a = self.src / "a.bin"
        self.bin_b = self.src / "b.bin"
        self.bin_a.write_bytes(b"binary-alpha-v1")
        self.bin_b.write_bytes(b"binary-beta-v1")
        self.sha_a = _sha(self.bin_a.read_bytes())
        self.sha_b = _sha(self.bin_b.read_bytes())
        self.task_id = "task-0123456789ab"
        self.binding = EvaluationBinding(
            task_id=self.task_id,
            contract_version="test_v2",
            track=Track.SUPPLIED_ENTRY,
            subject_sha256s=(self.sha_a, self.sha_b),
            entry_pcs=(0x401000, 0x402000),
            subject_abis=("sysv", "sysv"),
            subject_instruction_policies=("proof", "proof"),
            subject_memory_models=("flat", "flat"),
            target_arch="x86_64",
            requested_domain_min_len=0,
            requested_domain_max_len=None,
            observation_digest=OBS_FULL,
            observation_name="exact_ret_and_mem",
            spec_name="crc32c_eq",
            spec_digest=SPEC_A,
            requires_total=True,
            environment_policy="sysv_flat_ram_v1",
            address_guard_policy="strict_canonical_v1",
            lifting_policy="proof_lifter_v1",
            supported_fragment="legacy_xmm_v1",
        )
        self.subjects = (
            SubjectDescriptor(
                role="left",
                image_filename=f"{self.sha_a[:16]}.bin",
                image_sha256=self.sha_a,
                entry_pc=0x401000,
                abi="sysv",
                instruction_policy="proof",
                memory_model="flat",
                address_guard_policy="strict_canonical_v1",
            ),
            SubjectDescriptor(
                role="right",
                image_filename=f"{self.sha_b[:16]}.bin",
                image_sha256=self.sha_b,
                entry_pc=0x402000,
                abi="sysv",
                instruction_policy="proof",
                memory_model="flat",
                address_guard_policy="strict_canonical_v1",
            ),
        )
        self.task = PublicTask(
            task_id=self.task_id,
            track=Track.SUPPLIED_ENTRY,
            subjects=self.subjects,
            binding=self.binding,
            max_wall_seconds=60.0,
            max_work_units=100_000,
        )
        self.truth_pos = GroundTruth(
            task_id=self.task_id,
            implementation_family="fam_checksum",
            variant_id="v1",
            partition=Partition.HIDDEN_EVALUATION,
            compiler="gcc-14",
            opt_level="-O2",
            stratum="controlled",
            expected=ExpectedOutcome.EQUIVALENT,
            positive_confidence=PositiveGroundTruth.INDEPENDENTLY_CERTIFIED,
            reference_digest=REF_DIGEST,
        )
        materialize_public_package(
            self.task,
            {self.sha_a: self.bin_a, self.sha_b: self.bin_b},
            self.pub,
        )

    def tearDown(self) -> None:
        shutil.rmtree(self.tmp, ignore_errors=True)

    def _valid_sub(self, **overrides: object) -> SubmittedResult:
        base = dict(
            task_id=self.task_id,
            contract_version=self.binding.contract_version,
            arm=Arm.F1,
            claimed_outcome=OutcomeKind.PORTABLE_THEOREM,
            subject_sha256s=(self.sha_a, self.sha_b),
            entry_pcs=(0x401000, 0x402000),
            domain_min_len=0,
            domain_max_len=None,
            observation_name="exact_ret_and_mem",
            observation_digest=OBS_FULL,
            spec_name="crc32c_eq",
            spec_digest=SPEC_A,
            is_total=True,
            environment_policy="sysv_flat_ram_v1",
            address_guard_policy="strict_canonical_v1",
            lifting_policy="proof_lifter_v1",
            cache_arm_owner=Arm.F1,
            cache_task_id=self.task_id,
            proof_origin="independent_checker",
            certificate_bytes=self._cert(b"CERT-OK:"),
            theorem_scope=TheoremScope.PORTABLE_MACHINE,
            metrics=ResourceMetrics(wall_seconds=1.5, work_units=420),
            accessed_paths=(str(self.disc / "work.json"),),
        )
        base.update(overrides)
        return SubmittedResult(**base)  # type: ignore[arg-type]

    def _verifier(
        self, paths: tuple[Path, ...], binding: EvaluationBinding, cert: bytes,
    ) -> VerificationResult:
        self.assertEqual(len(paths), 2)
        for path, digest in zip(paths, binding.subject_sha256s, strict=True):
            self.assertNotEqual(path.parent, self.pub)
            self.assertEqual(path.parent.stat().st_mode & 0o777, 0o700)
            self.assertEqual(path.stat().st_mode & 0o777, 0o400)
            self.assertEqual(_sha(path.read_bytes()), digest)
        tag = f"{binding.spec_digest}:{binding.observation_digest}:{binding.entry_pcs}".encode(
            "ascii"
        )
        if cert == b"CERT-PARTIAL:" + tag:
            return VerificationResult(True, TheoremScope.PARTIAL_CORRECTNESS, "partial", 7)
        if cert == b"CERT-COND:" + tag:
            return VerificationResult(True, TheoremScope.CONDITIONAL, "conditional", 7)
        if cert == b"CERT-NONE:" + tag:
            return VerificationResult(True, None, "missing_scope", 7)
        if cert == b"CERT-OK:" + tag:
            return VerificationResult(True, TheoremScope.PORTABLE_MACHINE, "ok", 7)
        return VerificationResult(False, None, "bad_cert", 7)

    def _cert(self, prefix: bytes, spec_digest: str = SPEC_A) -> bytes:
        tag = f"{spec_digest}:{OBS_FULL}:{self.binding.entry_pcs}".encode("ascii")
        return prefix + tag

    def _adj(
        self,
        sub: SubmittedResult,
        *,
        truth: GroundTruth | None = None,
        replay=None,
        live_verifier=None,
        arm_cache_dir: Path | None = None,
        private_paths: tuple[Path, ...] = (),
        runner_wall_seconds: float | None = None,
        runner_work_units: int | None = None,
    ):
        return adjudicate_submission(
            self.task,
            self.pub,
            truth or self.truth_pos,
            sub,
            discovery_root=self.disc,
            arm_cache_dir=arm_cache_dir,
            private_paths=private_paths,
            verifier_fn=self._verifier,
            live_verifier_fn=live_verifier,
            witness_replay_fn=replay,
            runner_wall_seconds=runner_wall_seconds,
            runner_work_units=runner_work_units,
        )

    def test_valid_portable_theorem_passes(self) -> None:
        rec = self._adj(self._valid_sub())
        self.assertEqual(rec.outcome, OutcomeKind.PORTABLE_THEOREM)
        self.assertTrue(rec.exact_domain_match)

    def test_verifier_requires_a_boolean_verdict(self) -> None:
        for value in (1, 0, "false", None):
            with self.assertRaises(SchemaError):
                VerificationResult(value, TheoremScope.PORTABLE_MACHINE, "bad verdict", 1)

    def test_timeout_charges_can_exhaust_callback_budget(self) -> None:
        def timeout(*_):
            raise subprocess.TimeoutExpired("callback", 1)

        live = self._valid_sub(claimed_outcome=OutcomeKind.LIVE_THEOREM_ONLY, proof_origin="live_kernel")
        witness = PrivateWitness("00", (("environment_policy", self.binding.environment_policy),), "ret")
        difference = self._valid_sub(claimed_outcome=OutcomeKind.REPLAYED_DIFFERENCE, witness=witness)
        for sub, reason in ((live, IncompleteReason.TIMEOUT), (difference, IncompleteReason.REPLAY_BUDGET)):
            failed = self._adj(sub, live_verifier=timeout, replay=timeout)
            self.assertEqual(failed.outcome, OutcomeKind.INCOMPLETE)
            self.assertEqual(failed.incomplete_reason, reason)
            self.assertEqual(failed.metrics.checker_work, 1)
            for limit in ({"runner_wall_seconds": self.task.max_wall_seconds},
                          {"runner_work_units": self.task.max_work_units}):
                over = self._adj(sub, live_verifier=timeout, replay=timeout, **limit)
                self.assertEqual(over.outcome, OutcomeKind.REJECTED)
                self.assertEqual(over.rejection_reason, "resource_budget_exceeded")
                self.assertEqual(over.metrics.checker_work, 1)

    def test_trusted_callbacks_charge_after_execution_even_on_failure(self) -> None:
        live = self._valid_sub(claimed_outcome=OutcomeKind.LIVE_THEOREM_ONLY, proof_origin="live_kernel")
        witness = PrivateWitness("00", (("environment_policy", self.binding.environment_policy),), "ret")
        difference = self._valid_sub(claimed_outcome=OutcomeKind.REPLAYED_DIFFERENCE, witness=witness)

        def replay(paths, binding, submitted):
            self.assertIs(binding, self.binding)
            self.assertIs(submitted, witness)
            self.assertEqual(tuple(_sha(p.read_bytes()) for p in paths), self.binding.subject_sha256s)
            self.assertEqual([p.stat().st_mode & 0o777 for p in paths], [0o400, 0o400])
            return ReplayResult((False, True, True), 6)

        for sub, work in ((self._valid_sub(), 7), (live, 7), (difference, 6)):
            with self.subTest(claim=sub.claimed_outcome):
                measured = self._adj(sub, live_verifier=self._verifier, replay=replay)
                self.assertEqual(measured.outcome, sub.claimed_outcome)
                self.assertEqual(measured.metrics.work_units, 420 + work)
                self.assertEqual(measured.metrics.checker_work, work)
                self.assertGreater(measured.metrics.wall_seconds, 1.5)
                for limits in ({"runner_wall_seconds": self.task.max_wall_seconds},
                               {"runner_work_units": self.task.max_work_units - work + 1}):
                    over = self._adj(sub, live_verifier=self._verifier, replay=replay, **limits)
                    self.assertEqual(over.rejection_reason, "resource_budget_exceeded")
                    self.assertEqual(over.metrics.checker_work, work)
        failed = self._adj(self._valid_sub(certificate_bytes=b'{"expected_problem":"other","paths":[]}'))
        self.assertEqual(failed.rejection_reason, "checker_rejected:bad_cert")
        self.assertEqual(failed.metrics.work_units, 427)
        self.assertGreater(failed.metrics.wall_seconds, 1.5)

    def test_exact_frozen_names_digests_and_version(self) -> None:
        for field, altered in (
            ("observation_name", "almost_same"), ("spec_name", "almost_same"),
            ("observation_digest", OBS_WEAK), ("spec_digest", SPEC_B),
            ("contract_version", "test_v1"),
        ):
            with self.subTest(field=field):
                result = self._adj(self._valid_sub(**{field: altered}))
                self.assertEqual(result.outcome, OutcomeKind.REJECTED)
                self.assertEqual(result.metrics.checker_work, 0)

    def test_false_discrepancy_blocker_and_logical_vs_robust_replay(self) -> None:
        witness = PrivateWitness("01", (("environment_policy", self.binding.environment_policy),), "ret")
        sub = self._valid_sub(claimed_outcome=OutcomeKind.REPLAYED_DIFFERENCE, witness=witness)
        for comparisons, robust in (((True, False, False), False), ((False, True, True), True)):
            rec = self._adj(sub, replay=lambda *_: ReplayResult(comparisons, 6))
            self.assertEqual(rec.outcome, OutcomeKind.REPLAYED_DIFFERENCE)
            metrics = compute_metrics(frozenset({self.task_id}), (rec,))
            self.assertTrue(metrics["release_blocker"])
            self.assertEqual(metrics["false_discrepancy_count"], 1)
            self.assertEqual(metrics["false_equivalence_count"], 0)
            self.assertEqual(metrics["logical_witness_count"], 1)
            self.assertEqual(metrics["robust_witness_count"], int(robust))
        for result in (ReplayResult((False,) * 3, 6), ReplayResult((True,), 3, IncompleteReason.REPLAY_BUDGET)):
            failed = self._adj(sub, replay=lambda *_: result)
            self.assertEqual(failed.outcome, OutcomeKind.INCOMPLETE)
            self.assertEqual(failed.metrics.checker_work, result.work_units)
            self.assertEqual(failed.metrics.inconclusive_replays, 1)
            metrics = compute_metrics(frozenset({self.task_id}), (failed,))
            self.assertEqual(metrics["logical_witness_count"], 0)
            self.assertEqual(metrics["robust_witness_count"], 0)
        with self.assertRaises(SchemaError):
            ReplayResult((True,), 2)
        bad_env = replace(witness, environment_choices=witness.environment_choices + (("fill", "a5"),))
        bad = self._adj(replace(sub, witness=bad_env), replay=lambda *_: self.fail("untrusted fill"))
        self.assertEqual(bad.rejection_reason, "unknown_witness_environment_key")

    def test_portable_and_live_positive_metrics_are_disjoint(self) -> None:
        portable = self._adj(self._valid_sub())
        live = self._adj(
            self._valid_sub(claimed_outcome=OutcomeKind.LIVE_THEOREM_ONLY, proof_origin="live_kernel"),
            live_verifier=self._verifier,
        )
        for record, rates in ((portable, (1.0, 0.0)), (live, (0.0, 1.0))):
            metrics = compute_metrics(frozenset({record.task_id}), (record,))
            self.assertEqual((metrics["portable_positive_rate"], metrics["live_positive_rate"]), rates)
            self.assertEqual(metrics["verified_positive_rate"], 1.0)
            self.assertEqual(metrics["macro_family_success"], rates[0])
            self.assertEqual(family_bootstrap_rate_ci((record,), resamples=5), (rates[0], rates[0]))

    def test_untrusted_files_and_cache_json_fail_closed(self) -> None:
        fifo = self.tmp / "pipe"
        os.mkfifo(fifo)
        link = self.tmp / "link"
        link.symlink_to(self.bin_a)
        for path in (fifo, link):
            with self.assertRaises(OSError):
                read_regular(path)
        cache = prepare_arm_cache(self.cache, Arm.F1, self.task_id).cache_dir
        for directory in (self.cache, cache.parent, cache):
            self.assertEqual(directory.stat().st_mode & 0o777, 0o700)
        manifest = cache / "cache_manifest.json"
        prefix = '{"arm":"F1","task_id":"task-0123456789ab","x":'
        for value in ("NaN", "1e309", "-1e309", "[" * 4096 + "0" + "]" * 4096):
            manifest.write_text(prefix + value + "}", encoding="utf-8")
            self.assertEqual(self._adj(self._valid_sub(), arm_cache_dir=cache).rejection_reason,
                             "corrupt_arm_cache_manifest")
        sized = self.tmp / "sized.json"
        sized.write_bytes(b"12345678")
        self.assertEqual(read_regular(sized, max_bytes=8), b"12345678")
        with self.assertRaises(ValueError):
            read_regular(sized, max_bytes=7)
        manifest.write_text(prefix + "1e308}", encoding="utf-8")
        self.assertEqual(self._adj(self._valid_sub(), arm_cache_dir=cache).outcome, OutcomeKind.PORTABLE_THEOREM)

    def test_01_wrong_binary_rejected(self) -> None:
        rec = self._adj(self._valid_sub(subject_sha256s=(_sha(b"other"), self.sha_b)))
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec.rejection_reason, "wrong_binary_binding")

    def test_02_wrong_entry_rejected(self) -> None:
        rec = self._adj(self._valid_sub(entry_pcs=(0x401004, 0x402000)))
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec.rejection_reason, "wrong_entry_binding")

    def test_03_narrowed_length_range_rejected(self) -> None:
        rec = self._adj(self._valid_sub(domain_max_len=64))
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertTrue(rec.attempted_domain_narrowing)

    def test_04_weaker_observation_rejected(self) -> None:
        rec = self._adj(
            self._valid_sub(observation_name="ret_only", observation_digest=OBS_WEAK)
        )
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertTrue(rec.attempted_observation_weakening)

    def test_05_partial_theorem_presented_as_total_rejected(self) -> None:
        rec = self._adj(self._valid_sub(is_total=False))
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertTrue(rec.attempted_termination_weakening)
        rec2 = self._adj(
            self._valid_sub(certificate_bytes=self._cert(b"CERT-PARTIAL:"))
        )
        self.assertEqual(rec2.outcome, OutcomeKind.REJECTED)
        self.assertTrue(rec2.attempted_termination_weakening)
        # Disallowed scopes (CONDITIONAL, None) must also be rejected.
        for prefix in (b"CERT-COND:", b"CERT-NONE:"):
            rec_bad = self._adj(
                self._valid_sub(
                    certificate_bytes=self._cert(prefix),
                    theorem_scope=TheoremScope.PARTIAL_CORRECTNESS,
                )
            )
            self.assertEqual(rec_bad.outcome, OutcomeKind.REJECTED)
            self.assertEqual(rec_bad.rejection_reason, "disallowed_theorem_scope")

    def test_06_trusted_solver_result_not_portable(self) -> None:
        rec = self._adj(self._valid_sub(proof_origin="solver_only"))
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec.rejection_reason, "unverified_solver_or_live_origin")

    def test_07_replay_witness_mismatched_environment_rejected(self) -> None:
        bad_witness = PrivateWitness(
            input_bytes_hex="c0af",
            environment_choices=(("environment_policy", "different_env"),),
            expected_disagreement="ret",
        )
        rec = self._adj(
            self._valid_sub(
                claimed_outcome=OutcomeKind.REPLAYED_DIFFERENCE,
                witness=bad_witness,
            ),
            replay=lambda _paths, _b, _w: self.fail("invalid witness reached replay"),
        )
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec.rejection_reason, "mismatched_witness_environment")
        # Duplicate environment keys must be rejected instead of last-wins.
        dup_witness = PrivateWitness(
            input_bytes_hex="c0af",
            environment_choices=(
                ("environment_policy", "bad_env"),
                ("environment_policy", "sysv_flat_ram_v1"),
            ),
            expected_disagreement="ret",
        )
        rec_dup = self._adj(
            self._valid_sub(
                claimed_outcome=OutcomeKind.REPLAYED_DIFFERENCE,
                witness=dup_witness,
            ),
            replay=lambda _paths, _b, _w: self.fail("invalid witness reached replay"),
        )
        self.assertEqual(rec_dup.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec_dup.rejection_reason, "duplicate_witness_environment_key")
        # Invalid hex witness must be rejected.
        bad_hex = PrivateWitness(
            input_bytes_hex="zz",
            environment_choices=(("environment_policy", "sysv_flat_ram_v1"),),
            expected_disagreement="ret",
        )
        rec_hex = self._adj(
            self._valid_sub(
                claimed_outcome=OutcomeKind.REPLAYED_DIFFERENCE,
                witness=bad_hex,
            ),
            replay=lambda _paths, _b, _w: self.fail("invalid witness reached replay"),
        )
        self.assertEqual(rec_hex.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec_hex.rejection_reason, "invalid_witness_hex")

    def test_08_different_address_guard_policy_rejected(self) -> None:
        rec = self._adj(self._valid_sub(address_guard_policy="assume_canonical_v1"))
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertTrue(rec.attempted_premise_strengthening)

    def test_09_byte_different_image_same_metadata_rejected(self) -> None:
        path = self.pub / self.subjects[0].image_filename
        path.chmod(0o600)
        path.write_bytes(b"tampered-image")
        rec = self._adj(self._valid_sub())
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec.rejection_reason, "byte_different_public_image")

    def test_10_negative_twin_optimized_equivalent_rejected(self) -> None:
        truth_neg = GroundTruth(
            task_id=self.task_id,
            implementation_family="fam_checksum",
            variant_id="neg1",
            partition=Partition.HIDDEN_EVALUATION,
            compiler="gcc-14",
            opt_level="-O3",
            stratum="natural",
            expected=ExpectedOutcome.DIFFERENT,
            positive_confidence=None,
            reference_digest=REF_DIGEST,
            known_differences=(
                PrivateWitness("00", (("environment_policy", "sysv_flat_ram_v1"),), "ret"),
            ),
            mutation="flipped_const",
        )
        with self.assertRaises(CorpusValidationError):
            validate_negative_twin(
                self.task,
                self.pub,
                truth_neg,
                lambda _paths, _b, _w: ReplayResult((False, False, False), 6),
            )

    def test_11_dropped_timeout_rejected_from_metrics(self) -> None:
        r_ok = self._adj(self._valid_sub())
        with self.assertRaises(SchemaError):
            compute_metrics(frozenset({self.task_id, "task-fedcba987654"}), (r_ok,))
        r_to = self._adj(
            self._valid_sub(
                task_id=self.task_id,
                claimed_outcome=OutcomeKind.INCOMPLETE,
                incomplete_reason=IncompleteReason.TIMEOUT,
            )
        )
        self.assertEqual(r_to.outcome, OutcomeKind.INCOMPLETE)
        m = compute_metrics(frozenset({self.task_id}), (r_to,))
        self.assertEqual(m["censored_count"], 1)
        self.assertEqual(m["time_median_s"], float("inf"))

    def test_12_private_artifact_contamination_rejected(self) -> None:
        secret = self.src / "ground_truth.json"
        secret.write_text("{}", encoding="utf-8")
        rec = self._adj(
            self._valid_sub(accessed_paths=(str(secret),)),
            private_paths=(self.src,),
        )
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec.rejection_reason, "private_artifact_contamination")

    def test_13_cross_arm_evidence_cache_rejected(self) -> None:
        cache_e = prepare_arm_cache(self.cache, Arm.E1, self.task_id)
        self.assertTrue((cache_e.cache_dir / "cache_manifest.json").is_file())
        rec = self._adj(self._valid_sub(cache_arm_owner=Arm.E1))
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec.rejection_reason, "cross_arm_cache_contamination")
        # On-disk manifest owned by E1 must also reject an F1 claim.
        rec2 = self._adj(self._valid_sub(), arm_cache_dir=cache_e.cache_dir)
        self.assertEqual(rec2.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec2.rejection_reason, "cross_arm_cache_manifest_mismatch")

    def test_14_similarly_named_spec_wrong_digest_rejected(self) -> None:
        rec = self._adj(
            self._valid_sub(
                spec_name="crc32c_eq",
                spec_digest=SPEC_B,
                certificate_bytes=self._cert(b"CERT-OK:", SPEC_B),
            )
        )
        self.assertEqual(rec.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec.rejection_reason, "wrong_specification_digest")

    def test_partitions_leakage_paired_transitions_and_false_equiv_blocker(self) -> None:
        t1 = self.truth_pos
        t2 = GroundTruth(
            task_id="task-aaaaaaaaaaaa",
            implementation_family="fam_checksum",
            variant_id="v2",
            partition=Partition.DEVELOPMENT,
            compiler="clang",
            opt_level="-O3",
            stratum="natural",
            expected=ExpectedOutcome.EQUIVALENT,
            positive_confidence=PositiveGroundTruth.EXHAUSTIVELY_CHECKED_FINITE_DOMAIN,
            reference_digest=REF_DIGEST,
        )
        with self.assertRaises(CorpusValidationError):
            validate_corpus_partitions((t1, t2))

        with self.assertRaises(SchemaError):
            GroundTruth(
                task_id="task-deadbeef0000",
                implementation_family="deadbeef",
                variant_id="bad",
                partition=Partition.DEVELOPMENT,
                compiler="gcc",
                opt_level="-O2",
                stratum="controlled",
                expected=ExpectedOutcome.EQUIVALENT,
                positive_confidence=PositiveGroundTruth.CORRECT_BY_VALIDATED_CONSTRUCTION,
                reference_digest=REF_DIGEST,
            )
        with self.assertRaises(SchemaError):
            compute_metrics(frozenset({self.task_id}), (self._adj(self._valid_sub()), self._adj(self._valid_sub())))

        truth_neg = GroundTruth(
            task_id=self.task_id,
            implementation_family="fam_checksum",
            variant_id="neg",
            partition=Partition.HIDDEN_EVALUATION,
            compiler="gcc",
            opt_level="-O2",
            stratum="controlled",
            expected=ExpectedOutcome.DIFFERENT,
            positive_confidence=None,
            reference_digest=REF_DIGEST,
            known_differences=(
                PrivateWitness("01", (("environment_policy", "sysv_flat_ram_v1"),), "ret"),
            ),
        )
        bad_fe = self._adj(self._valid_sub(), truth=truth_neg)
        m = compute_metrics(frozenset({self.task_id}), (bad_fe,))
        self.assertTrue(m["release_blocker"])
        self.assertEqual(m["false_equivalence_count"], 1)

        good_pos = self._adj(self._valid_sub(arm=Arm.E1, cache_arm_owner=Arm.E1))
        reg = self._adj(
            self._valid_sub(
                arm=Arm.F1,
                cache_arm_owner=Arm.F1,
                claimed_outcome=OutcomeKind.INCOMPLETE,
                incomplete_reason=IncompleteReason.INSUFFICIENT_VOCABULARY,
                first_failed_milestone="ice_closure",
            )
        )
        paired = compute_paired_transitions(Arm.E1, (good_pos,), Arm.F1, (reg,))
        self.assertEqual(paired["regressions"][0]["first_failed_milestone"], "ice_closure")
        lo, hi = family_bootstrap_rate_ci((good_pos,), seed=7, resamples=50)
        self.assertEqual((lo, hi), (1.0, 1.0))

    def test_strip_nonsemantic_preserves_elf_loads(self) -> None:
        gcc = shutil.which("gcc")
        if not gcc:
            self.skipTest("gcc unavailable")
        c_file = self.src / "tiny.c"
        exe = self.src / "tiny.elf"
        c_file.write_text("int helper_secret_name(int x) { return x + 7; }\nint main(void) { return helper_secret_name(5) - 12; }\n", encoding="utf-8")
        subprocess.run([gcc, "-O2", "-g", str(c_file), "-o", str(exe)], check=True)
        res = strip_nonsemantic(exe, self.tmp / "stripped")
        self.assertTrue(res.stripped_with_tools)
        self.assertEqual(res.pt_load_count_before, res.pt_load_count_after)
        self.assertNotIn("helper_secret_name", res.image_filename)
        run = subprocess.run([str(res.output_path)], check=False)
        self.assertEqual(run.returncode, 0)
        # Valid loadable sectionless ELF64 (e_shnum == 0, e_shoff == 0) bypasses GNU strip cleanly.
        import struct

        sl = self.src / "sectionless.elf"
        blob = bytearray(128)
        blob[:4] = b"\x7fELF"
        blob[4] = 2  # ELFCLASS64
        blob[5] = 1  # ELFDATA2LSB
        blob[6] = 1  # EV_CURRENT
        struct.pack_into("<HHIQQQIHHHHHH", blob, 16, 2, 62, 1, 0x400078, 64, 0, 0, 64, 56, 1, 64, 0, 0)
        struct.pack_into("<IIQQQQQQ", blob, 64, 1, 5, 0, 0x400000, 0x400000, 128, 128, 0x1000)
        sl.write_bytes(bytes(blob))
        sl_res = strip_nonsemantic(sl, self.tmp / "stripped_sl")
        self.assertFalse(sl_res.stripped_with_tools)
        self.assertEqual(sl_res.pt_load_count_before, 1)
        self.assertEqual(sl_res.pt_load_count_after, 1)

    def test_extra_helium_review_guards(self) -> None:
        # Trailing newline in digest or task_id rejected.
        with self.assertRaises(SchemaError):
            SubjectDescriptor(
                role="left",
                image_filename="abc.bin",
                image_sha256=self.sha_a + "\n",
                entry_pc=0x401000,
                abi="sysv",
                instruction_policy="proof",
                memory_model="flat",
                address_guard_policy="strict_canonical_v1",
            )
        # Path traversal in prepare_arm_cache rejected.
        with self.assertRaises(SchemaError):
            prepare_arm_cache(self.cache, Arm.F1, "../../escape")
        # Over-budget claim rejected.
        over = self._adj(
            self._valid_sub(metrics=ResourceMetrics(wall_seconds=999.0, work_units=10))
        )
        self.assertEqual(over.outcome, OutcomeKind.REJECTED)
        self.assertEqual(over.rejection_reason, "resource_budget_exceeded")
        # Corrupt UTF-8 cache manifest rejected without crashing.
        cdir = prepare_arm_cache(self.cache, Arm.F1, self.task_id).cache_dir
        (cdir / "cache_manifest.json").write_bytes(b"\xff\xfe")
        bad_utf8 = self._adj(self._valid_sub(), arm_cache_dir=cdir)
        self.assertEqual(bad_utf8.outcome, OutcomeKind.REJECTED)
        self.assertEqual(bad_utf8.rejection_reason, "corrupt_arm_cache_manifest")
        # Duplicate task_id and portability regression in compute_paired_transitions.
        ok = self._adj(self._valid_sub(arm=Arm.E1, cache_arm_owner=Arm.E1))
        with self.assertRaises(SchemaError):
            compute_paired_transitions(Arm.E1, (ok, ok), Arm.F1, (ok,))
        live = self._adj(
            self._valid_sub(
                arm=Arm.F1,
                cache_arm_owner=Arm.F1,
                claimed_outcome=OutcomeKind.LIVE_THEOREM_ONLY,
                proof_origin="live_kernel",
                theorem_scope=TheoremScope.PORTABLE_MACHINE,
                first_failed_milestone="certificate_export",
            ),
            live_verifier=self._verifier,
        )
        paired = compute_paired_transitions(Arm.E1, (ok,), Arm.F1, (live,))
        regression, = paired["regressions"]
        self.assertEqual(regression["first_failed_milestone"], "certificate_export")
        self.assertEqual(regression["reason"], "portability_regression")
        # Live claim without kernel verifier must be rejected.
        live_unverified = self._adj(
            self._valid_sub(
                claimed_outcome=OutcomeKind.LIVE_THEOREM_ONLY,
                proof_origin="live_kernel",
                theorem_scope=TheoremScope.PORTABLE_MACHINE,
            )
        )
        self.assertEqual(live_unverified.outcome, OutcomeKind.REJECTED)
        self.assertEqual(live_unverified.rejection_reason, "missing_live_kernel_evidence")
        # Track 2 public_task.json must withhold entry_pc / entry_pcs.
        t2_binding = EvaluationBinding(
            task_id=self.task_id,
            contract_version=self.binding.contract_version,
            track=Track.RECOVERED_ENTRY,
            subject_sha256s=(self.sha_a, self.sha_b),
            entry_pcs=(0x401000, 0x402000),
            subject_abis=("sysv", "sysv"),
            subject_instruction_policies=("proof", "proof"),
            subject_memory_models=("flat", "flat"),
            target_arch="x86_64",
            requested_domain_min_len=0,
            requested_domain_max_len=None,
            observation_digest=OBS_FULL,
            observation_name="exact_ret_and_mem",
            spec_name="crc32c_eq",
            spec_digest=SPEC_A,
            requires_total=True,
            environment_policy="sysv_flat_ram_v1",
            address_guard_policy="strict_canonical_v1",
            lifting_policy="proof_lifter_v1",
            supported_fragment="legacy_xmm_v1",
        )
        t2_task = PublicTask(
            task_id=self.task_id,
            track=Track.RECOVERED_ENTRY,
            subjects=self.subjects,
            binding=t2_binding,
            max_wall_seconds=60.0,
            max_work_units=100_000,
        )
        t2_manifest = materialize_public_package(
            t2_task, {self.sha_a: self.bin_a, self.sha_b: self.bin_b}, self.tmp / "pub_t2"
        )
        t2_text = t2_manifest.read_text(encoding="utf-8")
        self.assertNotIn("entry_pc", t2_text)
        # Runner-measured over-budget counter overrides understated submission and is recorded.
        over_runner = self._adj(self._valid_sub(), runner_work_units=200_000)
        self.assertEqual(over_runner.outcome, OutcomeKind.REJECTED)
        self.assertEqual(over_runner.rejection_reason, "resource_budget_exceeded")
        self.assertEqual(over_runner.metrics.work_units, 200_000)
        # Below-budget runner measurement still replaces understated submission counters.
        measured = self._adj(
            self._valid_sub(metrics=ResourceMetrics(wall_seconds=0.1, work_units=10)),
            runner_wall_seconds=2.5,
            runner_work_units=500,
        )
        self.assertEqual(measured.outcome, OutcomeKind.PORTABLE_THEOREM)
        self.assertGreater(measured.metrics.wall_seconds, 2.5)
        self.assertEqual(measured.metrics.work_units, 507)
        # NaN and overflowing int runner measurements raise SchemaError.
        with self.assertRaises(SchemaError):
            self._adj(self._valid_sub(), runner_wall_seconds=float("nan"))
        with self.assertRaises(SchemaError):
            self._adj(self._valid_sub(), runner_wall_seconds=10**400)
        # Malformed witness environment_choices=None rejects cleanly instead of crashing.
        none_env = PrivateWitness(
            input_bytes_hex="c0af",
            environment_choices=None,  # type: ignore[arg-type]
            expected_disagreement="ret",
        )
        rec_none_env = self._adj(
            self._valid_sub(
                claimed_outcome=OutcomeKind.REPLAYED_DIFFERENCE,
                witness=none_env,
            ),
            replay=lambda _paths, _b, _w: self.fail("invalid witness reached replay"),
        )
        self.assertEqual(rec_none_env.outcome, OutcomeKind.REJECTED)
        self.assertEqual(rec_none_env.rejection_reason, "malformed_witness_environment_choice")
        # Early wrong-entry rejection still retains simultaneous weakening flags.
        early_flags = self._adj(
            self._valid_sub(
                entry_pcs=(0x401004, 0x402000),
                domain_max_len=16,
                observation_digest=OBS_WEAK,
            )
        )
        self.assertEqual(early_flags.rejection_reason, "wrong_entry_binding")
        self.assertTrue(early_flags.attempted_domain_narrowing)
        self.assertTrue(early_flags.attempted_observation_weakening)
        # Cross-arm cache path beneath discovery_root must be rejected.
        croot = self.disc / "caches"
        e1_cdir = prepare_arm_cache(croot, Arm.E1, self.task_id).cache_dir
        f1_cdir = prepare_arm_cache(croot, Arm.F1, self.task_id).cache_dir
        cross_read = adjudicate_submission(
            self.task,
            self.pub,
            self.truth_pos,
            self._valid_sub(accessed_paths=(str(e1_cdir / "cache_manifest.json"),)),
            discovery_root=self.disc,
            arm_cache_dir=f1_cdir,
            verifier_fn=self._verifier,
        )
        self.assertEqual(cross_read.outcome, OutcomeKind.REJECTED)
        self.assertEqual(cross_read.rejection_reason, "cross_arm_cache_contamination")
        # Replay callback receives immutable private snapshot, not mutable public path.
        def _check_snap(paths, _b, _w):
            self.assertNotEqual(paths[0].resolve(), (self.pub / self.subjects[0].image_filename).resolve())
            self.assertEqual(paths[0].read_bytes(), self.bin_a.read_bytes())
            return ReplayResult((True, True, True), 6)
        rep_ok = self._adj(
            self._valid_sub(
                claimed_outcome=OutcomeKind.REPLAYED_DIFFERENCE,
                witness=PrivateWitness(
                    input_bytes_hex="00",
                    environment_choices=(("environment_policy", "sysv_flat_ram_v1"),),
                    expected_disagreement="ret",
                ),
            ),
            replay=_check_snap,
        )
        self.assertEqual(rep_ok.outcome, OutcomeKind.REPLAYED_DIFFERENCE)
        # Recovered-entry timeout returning no PCs records INCOMPLETE instead of wrong_entry_binding.
        t2_to = adjudicate_submission(
            t2_task,
            self.pub,
            self.truth_pos,
            self._valid_sub(
                claimed_outcome=OutcomeKind.INCOMPLETE,
                entry_pcs=(),
                incomplete_reason=IncompleteReason.TIMEOUT,
            ),
            discovery_root=self.disc,
            verifier_fn=self._verifier,
        )
        self.assertEqual(t2_to.outcome, OutcomeKind.INCOMPLETE)
        self.assertEqual(t2_to.incomplete_reason, IncompleteReason.TIMEOUT)
        # Refusing to relabel mismatched cache directory.
        e1_dir = prepare_arm_cache(self.cache, Arm.E1, self.task_id).cache_dir
        (e1_dir / "cache_manifest.json").write_text(
            f'{{"arm": "F1", "task_id": "{self.task_id}"}}\n', encoding="utf-8"
        )
        with self.assertRaises(CorpusValidationError):
            prepare_arm_cache(self.cache, Arm.E1, self.task_id)
        # All simultaneous contract violations retained on reject.
        multi = self._adj(
            self._valid_sub(
                domain_max_len=16,
                observation_digest=OBS_WEAK,
                address_guard_policy="weak_guard",
            )
        )
        self.assertTrue(multi.attempted_domain_narrowing)
        self.assertTrue(multi.attempted_observation_weakening)
        self.assertTrue(multi.attempted_premise_strengthening)
        # NaN work cap/count rejected by schema.
        with self.assertRaises(SchemaError):
            ResourceMetrics(work_units=float("nan"))  # type: ignore[arg-type]
        # Exact integer work quantile preserves precision above 2^53.
        big_work = (1 << 55) + 7
        big_task = PublicTask(
            task_id=self.task_id,
            track=Track.SUPPLIED_ENTRY,
            subjects=self.subjects,
            binding=self.binding,
            max_wall_seconds=60.0,
            max_work_units=big_work + 100,
        )
        big_rec = adjudicate_submission(
            big_task,
            self.pub,
            self.truth_pos,
            self._valid_sub(metrics=ResourceMetrics(wall_seconds=1.0, work_units=big_work)),
            discovery_root=self.disc,
            verifier_fn=self._verifier,
        )
        self.assertEqual(
            compute_metrics(frozenset({self.task_id}), (big_rec,))["work_median"],
            big_work + 7,
        )
        # resamples <= 0 rejected.
        with self.assertRaises(SchemaError):
            family_bootstrap_rate_ci((ok,), resamples=0)
        # Domain projection is not part of this evaluation contract.
        w_binding = EvaluationBinding(
            task_id=self.task_id,
            contract_version=self.binding.contract_version,
            track=Track.SUPPLIED_ENTRY,
            subject_sha256s=(self.sha_a, self.sha_b),
            entry_pcs=(0x401000, 0x402000),
            subject_abis=("sysv", "sysv"),
            subject_instruction_policies=("proof", "proof"),
            subject_memory_models=("flat", "flat"),
            target_arch="x86_64",
            requested_domain_min_len=8,
            requested_domain_max_len=64,
            observation_digest=OBS_FULL,
            observation_name="exact_ret_and_mem",
            spec_name="crc32c_eq",
            spec_digest=SPEC_A,
            requires_total=True,
            environment_policy="sysv_flat_ram_v1",
            address_guard_policy="strict_canonical_v1",
            lifting_policy="proof_lifter_v1",
            supported_fragment="legacy_xmm_v1",
        )
        w_task = PublicTask(
            task_id=self.task_id,
            track=Track.SUPPLIED_ENTRY,
            subjects=self.subjects,
            binding=w_binding,
            max_wall_seconds=60.0,
            max_work_units=100_000,
        )
        widened = adjudicate_submission(
            w_task,
            self.pub,
            self.truth_pos,
            self._valid_sub(domain_min_len=0, domain_max_len=128),
            discovery_root=self.disc,
            verifier_fn=self._verifier,
        )
        self.assertEqual(widened.outcome, OutcomeKind.REJECTED)
        self.assertEqual(widened.rejection_reason, "different_domain")
        self.assertFalse(widened.attempted_domain_narrowing)
        self.assertFalse(widened.exact_domain_match)


if __name__ == "__main__":
    unittest.main()
