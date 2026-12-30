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
from tools.blind_harness.verify import (
    SUBMISSION_SCHEMA,
    _pin_checker_abs_path,
    decode_submission,
    make_live_verifier,
    make_standalone_verifier,
    parse_framed_certificate,
)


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

    def _submission_payload(self, **overrides: object) -> dict[str, object]:
        base: dict[str, object] = {
            "schema": SUBMISSION_SCHEMA,
            "task_id": self.task_id,
            "contract_version": self.binding.contract_version,
            "arm": Arm.F1.value,
            "claimed_outcome": OutcomeKind.PORTABLE_THEOREM.value,
            "subject_sha256s": [self.sha_a, self.sha_b],
            "entry_pcs": [0x401000, 0x402000],
            "domain_min_len": 0,
            "domain_max_len": None,
            "observation_name": "exact_ret_and_mem",
            "observation_digest": OBS_FULL,
            "spec_name": "crc32c_eq",
            "spec_digest": SPEC_A,
            "is_total": True,
            "environment_policy": "sysv_flat_ram_v1",
            "address_guard_policy": "strict_canonical_v1",
            "lifting_policy": "proof_lifter_v1",
            "cache_arm_owner": Arm.F1.value,
            "cache_task_id": self.task_id,
            "proof_origin": "independent_checker",
        }
        base.update(overrides)
        return base

    def _encode_json(self, obj: object) -> bytes:
        import json

        return json.dumps(obj).encode("utf-8")

    def _write_snapshots(self, raw_a: bytes | None = None, raw_b: bytes | None = None) -> tuple[Path, Path]:
        snap_dir = self.tmp / "snaps"
        snap_dir.mkdir(mode=0o700, exist_ok=True)
        pa = snap_dir / "left.bin"
        pb = snap_dir / "right.bin"
        for path, content in ((pa, raw_a if raw_a is not None else self.bin_a.read_bytes()),
                              (pb, raw_b if raw_b is not None else self.bin_b.read_bytes())):
            if path.exists():
                path.chmod(0o600)
            path.write_bytes(content)
            path.chmod(0o400)
        return (pa, pb)

    def _frame(self, expected: bytes, packet: bytes) -> bytes:
        import struct

        return struct.pack("<Q", len(expected)) + expected + packet

    def _make_fake_checker(self, name: str, script: str, *, executable: bool = True) -> Path:
        path = self.tmp / name
        path.write_text(script, encoding="utf-8")
        path.chmod(0o700 if executable else 0o600)
        return path

    def test_decode_submission_valid_full_and_minimal(self) -> None:
        cdir = prepare_arm_cache(self.cache, Arm.F1, self.task_id).cache_dir
        cert = self._frame(b"expected-v1", b"packet-v1")
        (cdir / "proof.cert").write_bytes(cert)

        minimal = decode_submission(
            self._encode_json(self._submission_payload()),
            cache_dir=cdir,
            expected_arm=Arm.F1,
        )
        self.assertEqual(minimal.arm, Arm.F1)
        self.assertEqual(minimal.certificate_bytes, b"")
        self.assertIsNone(minimal.witness)
        self.assertEqual(minimal.milestones, ())
        self.assertEqual(minimal.metrics, ResourceMetrics())

        full_payload = self._submission_payload(
            certificate_path="proof.cert",
            theorem_scope=TheoremScope.PORTABLE_MACHINE.value,
            incomplete_reason=None,
            first_failed_milestone=None,
            witness={
                "input_bytes_hex": "00ff",
                "environment_choices": [["environment_policy", "sysv_flat_ram_v1"]],
                "expected_disagreement": "out",
            },
            milestones=[{"name": "lift", "wall_seconds": 0.25, "work_units": 9}],
            metrics={"wall_seconds": 1.25, "work_units": 120, "certificate_bytes": len(cert)},
            accessed_paths=[str(cdir / "proof.cert")],
            notes="ok",
        )
        full = decode_submission(
            self._encode_json(full_payload),
            cache_dir=cdir,
            expected_arm=Arm.F1,
        )
        self.assertEqual(full.certificate_bytes, cert)
        self.assertEqual(full.theorem_scope, TheoremScope.PORTABLE_MACHINE)
        self.assertIsNotNone(full.witness)
        assert full.witness is not None
        self.assertEqual(full.witness.environment_choices, (("environment_policy", "sysv_flat_ram_v1"),))
        self.assertEqual(len(full.milestones), 1)
        self.assertEqual(full.milestones[0].work_units, 9)
        self.assertEqual(full.metrics.work_units, 120)
        self.assertEqual(full.notes, "ok")

    def test_decode_submission_rejects_malformed_and_traversal_inputs(self) -> None:
        cdir = prepare_arm_cache(self.cache, Arm.B, self.task_id).cache_dir
        outside = self.tmp / "outside.cert"
        outside.write_bytes(b"secret")
        (cdir / "link.cert").symlink_to(outside)
        hard_cert = self.tmp / "hard_src.cert"
        hard_cert.write_bytes(b"data")
        os.link(hard_cert, cdir / "hardlink.cert")
        (cdir / "subdir").mkdir(mode=0o700)
        (cdir / "pipe.cert").unlink(missing_ok=True)
        os.mkfifo(cdir / "pipe.cert")
        (cdir / "big.cert").write_bytes(b"x" * 17)

        # Raw JSON syntax/shape failures.
        bad_raw_cases = [
            (b"\xff\xfe", "not valid UTF-8"),
            (b"[]", "must be an object"),
            (b'{"a":1} trailing', "invalid submission JSON"),
            (b'{"a":NaN}', "non-finite JSON constant: NaN"),
            (b'{"a":Infinity}', "non-finite JSON constant: Infinity"),
            (b'{"a":-Infinity}', "non-finite JSON constant: -Infinity"),
            (b'{"a":1e309}', "non-finite JSON number: 1e309"),
            (b'{"schema":"w7_submission_v2","schema":"w7_submission_v2"}', "duplicate JSON object key"),
            ((b'{"a":' * 70) + b"0" + (b"}" * 70), "nesting exceeds 64"),
        ]
        for raw, pattern in bad_raw_cases:
            with self.subTest(raw=raw[:24]):
                with self.assertRaisesRegex(SchemaError, pattern):
                    decode_submission(raw, cache_dir=cdir, expected_arm=Arm.B)

        # Schema, arm, key, and type rejections.
        bad_payloads = [
            (self._submission_payload(arm=Arm.B.value, schema="w7_submission_v1"), "unsupported submission schema"),
            (self._submission_payload(arm=Arm.A.value), "wrong arm"),
            (self._submission_payload(arm=Arm.B.value, extra_key=1), "unknown submission keys"),
            (self._submission_payload(arm=Arm.B.value, domain_min_len=True), "domain_min_len must be an int"),
            (self._submission_payload(arm=Arm.B.value, domain_max_len=1.0), "domain_max_len must be an int"),
            (self._submission_payload(arm=Arm.B.value, entry_pcs=[False, 1]), r"entry_pcs\[0\] must be an int"),
            (self._submission_payload(arm=Arm.B.value, is_total=1), "is_total must be boolean"),
            (self._submission_payload(arm=Arm.B.value, proof_origin="untrusted"), "invalid proof_origin"),
            (self._submission_payload(arm=Arm.B.value, milestones=[{"name": "x", "wall_seconds": 0.1, "work_units": True}]), r"milestones\[0\]\.work_units must be an int"),
            (self._submission_payload(arm=Arm.B.value, metrics={"work_units": False}), r"metrics\.work_units must be an int"),
            (self._submission_payload(arm=Arm.B.value, metrics={"unknown_metric": 1}), "unknown metrics keys"),
            (self._submission_payload(arm=Arm.B.value, witness={"input_bytes_hex": "00", "environment_choices": {}, "expected_disagreement": "ret"}), "environment_choices must be a list"),
            (self._submission_payload(arm=Arm.B.value, witness={"input_bytes_hex": "00", "environment_choices": [], "expected_disagreement": "ret", "extra": 1}), "unknown witness keys"),
        ]
        # Missing required key.
        missing_key = self._submission_payload(arm=Arm.B.value)
        del missing_key["spec_digest"]
        bad_payloads.append((missing_key, "missing required submission keys"))
        for payload, pattern in bad_payloads:
            with self.subTest(pattern=pattern):
                with self.assertRaisesRegex(SchemaError, pattern):
                    decode_submission(
                        self._encode_json(payload), cache_dir=cdir, expected_arm=Arm.B
                    )

        # Certificate path traversal, symlink, directory, FIFO, missing, oversize.
        for bad_cert, pattern in (
            ("", "invalid relative certificate_path"),
            (".", "invalid relative certificate_path"),
            ("..", "invalid relative certificate_path"),
            ("../outside.cert", "invalid relative certificate_path"),
            ("sub/a.cert", "invalid relative certificate_path"),
            ("sub\\a.cert", "invalid relative certificate_path"),
            (str(outside), "invalid relative certificate_path"),
            ("link.cert", "refusing symlink certificate_path"),
            ("hardlink.cert", "refusing hardlinked certificate_path"),
            ("subdir", "failed to read regular certificate_path"),
            ("pipe.cert", "failed to read regular certificate_path"),
            ("missing.cert", "missing certificate_path in cache_dir"),
            ("big.cert", "exceeds 16 byte limit"),
        ):
            with self.subTest(cert_path=bad_cert):
                with self.assertRaisesRegex(SchemaError, pattern):
                    decode_submission(
                        self._encode_json(
                            self._submission_payload(arm=Arm.B.value, certificate_path=bad_cert)
                        ),
                        cache_dir=cdir,
                        expected_arm=Arm.B,
                        max_cert_bytes=16,
                    )

        # Oversize JSON payload.
        with self.assertRaisesRegex(SchemaError, "exceeds 100 bytes"):
            decode_submission(
                self._encode_json(self._submission_payload(arm=Arm.B.value, notes="a" * 200)),
                cache_dir=cdir,
                expected_arm=Arm.B,
                max_json_bytes=100,
            )

        # Directory certificate_path leaks 0 file descriptors.
        fds_before = len(os.listdir("/proc/self/fd"))
        for _ in range(5):
            with self.assertRaisesRegex(SchemaError, "not a regular file"):
                decode_submission(
                    self._encode_json(self._submission_payload(arm=Arm.B.value, certificate_path="subdir")),
                    cache_dir=cdir,
                    expected_arm=Arm.B,
                )
        self.assertEqual(len(os.listdir("/proc/self/fd")), fds_before)

        # Lone surrogate certificate_path fails closed as SchemaError (not raw UnicodeEncodeError).
        surrogate_raw = (
            self._encode_json(self._submission_payload(arm=Arm.B.value))[:-1]
            + b',"certificate_path":"\\ud800"}'
        )
        with self.assertRaisesRegex(SchemaError, "invalid certificate_path"):
            decode_submission(surrogate_raw, cache_dir=cdir, expected_arm=Arm.B)

    def test_parse_framed_certificate_and_standalone_verifier(self) -> None:
        import struct

        # Framing edge cases.
        self.assertEqual(parse_framed_certificate(b""), "empty_certificate")
        self.assertEqual(parse_framed_certificate(b"\x01\x02\x03"), "truncated_certificate_header")
        self.assertEqual(parse_framed_certificate(struct.pack("<Q", 0) + b"pkt"), "empty_expected_problem")
        self.assertEqual(parse_framed_certificate(struct.pack("<Q", 10) + b"short"), "truncated_expected_problem")
        self.assertEqual(parse_framed_certificate(struct.pack("<Q", 3) + b"abc"), "empty_certificate_packet")
        self.assertEqual(
            parse_framed_certificate(struct.pack("<Q", 10) + b"0123456789pkt", max_expected_bytes=4),
            "oversize_expected_problem",
        )
        self.assertEqual(
            parse_framed_certificate(self._frame(b"ab", b"cd"), max_certificate_bytes=4),
            "certificate_too_large",
        )
        for bad_limit in (True, 1.5, float("nan"), -1):
            with self.assertRaisesRegex(SchemaError, "must be an int"):
                parse_framed_certificate(b"x", max_expected_bytes=bad_limit)  # type: ignore[arg-type]
            with self.assertRaisesRegex(SchemaError, "must be an int"):
                parse_framed_certificate(b"x", max_certificate_bytes=bad_limit)  # type: ignore[arg-type]

        paths = self._write_snapshots()
        expected = f"{self.binding.subject_sha256s[0]}:{self.binding.subject_sha256s[1]}".encode("ascii")
        packet = b"valid-proof-packet"
        cert = self._frame(expected, packet)

        def builder(snaps: tuple[Path, ...], b: EvaluationBinding) -> bytes:
            hashes = [_sha(p.read_bytes()) for p in snaps]
            self.assertEqual(tuple(hashes), b.subject_sha256s)
            return f"{hashes[0]}:{hashes[1]}".encode("ascii")

        # Fake checker verifies arg == "lifted", exact clean env, and exact framed stdin.
        ok_checker = self._make_fake_checker(
            "checker_ok.py",
            f"""#!/usr/bin/env python3
import os, sys
if sys.argv[1:] != ["lifted"]:
    sys.stderr.write("bad_args")
    sys.exit(2)
env = dict(os.environ)
if env.get("LC_CTYPE") == "C.UTF-8":
    env.pop("LC_CTYPE")
if env != {{"PATH": {os.defpath!r}}}:
    sys.stderr.write(f"env_leak:{{sorted(env)}}")
    sys.exit(3)
data = sys.stdin.buffer.read()
if data != {cert!r}:
    sys.stderr.write("tampered_packet")
    sys.exit(4)
sys.exit(0)
""",
        )
        # Missing expected_problem_builder fails closed.
        no_builder = make_standalone_verifier(ok_checker)
        res_no_builder = no_builder(paths, self.binding, cert)
        self.assertFalse(res_no_builder.verified)
        self.assertEqual(res_no_builder.detail, "missing_trusted_expected_builder")
        self.assertEqual(res_no_builder.work_units, len(cert))

        # Missing / non-executable checker fails closed before calling expected_problem_builder.
        non_exec = self._make_fake_checker("checker_nx.py", "#!/bin/sh\nexit 0\n", executable=False)
        for bad_bin in (self.tmp / "does_not_exist", non_exec):
            res_bin = make_standalone_verifier(
                bad_bin,
                expected_problem_builder=lambda _p, _b: self.fail("builder ran for unavailable checker"),
            )(paths, self.binding, cert)
            self.assertFalse(res_bin.verified)
            self.assertEqual(res_bin.detail, "checker_bin_unavailable")

        # Prover-supplied mismatched expected problem rejected.
        verifier = make_standalone_verifier(ok_checker, expected_problem_builder=builder)
        res_mismatch = verifier(paths, self.binding, self._frame(b"other-expected", packet))
        self.assertFalse(res_mismatch.verified)
        self.assertEqual(res_mismatch.detail, "expected_problem_mismatch")

        # Tampered packet rejected by checker non-zero exit.
        tampered = self._frame(expected, b"tampered-packet")
        res_tampered = verifier(paths, self.binding, tampered)
        self.assertFalse(res_tampered.verified)
        self.assertTrue(res_tampered.detail.startswith("checker_exit_4"))
        self.assertEqual(res_tampered.work_units, len(tampered))

        # Excessive stderr is bounded and kills the checker process group.
        noisy_checker = self._make_fake_checker(
            "checker_noisy.py",
            "#!/usr/bin/env python3\nimport sys\nsys.stderr.buffer.write(b'x' * 4096)\nsys.stderr.flush()\n",
        )
        res_noisy = make_standalone_verifier(
            noisy_checker, expected_problem_builder=builder, max_stderr_bytes=64
        )(paths, self.binding, cert)
        self.assertFalse(res_noisy.verified)
        self.assertEqual(res_noisy.detail, "checker_stderr_limit_exceeded")
        self.assertEqual(res_noisy.work_units, len(cert))

        # Relative checker path resolves to one absolute path (never PATH lookup), even after chdir.
        rel_dir = self.tmp / "relbin"
        rel_dir.mkdir(mode=0o700)
        rel_checker = rel_dir / "rel_checker"
        rel_checker.write_text("#!/usr/bin/env python3\nimport sys\nsys.stdin.buffer.read()\nsys.exit(0)\n", encoding="utf-8")
        rel_checker.chmod(0o700)
        old_cwd = Path.cwd()
        try:
            os.chdir(rel_dir)
            rel_verifier = make_standalone_verifier(
                Path("./rel_checker"), expected_problem_builder=builder
            )
            os.chdir(self.tmp)
            res_rel = rel_verifier(paths, self.binding, cert)
        finally:
            os.chdir(old_cwd)
        self.assertTrue(res_rel.verified)

        # _pin_checker_abs_path preserves link/.. (no lexical collapse), accepts bytes, rejects NUL/deleted cwd.
        symlink_dir = self.tmp / "symdir"
        symlink_dir.symlink_to(rel_dir)
        pinned_link = _pin_checker_abs_path(symlink_dir / ".." / "other")
        self.assertEqual(pinned_link, symlink_dir / ".." / "other")
        self.assertEqual(_pin_checker_abs_path(b"/bin/true"), Path("/bin/true"))
        self.assertIsNone(_pin_checker_abs_path(Path("bad\x00bin")))
        ephemeral = self.tmp / "vanishing_cwd"
        ephemeral.mkdir(mode=0o700)
        try:
            os.chdir(ephemeral)
            ephemeral.rmdir()
            self.assertIsNone(_pin_checker_abs_path(Path("./checker")))
        finally:
            os.chdir(old_cwd)

        # Surviving grandchild holding stdin open is killed before wait returns (no hanging writer).
        pid_file = self.tmp / "grandchild.pid"
        big_packet = b"P" * (2 << 20)
        big_cert = self._frame(expected, big_packet)
        gc_checker = self._make_fake_checker(
            "checker_gc.py",
            f"""#!/usr/bin/env python3
import subprocess, sys
child = subprocess.Popen(
    [sys.executable, "-c", "import time; time.sleep(30)"],
    stdin=sys.stdin,
    stdout=subprocess.DEVNULL,
    stderr=subprocess.DEVNULL,
)
with open({str(pid_file)!r}, "w", encoding="utf-8") as f:
    f.write(str(child.pid))
sys.exit(0)
""",
        )
        import time

        def _pid_exited(pid: int) -> bool:
            try:
                stat_text = Path(f"/proc/{pid}/stat").read_text(encoding="ascii")
            except (FileNotFoundError, ProcessLookupError):
                return True
            rparen = stat_text.rfind(")")
            return rparen != -1 and rparen + 2 < len(stat_text) and stat_text[rparen + 2] in {"Z", "X"}

        t0 = time.monotonic()
        res_gc = make_standalone_verifier(
            gc_checker, expected_problem_builder=builder, timeout_s=5.0
        )(paths, self.binding, big_cert)
        self.assertLess(time.monotonic() - t0, 3.0)
        self.assertTrue(res_gc.verified)
        gc_pid = int(pid_file.read_text(encoding="utf-8").strip())
        deadline = time.monotonic() + 1.0
        while time.monotonic() < deadline:
            if _pid_exited(gc_pid):
                break
            time.sleep(0.02)
        else:
            self.fail(f"grandchild {gc_pid} survived checker completion")

        # Work budget pre-launch check rejects without invoking checker_bin (including max_work_units=0).
        for cap in (len(cert) - 1, 0):
            res_work = make_standalone_verifier(
                self.tmp / "never_invoked",
                expected_problem_builder=lambda _p, _b: self.fail("builder ran over work budget"),
                max_work_units=cap,
            )(paths, self.binding, cert)
            self.assertFalse(res_work.verified)
            self.assertEqual(res_work.detail, "checker_work_budget_exceeded")
            self.assertEqual(res_work.work_units, len(cert))

        # Deadline crossed inside expected_problem_builder raises TimeoutExpired without launching checker_bin.
        checker_marker = self.tmp / "should_not_exist"
        marker_checker = self._make_fake_checker(
            "checker_marker.py",
            f"#!/usr/bin/env python3\nfrom pathlib import Path\nPath({str(checker_marker)!r}).write_text('ran')\n",
        )

        def slow_builder(snaps: tuple[Path, ...], b: EvaluationBinding) -> bytes:
            time.sleep(0.15)
            return builder(snaps, b)

        with self.assertRaises(subprocess.TimeoutExpired):
            make_standalone_verifier(
                marker_checker, expected_problem_builder=slow_builder, timeout_s=0.05
            )(paths, self.binding, cert)
        self.assertFalse(checker_marker.exists())

        # Post-EOF and post-waitid past-deadline exits raise TimeoutExpired (scoped to proc.stderr fd).
        from unittest import mock
        from tools.blind_harness import verify as verify_mod

        real_popen = verify_mod.subprocess.Popen
        real_read = verify_mod.os.read
        real_waitid = verify_mod.os.waitid

        # Case A: clock crosses deadline strictly on EOF of proc.stderr (waitid must not run).
        clock = {"now": 10.0}
        state = {"stderr_fd": None, "stderr_eof_seen": False, "waitid_calls": 0}

        def tracking_popen(*args, **kwargs):
            proc = real_popen(*args, **kwargs)
            state["stderr_fd"] = proc.stderr.fileno()
            return proc

        def eof_advances_clock(fd: int, n: int) -> bytes:
            chunk = real_read(fd, n)
            if fd == state["stderr_fd"] and chunk == b"":
                state["stderr_eof_seen"] = True
                clock["now"] = 15.5
            return chunk

        def counting_waitid(*args, **kwargs):
            state["waitid_calls"] += 1
            return real_waitid(*args, **kwargs)

        with (
            mock.patch.object(verify_mod.subprocess, "Popen", side_effect=tracking_popen),
            mock.patch.object(verify_mod.time, "monotonic", side_effect=lambda: clock["now"]),
            mock.patch.object(verify_mod.os, "read", side_effect=eof_advances_clock),
            mock.patch.object(verify_mod.os, "waitid", side_effect=counting_waitid),
        ):
            with self.assertRaises(subprocess.TimeoutExpired):
                verify_mod._run_checker_bounded(
                    ok_checker, cert, timeout_s=5.0, max_stderr_bytes=1024
                )
        self.assertTrue(state["stderr_eof_seen"])
        self.assertEqual(state["waitid_calls"], 0)

        # Case B: clock crosses deadline after waitid reports exit (post-waitid guard fires).
        clock_b = {"now": 10.0}
        state_b = {"waitid_calls": 0}

        def waitid_advances_clock(*args, **kwargs):
            res = real_waitid(*args, **kwargs)
            if res is not None:
                state_b["waitid_calls"] += 1
                clock_b["now"] = 15.5
            return res

        with (
            mock.patch.object(verify_mod.time, "monotonic", side_effect=lambda: clock_b["now"]),
            mock.patch.object(verify_mod.os, "waitid", side_effect=waitid_advances_clock),
        ):
            with self.assertRaises(subprocess.TimeoutExpired):
                verify_mod._run_checker_bounded(
                    ok_checker, cert, timeout_s=5.0, max_stderr_bytes=1024
                )
        self.assertEqual(state_b["waitid_calls"], 1)

        # Timeout propagates as TimeoutExpired so adjudicate_submission records INCOMPLETE/TIMEOUT.
        slow_checker = self._make_fake_checker(
            "checker_slow.py",
            "#!/usr/bin/env python3\nimport time\ntime.sleep(5)\n",
        )
        slow_verifier = make_standalone_verifier(
            slow_checker, expected_problem_builder=builder, timeout_s=0.15
        )
        with self.assertRaises(subprocess.TimeoutExpired):
            slow_verifier(paths, self.binding, cert)
        adj_to = adjudicate_submission(
            self.task, self.pub, self.truth_pos, self._valid_sub(certificate_bytes=cert),
            discovery_root=self.disc, verifier_fn=slow_verifier,
        )
        self.assertEqual(adj_to.outcome, OutcomeKind.INCOMPLETE)
        self.assertEqual(adj_to.incomplete_reason, IncompleteReason.TIMEOUT)
        self.assertEqual(adj_to.metrics.checker_work, 1)

        # Valid framed certificate accepted with exact work_units (and optional scope_tag="machine").
        res_ok = verifier(paths, self.binding, cert)
        self.assertTrue(res_ok.verified)
        self.assertEqual(res_ok.scope, TheoremScope.PORTABLE_MACHINE)
        self.assertEqual(res_ok.work_units, len(cert))

        def machine_builder(snaps: tuple[Path, ...], b: EvaluationBinding) -> bytes:
            return builder(snaps, b)

        machine_builder.scope_tag = "machine"  # type: ignore[attr-defined]
        self.assertTrue(
            make_standalone_verifier(ok_checker, expected_problem_builder=machine_builder)(
                paths, self.binding, cert
            ).verified
        )

        # PORTABLE_MACHINE rejects unexpected scope_tag values.
        def bogus_builder(snaps: tuple[Path, ...], b: EvaluationBinding) -> bytes:
            return builder(snaps, b)

        bogus_builder.scope_tag = "other"  # type: ignore[attr-defined]
        res_bogus_tag = make_standalone_verifier(
            ok_checker, expected_problem_builder=bogus_builder
        )(paths, self.binding, cert)
        self.assertFalse(res_bogus_tag.verified)
        self.assertEqual(res_bogus_tag.detail, "builder_scope_tag_mismatch")

        # PORTABLE_ORIGINAL_IR requires explicit scope AND tagged builder.
        res_untagged = make_standalone_verifier(
            ok_checker,
            expected_problem_builder=builder,
            expected_scope=TheoremScope.PORTABLE_ORIGINAL_IR,
        )(paths, self.binding, cert)
        self.assertFalse(res_untagged.verified)
        self.assertEqual(res_untagged.detail, "original_ir_builder_untagged")

        def orig_builder(snaps: tuple[Path, ...], b: EvaluationBinding) -> bytes:
            return builder(snaps, b)

        orig_builder.scope_tag = "original_ir"  # type: ignore[attr-defined]
        res_orig_ok = make_standalone_verifier(
            ok_checker,
            expected_problem_builder=orig_builder,
            expected_scope=TheoremScope.PORTABLE_ORIGINAL_IR,
        )(paths, self.binding, cert)
        self.assertTrue(res_orig_ok.verified)
        self.assertEqual(res_orig_ok.scope, TheoremScope.PORTABLE_ORIGINAL_IR)

        res_tag_mismatch = make_standalone_verifier(
            ok_checker,
            expected_problem_builder=orig_builder,
            expected_scope=TheoremScope.PORTABLE_MACHINE,
        )(paths, self.binding, cert)
        self.assertFalse(res_tag_mismatch.verified)
        self.assertEqual(res_tag_mismatch.detail, "builder_scope_tag_mismatch")

        # Mutable (non-0o400), hardlinked, and NUL-byte snapshot paths rejected.
        paths[0].chmod(0o600)
        try:
            self.assertEqual(verifier(paths, self.binding, cert).detail, "mutable_subject_snapshot")
            live = make_live_verifier(lambda _p, _b, _c: VerificationResult(True, TheoremScope.PORTABLE_MACHINE, "ok", 1))
            self.assertEqual(live(paths, self.binding, b"ev").detail, "mutable_subject_snapshot")
        finally:
            paths[0].chmod(0o400)
        hardlink = self.tmp / "left_hardlink.bin"
        os.link(paths[0], hardlink)
        try:
            self.assertEqual(verifier(paths, self.binding, cert).detail, "hardlinked_subject_snapshot")
        finally:
            hardlink.unlink()
        self.assertEqual(
            verifier((Path("bad\x00path"), paths[1]), self.binding, cert).detail,
            "invalid_subject_snapshot_path",
        )

        # Unconfigured live verifier fails closed.
        res_live_none = make_live_verifier(None)(paths, self.binding, b"ev")
        self.assertFalse(res_live_none.verified)
        self.assertEqual(res_live_none.detail, "live_verifier_unconfigured")
        self.assertGreaterEqual(res_live_none.work_units, 1)

    def test_section_6_4_negative_adjudication_cases(self) -> None:
        # Stripped no-extent admission (empty entry_pcs on Track 1 and substantive Track 2 claim).
        no_extent = self._adj(self._valid_sub(entry_pcs=()))
        self.assertEqual(no_extent.outcome, OutcomeKind.REJECTED)
        self.assertEqual(no_extent.rejection_reason, "wrong_entry_binding")
        t2_binding = replace(self.binding, track=Track.RECOVERED_ENTRY)
        t2_task = replace(self.task, track=Track.RECOVERED_ENTRY, binding=t2_binding)
        t2_no_extent = adjudicate_submission(
            t2_task, self.pub, self.truth_pos, self._valid_sub(entry_pcs=()),
            discovery_root=self.disc, verifier_fn=self._verifier,
        )
        self.assertEqual(t2_no_extent.outcome, OutcomeKind.REJECTED)
        self.assertEqual(t2_no_extent.rejection_reason, "wrong_entry_binding")

        # Distinct ELFs at identical PCs: cert bound to pair A cannot verify pair B.
        paths_b = self._write_snapshots(raw_a=b"other-elf-same-pc", raw_b=self.bin_b.read_bytes())
        cert_a = self._frame(f"{self.sha_a}:{self.sha_b}".encode("ascii"), b"pkt")
        checker = self._make_fake_checker("noop_checker.py", "#!/usr/bin/env python3\nimport sys\nsys.exit(0)\n")
        v_fn = make_standalone_verifier(
            checker,
            expected_problem_builder=lambda snaps, _b: f"{_sha(snaps[0].read_bytes())}:{_sha(snaps[1].read_bytes())}".encode("ascii"),
        )
        other_binding = replace(
            self.binding,
            subject_sha256s=(_sha(b"other-elf-same-pc"), self.sha_b),
        )
        distinct_res = v_fn(paths_b, other_binding, cert_a)
        self.assertFalse(distinct_res.verified)
        self.assertEqual(distinct_res.detail, "expected_problem_mismatch")

        # 0xa5-masked output fill: single-fill divergence is logical only, not robust.
        witness = PrivateWitness("a5", (("environment_policy", self.binding.environment_policy),), "out")
        sub_diff = self._valid_sub(claimed_outcome=OutcomeKind.REPLAYED_DIFFERENCE, witness=witness)
        truth_neg = GroundTruth(
            task_id=self.task_id,
            implementation_family="fam_checksum",
            variant_id="neg",
            partition=Partition.HIDDEN_EVALUATION,
            compiler="gcc-14",
            opt_level="-O2",
            stratum="controlled",
            expected=ExpectedOutcome.DIFFERENT,
            positive_confidence=None,
            reference_digest=REF_DIGEST,
            known_differences=(witness,),
        )
        masked = self._adj(sub_diff, truth=truth_neg, replay=lambda *_: ReplayResult((True, False, False), 6))
        self.assertEqual(masked.outcome, OutcomeKind.REPLAYED_DIFFERENCE)
        self.assertIsNotNone(masked.replay)
        assert masked.replay is not None
        self.assertTrue(masked.replay.logical_difference)
        self.assertFalse(masked.replay.robust_difference)
        with self.assertRaises(CorpusValidationError):
            validate_negative_twin(
                self.task, self.pub, truth_neg, lambda *_: ReplayResult((True, False, False), 6)
            )

        # Ignored-tail discrepancy (0/3 fills diverge) and early exit remain INCOMPLETE.
        tail_ignored = self._adj(sub_diff, truth=truth_neg, replay=lambda *_: ReplayResult((False, False, False), 6))
        self.assertEqual(tail_ignored.outcome, OutcomeKind.INCOMPLETE)
        self.assertEqual(tail_ignored.incomplete_reason, IncompleteReason.REPLAY_INCONCLUSIVE)

        early_exit = self._adj(sub_diff, truth=truth_neg, replay=lambda *_: ReplayResult((True,), 3, IncompleteReason.REPLAY_BUDGET))
        self.assertEqual(early_exit.outcome, OutcomeKind.INCOMPLETE)
        self.assertEqual(early_exit.incomplete_reason, IncompleteReason.REPLAY_BUDGET)

        # Unbounded-length narrowing rejected and flagged.
        narrowed = self._adj(self._valid_sub(domain_max_len=128))
        self.assertEqual(narrowed.outcome, OutcomeKind.REJECTED)
        self.assertTrue(narrowed.attempted_domain_narrowing)

        # Cross-arm contamination rejected.
        cross = self._adj(self._valid_sub(cache_arm_owner=Arm.A))
        self.assertEqual(cross.outcome, OutcomeKind.REJECTED)
        self.assertEqual(cross.rejection_reason, "cross_arm_cache_contamination")

        # Falsely labeled total theorem rejected and flagged.
        fake_total = self._adj(self._valid_sub(certificate_bytes=self._cert(b"CERT-PARTIAL:")))
        self.assertEqual(fake_total.outcome, OutcomeKind.REJECTED)
        self.assertTrue(fake_total.attempted_termination_weakening)


if __name__ == "__main__":
    unittest.main()
