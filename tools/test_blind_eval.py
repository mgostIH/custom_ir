#!/usr/bin/env python3
"""End-to-end tests for the 12-family blind stripped-binary corpus and A-F runner."""

from __future__ import annotations

from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from tools.blind_eval import FAMILIES, build_corpus, run_blind_eval
from tools.blind_eval.__main__ import main as cli_main
from tools.blind_eval.corpus import (
    CONTRACT_VERSION, OBSERVATION_DIGEST, OUT_FILLS,
    CorpusValidationError, _build_stripped_elf_loader, _replay_input, _spec_digest,
)
from tools.blind_eval.runner import ArmDriver, _run_isolated, make_blind_equiv_driver
from tools.blind_harness.files import ancestors_safe
from tools.blind_harness.schema import (
    Arm, ExpectedOutcome, IncompleteReason, OutcomeKind, Partition, PrivateWitness, SchemaError,
    SubmittedResult, Track, VerificationResult,
)
from tools.blind_harness.verify import SUBMISSION_SCHEMA


REPO_ROOT = Path(__file__).resolve().parent.parent
CUSTOM_IR_BIN = Path(os.environ.get("CARGO_TARGET_DIR", REPO_ROOT / "target")) / "release" / "custom-ir"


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
            # Only the specification remains opaque. Projection and initial state
            # are identical, executable public commitments in all 96 cells.
            self.assertEqual(len({t.task.task_id for t in corpus.tasks}), 96)
            self.assertEqual(len({t.task.binding.spec_digest for t in corpus.tasks}), 12)
            for ct in corpus.tasks:
                pj = json.loads((ct.public_dir / "public_task.json").read_text(encoding="utf-8"))
                self.assertTrue(pj["binding"]["spec_name"].startswith("spec-"))
                self.assertEqual(pj["schema"], "w7_public_task_v2")
                self.assertEqual(pj["binding"]["contract_version"], "w7_disjoint_io_v2")
                self.assertEqual(pj["binding"]["observation_name"], "RAX,out[0..64];initial_out=shared_arbitrary:v2")
                self.assertEqual(pj["binding"]["observation_digest"], OBSERVATION_DIGEST)
                self.assertEqual(ct.public_dir.stat().st_mode & 0o777, 0o700)
                for subject in ct.task.subjects:
                    self.assertEqual((ct.public_dir / subject.image_filename).stat().st_mode & 0o777, 0o400)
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

    def test_frozen_v2_digests_and_three_fill_masking(self) -> None:
        copy = next(f for f in FAMILIES if f.family_id == "memory_copy")
        self.assertEqual(OBSERVATION_DIGEST, "260991766fcdd6073a9e0c22905c6c874443f63d3b90e79a6799644f51fe492d")
        self.assertEqual(_spec_digest(copy, "frozen", "0" * 64),
                         "6fc830b06aa179606aca6e9b04cebed997ede721f3ec29dbaea642585847afe5")
        self.assertNotEqual(_spec_digest(copy, "frozen", "0" * 64),
                            _spec_digest(replace(copy, max_len=63), "frozen", "0" * 64))
        self.assertTrue(all(len(set(column)) == 3 for column in zip(*OUT_FILLS, strict=True)))
        with tempfile.TemporaryDirectory() as td:
            corpus = build_corpus(
                Path(td) / "corpus", families=(replace(copy, negative_witness_hex="0102a5"),),
                configs=(("gcc", "-O2", "controlled", "neg"),), salt="frozen",
            )
            ct, = corpus.tasks
            manifest = json.loads((corpus.private_root / "ground_truth_manifest.json").read_bytes())
            self.assertEqual(manifest["schema"], "w7_ground_truth_v2")
            row, = manifest["tasks"]
            self.assertEqual(row["spec_digest"], ct.task.binding.spec_digest)
            self.assertNotEqual(row["spec_digest"], hashlib.sha256(b"frozen:spec:byte_copy_cap64_v1:0:64").hexdigest())
            self.assertNotEqual(OBSERVATION_DIGEST, hashlib.sha256(b"frozen:obs:ret_and_out_len").hexdigest())
            witness, = row["known_differences"]
            self.assertEqual(witness["diverged_by_fill"], [False, True, True])
            self.assertTrue(witness["logical_difference"])
            self.assertTrue(witness["robust_difference"])
            paths = tuple(ct.public_dir / s.image_filename for s in ct.task.subjects)
            loader = _build_stripped_elf_loader(Path(td))
            binding = ct.task.binding
            for bad in (replace(binding, entry_pcs=(0, 0)),
                        replace(binding, observation_name="ret_and_out_len"),
                        replace(binding, observation_digest="0" * 64)):
                failed = _replay_input(loader, paths, bad, "0102a5")
                self.assertIsNotNone(failed.failure)
                self.assertFalse(failed.logical_difference)

    def test_difference_only_at_out_63_is_observed_even_on_empty_input(self) -> None:
        copy = next(f for f in FAMILIES if f.family_id == "memory_copy")
        # No returned-value difference and no differing bytes in the old projection.
        extra = copy.ref_c.replace("return n;", "out[63] = 0xff; return n;")
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaisesRegex(CorpusValidationError, "stripped positive pair"):
                build_corpus(
                    Path(td) / "corpus", families=(replace(copy, pos_c=extra, positive_inputs_hex=("",)),),
                    configs=(("gcc", "-O2", "controlled", "pos"),),
                )

    def test_recovered_entry_is_not_seeded_in_arm_cache(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            corpus = build_corpus(root / "corpus", families=FAMILIES[:1],
                                  configs=(("gcc", "-O2", "controlled", "neg"),))
            ct, = corpus.tasks
            # Deliberately impossible roots: the real indexer would reject --entry
            # for either, independently of any roots it discovers from the ELF.
            hidden = (0x1234ABCDFE01, 0x1234ABCDFE02)
            subjects = []
            for subj, pc, name in zip(ct.task.subjects, hidden, ("--help", "--entry"), strict=True):
                (ct.public_dir / subj.image_filename).rename(ct.public_dir / name)
                subjects.append(replace(subj, image_filename=name, entry_pc=pc))
            binding = replace(ct.task.binding, track=Track.RECOVERED_ENTRY, entry_pcs=hidden)
            task = replace(ct.task, subjects=tuple(subjects), track=binding.track, binding=binding)
            cache = root / "caches"
            report = run_blind_eval(corpus, CUSTOM_IR_BIN, cache, tasks=(replace(ct, task=task),), arms=(Arm.A,))
            self.assertEqual(report.index_failures, [])
            self.assertEqual(report.index_summary["subjects_indexed_ok"], 2)
            self.assertEqual(report.records_by_arm["A"][0].outcome, OutcomeKind.INCOMPLETE)
            for path in (cache / "arm_A" / task.task_id).iterdir():
                data = path.read_bytes()
                for pc in hidden:
                    for encoded in (str(pc).encode(), hex(pc).encode(), pc.to_bytes(8, "little")):
                        self.assertNotIn(encoded, data, path.name)

    def test_isolated_stream_boundaries_and_timeout(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            view, cache, probe = root / "view", root / "cache", root / "probe"
            view.mkdir(mode=0o700)
            (view / "cache").mkdir(mode=0o700)
            cache.mkdir(mode=0o700)
            subprocess.run(["gcc", "-x", "c", "-", "-o", str(probe)], check=True, input=b"""
#include <unistd.h>
int main(int argc, char **argv) {
    write(1, "abcd", 4);
    write(2, "efgh", 4);
    if (argc == 1) return 0;
    if (*argv[1] == 'c') { close(1); close(2); }
    pause();
}
""")
            result = _run_isolated(probe, [], view, cache, 5, max_output_bytes=4)
            self.assertEqual((result.returncode, result.stdout, result.stderr), (0, b"abcd", b"efgh"))
            for mode in ("open", "closed"):
                with self.assertRaises(subprocess.TimeoutExpired):
                    _run_isolated(probe, [mode], view, cache, 0.1, max_output_bytes=4)

    def test_isolated_arm_and_snapshot_bound_replay_and_verifiers(self) -> None:
        copy = next(f for f in FAMILIES if f.family_id == "memory_copy")
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            corpus = build_corpus(root / "corpus", families=(copy,),
                                  configs=(("gcc", "-O2", "controlled", "neg"),))
            ct, = corpus.tasks
            binding = ct.task.binding
            caches = root / "caches"
            # Check actual OS visibility, not an arm's self-reported accesses.
            private = corpus.private_root / "ground_truth_manifest.json"
            sibling = caches / "arm_A" / ct.task.task_id / "probe"
            (ct.public_dir / "not_public").write_text("extra", encoding="utf-8")
            probe = root / "probe"
            source = r"""
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
int main(int argc, char **argv) {
    char cwd[256];
    if (argc != 3 || !getcwd(cwd, sizeof cwd) || strcmp(cwd, "/task") ||
        getenv("HOME") || !access("/proc/self/root", F_OK) ||
        !access(PRIVATE, F_OK) || !access(SIBLING, F_OK) || !access("not_public", F_OK) ||
        !access("../private", F_OK) || !access("cache/probe", F_OK)) return 1;
    DIR *dir = opendir(".");
    if (!dir) return 2;
    unsigned images = 0;
    struct dirent *e;
    while ((e = readdir(dir))) {
        const char *name = e->d_name;
        if (!strcmp(name, ".") || !strcmp(name, "..") || !strcmp(name, "cache")) continue;
        struct stat st;
        if (stat(name, &st) || (st.st_mode & 0777) != 0400 || !chmod(name, 0600)) return 3;
        if (!strcmp(name, "public_task.json")) continue;
        if (!strstr(name, ".bin")) return 4;
        ++images;
    }
    closedir(dir);
    if (images != 2 || access("public_task.json", R_OK) || access("cache/cache_manifest.json", R_OK)) return 5;
    if (!strcmp(argv[2], "D")) return 37;
    if (!strcmp(argv[2], "E") || !strcmp(argv[2], "F")) {
        char noise[8192] = {0};
        int fd = argv[2][0] == 'E' ? 1 : 2;
        while (write(fd, noise, sizeof noise) > 0) {}
        return 38;
    }
    FILE *f = fopen("cache/probe", "wx");
    if (!f) return 6;
    fputs(argv[2], f);
    fclose(f);
    printf("%s 0102a5", argv[2]);
    return 0;
}
"""
            subprocess.run(
                ["gcc", "-x", "c", "-", "-o", str(probe), f'-DPRIVATE="{private}"', f'-DSIBLING="{sibling}"'],
                input=source, text=True, check=True,
            )

            def decode(raw: bytes) -> SubmittedResult:
                name, seed = raw.decode("ascii").split()
                arm = Arm(name)
                outcome, origin = {
                    Arm.A: (OutcomeKind.REPLAYED_DIFFERENCE, "none"),
                    Arm.E0: (OutcomeKind.REPLAYED_DIFFERENCE, "none"),
                    Arm.B: (OutcomeKind.PORTABLE_THEOREM, "independent_checker"),
                    Arm.C: (OutcomeKind.LIVE_THEOREM_ONLY, "live_kernel"),
                }[arm]
                return SubmittedResult(
                    task_id=ct.task.task_id, contract_version=binding.contract_version, arm=arm,
                    claimed_outcome=outcome, subject_sha256s=binding.subject_sha256s,
                    entry_pcs=binding.entry_pcs, domain_min_len=0, domain_max_len=64,
                    observation_name=binding.observation_name, observation_digest=binding.observation_digest,
                    spec_name=binding.spec_name, spec_digest=binding.spec_digest, is_total=True,
                    environment_policy=binding.environment_policy, address_guard_policy=binding.address_guard_policy,
                    lifting_policy=binding.lifting_policy, cache_arm_owner=arm, cache_task_id=ct.task.task_id,
                    proof_origin=origin, certificate_bytes=raw,
                    witness=PrivateWitness(seed, (("environment_policy", binding.environment_policy),), "out"),
                )

            verified = []

            def reject(paths, supplied, certificate):
                self.assertIs(supplied, binding)
                self.assertEqual(tuple(hashlib.sha256(p.read_bytes()).hexdigest() for p in paths),
                                 binding.subject_sha256s)
                self.assertTrue(all(p.parent != ct.public_dir and p.stat().st_mode & 0o777 == 0o400 for p in paths))
                verified.append(certificate)
                return VerificationResult(False, None, "not a proof", 8)

            report = run_blind_eval(
                corpus, CUSTOM_IR_BIN, caches, arms=(Arm.A, Arm.B, Arm.C, Arm.D, Arm.E, Arm.F, Arm.E0),
                driver=ArmDriver(probe, decode),
                verifier_fn=reject, live_verifier_fn=reject,
            )
            self.assertEqual(report.index_failures, [])
            self.assertEqual(verified, [b"B 0102a5", b"C 0102a5"])
            self.assertEqual(report.rejected_count, 2)
            result, = report.records_by_arm["A"]
            self.assertEqual(result.outcome, OutcomeKind.REPLAYED_DIFFERENCE)
            self.assertEqual(result.replay.diverged, (False, True, True))
            self.assertEqual(result.metrics.checker_work, 6)
            self.assertEqual(report.records_by_arm["E0"][0].replay, result.replay)
            for arm, failure in (("D", "driver_exit_37"), ("E", "driver_output_limit"), ("F", "driver_output_limit")):
                failed, = report.records_by_arm[arm]
                self.assertEqual(failed.outcome, OutcomeKind.INCOMPLETE)
                self.assertEqual(failed.incomplete_reason, IncompleteReason.DRIVER_FAILED)
                self.assertEqual(failed.first_failed_milestone, failure)
            self.assertEqual(report.arm_metrics["A"]["robust_replayed_discrepancy_rate"], 1.0)
            self.assertEqual(sibling.read_text(), "A")
            self.assertTrue(private.is_file())

            # The probe emits non-JSON. A failed Track 2 decode has no PCs
            # and must not be misreported as an incorrect recovery.
            recovered = replace(binding, track=Track.RECOVERED_ENTRY)
            task = replace(ct.task, track=recovered.track, binding=recovered)
            malformed = run_blind_eval(
                corpus, CUSTOM_IR_BIN, root / "malformed", tasks=(replace(ct, task=task),),
                arms=(Arm.A,), driver=ArmDriver(probe, json.loads),
            )
            rejected, = malformed.records_by_arm["A"]
            self.assertEqual(rejected.outcome, OutcomeKind.REJECTED)
            self.assertEqual(rejected.rejection_reason, "malformed_submission")

    def test_arm_driver_base_args_and_standalone_verifier_wiring(self) -> None:
        import struct

        with self.assertRaises(SchemaError):
            ArmDriver(CUSTOM_IR_BIN, None)
        with self.assertRaises(SchemaError):
            ArmDriver(CUSTOM_IR_BIN, json.loads, base_args=("bad\x00arg",))
        with self.assertRaises(SchemaError):
            ArmDriver(CUSTOM_IR_BIN, json.loads, pinned_output="yes")  # type: ignore[arg-type]
        with self.assertRaises(SchemaError):
            make_blind_equiv_driver(CUSTOM_IR_BIN, cache_dir_name="other")

        copy = next(f for f in FAMILIES if f.family_id == "memory_copy")
        with tempfile.TemporaryDirectory(prefix="r106c-drv-") as td:
            root = Path(td)
            corpus = build_corpus(
                root / "corpus", families=(copy,),
                configs=(("gcc", "-O2", "controlled", "pos"),),
            )
            ct, = corpus.tasks
            binding = ct.task.binding
            expected = f"{binding.subject_sha256s[0]}:{binding.subject_sha256s[1]}".encode("ascii")
            cert = struct.pack("<Q", len(expected)) + expected + b"proof-body"

            # Conflicting verifier/checker kwargs must fail fast.
            dummy_checker = root / "dummy"
            dummy_checker.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
            dummy_checker.chmod(0o700)
            noop_v = lambda _p, _b, _c: VerificationResult(False, None, "no", 1)
            for kwargs in (
                {"verifier_fn": noop_v, "checker_bin": dummy_checker},
                {"verifier_fn": noop_v, "expected_problem_builder": lambda _p, _b: b"x"},
                {"expected_problem_builder": lambda _p, _b: b"x"},
                {"live_verifier_fn": noop_v, "live_check_fn": noop_v},
            ):
                with self.subTest(kwargs=sorted(kwargs)):
                    with self.assertRaises(SchemaError):
                        run_blind_eval(corpus, CUSTOM_IR_BIN, root / "bad_kw", arms=(Arm.B,), **kwargs)

            # Compiled C probe verifies argv == ["/program", "blind-equiv", "--arm", <ARM>],
            # writes framed cert to cache/proof.cert, and prints w7_submission_v2 JSON.
            probe = root / "probe"
            probe_src = r"""
#include <stdio.h>
#include <string.h>
int main(int argc, char **argv) {
    if (argc != 4 || strcmp(argv[1], "blind-equiv") || strcmp(argv[2], "--arm")) return 11;
    const char *arm = argv[3];
    const char *outcome = "portable_theorem";
    const char *origin = "independent_checker";
    const char *emit_arm = arm;
    if (!strcmp(arm, "C")) { outcome = "live_theorem_only"; origin = "live_kernel"; }
    if (!strcmp(arm, "D")) { emit_arm = "A"; }
    FILE *f = fopen("cache/proof.cert", "wb");
    if (!f) return 12;
    fwrite(CERT_BYTES, 1, CERT_LEN, f);
    fclose(f);
    printf("{\"schema\":\"%s\",\"task_id\":\"%s\",\"contract_version\":\"%s\","
           "\"arm\":\"%s\",\"claimed_outcome\":\"%s\","
           "\"subject_sha256s\":[\"%s\",\"%s\"],\"entry_pcs\":[%llu,%llu],"
           "\"domain_min_len\":%d,\"domain_max_len\":%d,"
           "\"observation_name\":\"%s\",\"observation_digest\":\"%s\","
           "\"spec_name\":\"%s\",\"spec_digest\":\"%s\",\"is_total\":true,"
           "\"environment_policy\":\"%s\",\"address_guard_policy\":\"%s\","
           "\"lifting_policy\":\"%s\",\"cache_arm_owner\":\"%s\",\"cache_task_id\":\"%s\","
           "\"proof_origin\":\"%s\",\"certificate_path\":\"proof.cert\"}\n",
           SCHEMA, TASK_ID, CONTRACT, emit_arm, outcome,
           SHA0, SHA1, (unsigned long long)PC0, (unsigned long long)PC1,
           MINLEN, MAXLEN, OBS_NAME, OBS_DIG, SPEC_NAME, SPEC_DIG,
           ENV_POL, ADDR_POL, LIFT_POL, arm, TASK_ID, origin);
    return 0;
}
"""
            hex_c = "".join(f"\\x{b:02x}" for b in cert)
            subprocess.run(
                [
                    "gcc", "-x", "c", "-", "-o", str(probe),
                    f'-DCERT_BYTES="{hex_c}"',
                    f"-DCERT_LEN={len(cert)}",
                    f'-DSCHEMA="{SUBMISSION_SCHEMA}"',
                    f'-DTASK_ID="{ct.task.task_id}"',
                    f'-DCONTRACT="{binding.contract_version}"',
                    f'-DSHA0="{binding.subject_sha256s[0]}"',
                    f'-DSHA1="{binding.subject_sha256s[1]}"',
                    f"-DPC0={binding.entry_pcs[0]}",
                    f"-DPC1={binding.entry_pcs[1]}",
                    f"-DMINLEN={binding.requested_domain_min_len}",
                    f"-DMAXLEN={binding.requested_domain_max_len}",
                    f'-DOBS_NAME="{binding.observation_name}"',
                    f'-DOBS_DIG="{binding.observation_digest}"',
                    f'-DSPEC_NAME="{binding.spec_name}"',
                    f'-DSPEC_DIG="{binding.spec_digest}"',
                    f'-DENV_POL="{binding.environment_policy}"',
                    f'-DADDR_POL="{binding.address_guard_policy}"',
                    f'-DLIFT_POL="{binding.lifting_policy}"',
                ],
                input=probe_src, text=True, check=True,
            )

            checker = root / "checker.py"
            checker.write_text(
                f"#!/usr/bin/env python3\nimport sys\n"
                f"sys.exit(0 if sys.argv[1:] == ['lifted'] and sys.stdin.buffer.read() == {cert!r} else 5)\n",
                encoding="utf-8",
            )
            checker.chmod(0o700)

            def expected_builder(snaps: tuple[Path, ...], _b) -> bytes:
                h0 = hashlib.sha256(snaps[0].read_bytes()).hexdigest()
                h1 = hashlib.sha256(snaps[1].read_bytes()).hexdigest()
                return f"{h0}:{h1}".encode("ascii")

            driver = make_blind_equiv_driver(probe)
            self.assertEqual(driver.base_args, ("blind-equiv",))

            # Full standalone checker + trusted builder accepts arm B, rejects unconfigured live arm C,
            # and rejects cross-arm JSON on arm D.
            report = run_blind_eval(
                corpus, CUSTOM_IR_BIN, root / "caches_ok", arms=(Arm.B, Arm.C, Arm.D),
                driver=driver, checker_bin=checker, expected_problem_builder=expected_builder,
            )
            rec_b, = report.records_by_arm["B"]
            rec_c, = report.records_by_arm["C"]
            rec_d, = report.records_by_arm["D"]
            self.assertEqual(rec_b.outcome, OutcomeKind.PORTABLE_THEOREM)
            self.assertEqual(rec_b.metrics.checker_work, len(cert))
            self.assertEqual(rec_c.outcome, OutcomeKind.REJECTED)
            self.assertEqual(rec_c.rejection_reason, "live_kernel_rejected:live_verifier_unconfigured")
            self.assertEqual(rec_d.outcome, OutcomeKind.REJECTED)
            self.assertEqual(rec_d.rejection_reason, "malformed_submission")

            # Without expected_problem_builder, standalone verifier fails closed.
            no_builder = run_blind_eval(
                corpus, CUSTOM_IR_BIN, root / "caches_nobuilder", arms=(Arm.B,),
                driver=driver, checker_bin=checker,
            )
            rec_nb, = no_builder.records_by_arm["B"]
            self.assertEqual(rec_nb.outcome, OutcomeKind.REJECTED)
            self.assertEqual(rec_nb.rejection_reason, "checker_rejected:missing_trusted_expected_builder")

            # runner.py deducts submission.metrics.wall_seconds and work_units before sizing verifier.
            import time

            def _budget_driver(wall_val: float, work_val: int) -> ArmDriver:
                def _decode(_raw: bytes) -> SubmittedResult:
                    return SubmittedResult(
                        task_id=ct.task.task_id,
                        contract_version=binding.contract_version,
                        arm=Arm.B,
                        claimed_outcome=OutcomeKind.PORTABLE_THEOREM,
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
                        cache_arm_owner=Arm.B,
                        cache_task_id=ct.task.task_id,
                        proof_origin="independent_checker",
                        certificate_bytes=cert,
                        metrics=ResourceMetrics(wall_seconds=wall_val, work_units=work_val),
                    )

                return ArmDriver(probe, _decode, base_args=("blind-equiv",))

            from unittest import mock
            from tools.blind_eval import runner as runner_mod
            from tools.blind_harness.schema import ResourceMetrics

            work_builder_calls: list[int] = []
            work_zero = run_blind_eval(
                corpus, CUSTOM_IR_BIN, root / "caches_w0", arms=(Arm.B,),
                driver=_budget_driver(0.0, ct.task.max_work_units),
                checker_bin=checker,
                expected_problem_builder=lambda _p, _b: (work_builder_calls.append(1) or b"unexpected"),
            )
            self.assertEqual(work_builder_calls, [])
            rec_w0, = work_zero.records_by_arm["B"]
            self.assertEqual(rec_w0.outcome, OutcomeKind.REJECTED)
            self.assertEqual(rec_w0.rejection_reason, "resource_budget_exceeded")
            self.assertEqual(rec_w0.metrics.checker_work, len(cert))

            wall_builder_calls: list[int] = []
            wall_zero = run_blind_eval(
                corpus, CUSTOM_IR_BIN, root / "caches_t0", arms=(Arm.B,),
                driver=_budget_driver(ct.task.max_wall_seconds, 0),
                checker_bin=checker,
                expected_problem_builder=lambda _p, _b: (wall_builder_calls.append(1) or b"unexpected"),
            )
            self.assertEqual(wall_builder_calls, [])
            rec_t0, = wall_zero.records_by_arm["B"]
            self.assertEqual(rec_t0.outcome, OutcomeKind.REJECTED)
            self.assertEqual(rec_t0.rejection_reason, "resource_budget_exceeded")
            self.assertEqual(rec_t0.metrics.checker_work, 1)

            slow_checker = root / "slow_checker.py"
            slow_checker.write_text("#!/usr/bin/env python3\nimport time\ntime.sleep(5)\n", encoding="utf-8")
            slow_checker.chmod(0o700)
            real_factory = runner_mod.make_standalone_verifier
            captured: dict[str, float] = {}

            def _timing_factory(*args, **kwargs):
                captured["timeout_s"] = kwargs["timeout_s"]
                fn = real_factory(*args, **kwargs)

                def _timed(paths, b, c):
                    t0 = time.monotonic()
                    try:
                        return fn(paths, b, c)
                    finally:
                        captured["checker_elapsed"] = time.monotonic() - t0

                return _timed

            with mock.patch.object(runner_mod, "make_standalone_verifier", side_effect=_timing_factory):
                wall_short = run_blind_eval(
                    corpus, CUSTOM_IR_BIN, root / "caches_tshort", arms=(Arm.B,),
                    driver=_budget_driver(ct.task.max_wall_seconds - 0.25, 0),
                    checker_bin=slow_checker,
                    expected_problem_builder=expected_builder,
                )
            self.assertGreater(captured["timeout_s"], 0.0)
            self.assertLessEqual(captured["timeout_s"], 0.25)
            self.assertLess(captured["checker_elapsed"], 1.0)
            rec_ts, = wall_short.records_by_arm["B"]
            self.assertEqual(rec_ts.outcome, OutcomeKind.REJECTED)
            self.assertEqual(rec_ts.rejection_reason, "resource_budget_exceeded")
            self.assertEqual(rec_ts.metrics.checker_work, 1)

            # ArmDriver.pinned_output=True mounts a fresh PID-namespace /proc
            # containing only PID 1 and PID 2 (/program), never host PIDs.
            proc_probe = root / "proc_probe"
            subprocess.run(
                [
                    "gcc", "-x", "c", "-", "-o", str(proc_probe),
                ],
                input=r"""
#include <dirent.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
    if (access("/proc/self/fd", F_OK) != 0) return 19;
    if (getpid() != 2) return 20;
    int fd1 = open("/proc/1/cmdline", O_RDONLY);
    int fd2 = open("/proc/2/cmdline", O_RDONLY);
    if (fd1 < 0 || fd2 < 0) return 21;
    char b1[64] = {0}, b2[64] = {0};
    ssize_t n1 = read(fd1, b1, sizeof(b1) - 1);
    ssize_t n2 = read(fd2, b2, sizeof(b2) - 1);
    close(fd1);
    close(fd2);
    if (n1 <= 0) return 22;
    if (n2 <= 0 || strcmp(b2, "/program") != 0) return 23;
    DIR *d = opendir("/proc");
    if (!d) return 24;
    struct dirent *e;
    while ((e = readdir(d))) {
        char *end = NULL;
        long pid = strtol(e->d_name, &end, 10);
        if (*e->d_name && end && *end == '\0' && pid != 1 && pid != 2) { closedir(d); return 25; }
    }
    closedir(d);
    return 0;
}
""",
                text=True, check=True,
            )
            pinned_off = run_blind_eval(
                corpus, CUSTOM_IR_BIN, root / "caches_pin_off", arms=(Arm.B,),
                driver=ArmDriver(proc_probe, json.loads, pinned_output=False),
            )
            self.assertEqual(pinned_off.records_by_arm["B"][0].first_failed_milestone, "driver_exit_19")
            pinned_on = run_blind_eval(
                corpus, CUSTOM_IR_BIN, root / "caches_pin_on", arms=(Arm.B,),
                driver=ArmDriver(proc_probe, json.loads, pinned_output=True),
            )
            self.assertEqual(pinned_on.records_by_arm["B"][0].rejection_reason, "malformed_submission")
            self.assertTrue(make_blind_equiv_driver(probe, pinned_output=True).pinned_output)

    def test_unverifiable_overflow_owner_fails_closed(self) -> None:
        for overflow in (None, 0, os.geteuid()):
            self.assertFalse(ancestors_safe(Path.cwd(), os.geteuid(), overflow))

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
            self.assertEqual(parsed["schema"], "w7_report_v2")
            self.assertEqual(parsed["contract_version"], CONTRACT_VERSION)
            self.assertEqual(parsed["replay_policy"]["logical_min_divergences"], 1)
            self.assertEqual(parsed["replay_policy"]["robust_min_divergences"], 2)
            self.assertEqual(parsed["replay_policy"]["initial_out_hex"], [p.hex() for p in OUT_FILLS])
            self.assertEqual(parsed["corpus_tasks"], 96)
            self.assertEqual(parsed["index_summary"]["subjects_indexed_ok"], 1920)
            self.assertEqual(parsed["index_summary"]["subjects_indexed_fail"], 0)
            self.assertEqual(parsed["arm_metrics"]["A"]["time_median_s"], "inf")
            self.assertFalse(parsed["any_release_blocker"])


if __name__ == "__main__":
    unittest.main()
