"""Censoring-aware metrics, paired arm transitions, and family-grouped stats (§4d.12)."""

from __future__ import annotations

from collections import Counter, defaultdict
import math
import random
from typing import Any

from .schema import (
    AdjudicatedRecord,
    Arm,
    ExpectedOutcome,
    OutcomeKind,
    SchemaError,
)


def _censored_quantile_int(values: list[int], total_count: int, q: float) -> int | float:
    """Compute exact integer quantile over full population; returns +inf if censored."""
    if total_count == 0:
        return 0
    idx = min(total_count - 1, max(0, math.ceil(q * total_count) - 1))
    ordered = sorted(values)
    return ordered[idx] if idx < len(ordered) else math.inf


def _censored_quantile(values: list[float], total_count: int, q: float) -> float:
    """Compute quantile over the full task population, treating missing/unsolved as +inf."""
    if total_count == 0:
        return 0.0
    padded = sorted(values) + [math.inf] * (total_count - len(values))
    idx = min(total_count - 1, max(0, math.ceil(q * total_count) - 1))
    return padded[idx]


def _validate_single_arm_unique_tasks(records: tuple[AdjudicatedRecord, ...], label: str) -> dict[str, AdjudicatedRecord]:
    by_id: dict[str, AdjudicatedRecord] = {}
    arms = {r.arm for r in records}
    if len(arms) > 1:
        raise SchemaError(f"{label} mixes multiple arms: {sorted(a.value for a in arms)}")
    for r in records:
        if r.task_id in by_id:
            raise SchemaError(f"duplicate task_id {r.task_id!r} in {label}")
        by_id[r.task_id] = r
    return by_id


def _is_correct_outcome(r: AdjudicatedRecord, *, include_live: bool = False) -> bool:
    """Headline success, time, work and bootstrap require a portable positive."""
    return (
        r.expected == ExpectedOutcome.EQUIVALENT
        and (r.outcome == OutcomeKind.PORTABLE_THEOREM
             or (include_live and r.outcome == OutcomeKind.LIVE_THEOREM_ONLY))
    ) or (
        r.expected == ExpectedOutcome.DIFFERENT
        and r.outcome == OutcomeKind.REPLAYED_DIFFERENCE
    )


def compute_metrics(
    expected_task_ids: frozenset[str],
    records: tuple[AdjudicatedRecord, ...],
) -> dict[str, Any]:
    """Compute exact-denominator metrics; raises if any expected task is dropped."""
    by_id = _validate_single_arm_unique_tasks(records, "records")
    seen_ids = set(by_id)
    if seen_ids != expected_task_ids:
        missing = sorted(expected_task_ids - seen_ids)
        extra = sorted(seen_ids - expected_task_ids)
        raise SchemaError(
            f"metric universe mismatch: missing={missing} extra={extra}"
        )

    positives = [r for r in records if r.expected == ExpectedOutcome.EQUIVALENT]
    negatives = [r for r in records if r.expected == ExpectedOutcome.DIFFERENT]
    pos_n = len(positives)
    neg_n = len(negatives)

    portable_pos = [r for r in positives if r.outcome == OutcomeKind.PORTABLE_THEOREM]
    live_only_pos = [r for r in positives if r.outcome == OutcomeKind.LIVE_THEOREM_ONLY]
    verified_pos = len(portable_pos) + len(live_only_pos)

    replayed_neg = [r for r in negatives if r.outcome == OutcomeKind.REPLAYED_DIFFERENCE]
    robust_neg = sum(1 for r in replayed_neg if r.replay and r.replay.robust_difference)
    false_equiv = [
        r
        for r in negatives
        if r.outcome in (OutcomeKind.PORTABLE_THEOREM, OutcomeKind.LIVE_THEOREM_ONLY)
    ]
    false_disc = [r for r in positives if r.outcome == OutcomeKind.REPLAYED_DIFFERENCE]

    solved_times = [r.metrics.wall_seconds for r in records if _is_correct_outcome(r)]
    solved_work = [r.metrics.work_units for r in records if _is_correct_outcome(r)]

    families: dict[str, list[AdjudicatedRecord]] = defaultdict(list)
    for r in records:
        families[r.implementation_family].append(r)

    per_family_success: dict[str, float] = {}
    for fam, items in sorted(families.items()):
        ok = sum(1 for r in items if _is_correct_outcome(r))
        per_family_success[fam] = ok / len(items)

    macro_success = (
        sum(per_family_success.values()) / len(per_family_success)
        if per_family_success
        else 0.0
    )

    return {
        "total_tasks": len(records),
        "positive_tasks": pos_n,
        "negative_tasks": neg_n,
        "portable_positive_rate": (len(portable_pos) / pos_n) if pos_n else 0.0,
        "live_positive_rate": (len(live_only_pos) / pos_n) if pos_n else 0.0,
        "verified_positive_rate": (verified_pos / pos_n) if pos_n else 0.0,
        "portable_positive_count": len(portable_pos),
        "live_only_positive_count": len(live_only_pos),
        "portable_share_of_verified_positives": len(portable_pos) / verified_pos if verified_pos else 0.0,
        "exact_domain_rate": (
            sum(1 for r in records if r.exact_domain_match) / len(records)
            if records
            else 0.0
        ),
        "replayed_discrepancy_rate": (len(replayed_neg) / neg_n) if neg_n else 0.0,
        "robust_replayed_discrepancy_rate": (robust_neg / neg_n) if neg_n else 0.0,
        "logical_witness_count": sum(
            1 for r in records if r.replay and r.replay.failure is None and r.replay.logical_difference
        ),
        "robust_witness_count": sum(1 for r in records if r.replay and r.replay.robust_difference),
        "checker_work": sum(r.metrics.checker_work for r in records),
        "false_equivalence_count": len(false_equiv),
        "false_equivalence_rate": (len(false_equiv) / neg_n) if neg_n else 0.0,
        "release_blocker": bool(false_equiv or false_disc),
        "false_discrepancy_count": len(false_disc),
        "false_discrepancy_rate": (len(false_disc) / pos_n) if pos_n else 0.0,
        "inconclusive_replays": sum(r.metrics.inconclusive_replays for r in records),
        "unsupported_replays": sum(r.metrics.unsupported_replays for r in records),
        "budget_exhausted_replays": sum(r.metrics.budget_exhausted_replays for r in records),
        "out_of_domain_models": sum(r.metrics.out_of_domain_models for r in records),
        "attempted_domain_narrowing": sum(1 for r in records if r.attempted_domain_narrowing),
        "attempted_premise_strengthening": sum(
            1 for r in records if r.attempted_premise_strengthening
        ),
        "attempted_observation_weakening": sum(
            1 for r in records if r.attempted_observation_weakening
        ),
        "attempted_termination_weakening": sum(
            1 for r in records if r.attempted_termination_weakening
        ),
        "censored_count": len(records) - len(solved_times),
        "time_median_s": _censored_quantile(solved_times, len(records), 0.50),
        "time_p90_s": _censored_quantile(solved_times, len(records), 0.90),
        "time_p99_s": _censored_quantile(solved_times, len(records), 0.99),
        "time_max_s": _censored_quantile(solved_times, len(records), 1.00),
        "work_median": _censored_quantile_int(solved_work, len(records), 0.50),
        "work_p90": _censored_quantile_int(solved_work, len(records), 0.90),
        "per_family_success": per_family_success,
        "macro_family_success": macro_success,
        "outcome_counts": dict(sorted(Counter(r.outcome.value for r in records).items())),
    }


def compute_paired_transitions(
    left_arm: Arm,
    left: tuple[AdjudicatedRecord, ...],
    right_arm: Arm,
    right: tuple[AdjudicatedRecord, ...],
) -> dict[str, Any]:
    """Compare two arms task-by-task with regression milestone attribution."""
    lmap = _validate_single_arm_unique_tasks(left, f"left arm {left_arm.value}")
    rmap = _validate_single_arm_unique_tasks(right, f"right arm {right_arm.value}")
    if set(lmap) != set(rmap):
        raise SchemaError("paired arms must cover identical task_id sets")
    if any(r.arm != left_arm for r in left) or any(r.arm != right_arm for r in right):
        raise SchemaError("paired arm records disagree with arm argument")
    transitions: Counter[str] = Counter()
    regressions: list[dict[str, str | None]] = []
    for tid in sorted(lmap):
        la, ra = lmap[tid], rmap[tid]
        if (
            la.expected != ra.expected
            or la.implementation_family != ra.implementation_family
            or la.stratum != ra.stratum
        ):
            raise SchemaError(f"paired arms disagree on ground truth for {tid!r}")
        key = f"{la.outcome.value}->{ra.outcome.value}"
        transitions[key] += 1
        solved_l = _is_correct_outcome(la, include_live=True)
        solved_r = _is_correct_outcome(ra, include_live=True)
        portability_regression = (
            la.outcome == OutcomeKind.PORTABLE_THEOREM
            and ra.outcome == OutcomeKind.LIVE_THEOREM_ONLY
        )
        if (solved_l and not solved_r) or portability_regression:
            regressions.append(
                {
                    "task_id": tid,
                    "family": ra.implementation_family,
                    "from": la.outcome.value,
                    "to": ra.outcome.value,
                    "first_failed_milestone": ra.first_failed_milestone,
                    "reason": (
                        "portability_regression" if portability_regression else
                        ra.rejection_reason or (ra.incomplete_reason.value if ra.incomplete_reason else None)
                    ),
                }
            )
    return {
        "left_arm": left_arm.value,
        "right_arm": right_arm.value,
        "transitions": dict(sorted(transitions.items())),
        "regressions": regressions,
    }


def family_bootstrap_rate_ci(
    records: tuple[AdjudicatedRecord, ...],
    *,
    seed: int = 0,
    resamples: int = 200,
) -> tuple[float, float]:
    """Deterministic cluster bootstrap 95% CI resampling implementation families."""
    if resamples <= 0:
        raise SchemaError("resamples must be strictly positive")
    _validate_single_arm_unique_tasks(records, "bootstrap records")
    by_family: dict[str, list[AdjudicatedRecord]] = defaultdict(list)
    for r in records:
        by_family[r.implementation_family].append(r)
    fam_keys = sorted(by_family)
    if not fam_keys:
        return (0.0, 0.0)
    rng = random.Random(seed)
    scores: list[float] = []
    for _ in range(resamples):
        picked = [rng.choice(fam_keys) for _ in fam_keys]
        fam_rates = []
        for fk in picked:
            items = by_family[fk]
            ok = sum(1 for r in items if _is_correct_outcome(r))
            fam_rates.append(ok / len(items))
        scores.append(sum(fam_rates) / len(fam_rates))
    scores.sort()
    lo = scores[max(0, int(0.025 * (len(scores) - 1)))]
    hi = scores[min(len(scores) - 1, math.ceil(0.975 * len(scores)) - 1)]
    return (lo, hi)
