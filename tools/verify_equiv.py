# /// script
# requires-python = ">=3.11"
# dependencies = ["z3-solver==4.15.3.0"]
# ///
"""Check IR translation equivalence with `uv run tools/verify_equiv.py`."""

import re
import subprocess
import sys
from pathlib import Path

from z3 import Solver, Z3Exception, sat, unknown, unsat

ROOT = Path(__file__).resolve().parents[1]
# Keep expectations independent of the emitter, including the required SAT controls.
EXPECTED = {
    "arm-single": unsat,
    "thumb-single": unsat,
    "arm-diamond": unsat,
    "thumb-diamond": unsat,
    "branch-state": sat,
    "dereference-address": sat,
    "dereference-state": sat,
    "host-state": unsat,
    "host-delayed-write": sat,
    "host-stale-read": sat,
    "mem-normal": unsat,
    "mem-precise": unsat,
    "mem-missing-fault-snapshot": sat,
    "call-suspension": unsat,
    "call-clobber": sat,
    "trap-sink": unsat,
    "trap-sink-ignored-hot-use": sat,
    "canonical-shared": unsat,
    "self-borrow-in": sat,
}


def queries(output: str) -> dict[str, str]:
    prefix, *cases = re.split(r"^; case ", output, flags=re.MULTILINE)
    if prefix.strip():
        raise ValueError("unexpected output before the first SMT query")
    result = {}
    for case in cases:
        name, _, query = case.partition("\n")
        if name not in EXPECTED:
            raise ValueError(f"unexpected SMT case: {name!r}")
        if name in result:
            raise ValueError(f"duplicate SMT case: {name}")
        result[name] = query
    if missing := EXPECTED.keys() - result.keys():
        raise ValueError(f"missing SMT cases: {', '.join(sorted(missing))}")
    return result


def prove(name: str, query: str) -> None:
    # Load the actual generated clauses, then perform the exported check via Z3's API.
    script, _, command = query.rstrip().rpartition("\n")
    if command != "(check-sat)" or not script:
        raise ValueError(f"{name}: expected SMT assertions ending in (check-sat)")
    try:
        solver = Solver()
        solver.set(timeout=15_000)
        solver.from_string(script)
        status = solver.check()
    except Z3Exception as error:
        raise ValueError(f"{name}: Z3 error: {error}") from error
    if status == unknown:
        raise ValueError(f"{name}: Z3 returned unknown: {solver.reason_unknown()}")
    expected = EXPECTED[name]
    if status != expected:
        detail = (
            f"\ncounterexample:\n{solver.model()}" if status == sat else ""
        )
        raise ValueError(f"{name}: expected {expected}, got {status}{detail}")
    print(f"{name}: {status}")


def main() -> int:
    try:
        emitted = subprocess.run(
            ["cargo", "run", "--quiet", "-p", "ir-passes", "--example", "equiv_suite"],
            cwd=ROOT,
            stdout=subprocess.PIPE,
            text=True,
            check=True,
        ).stdout
        for name, query in queries(emitted).items():
            prove(name, query)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"equivalence verification failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
