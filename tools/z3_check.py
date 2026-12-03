# /// script
# requires-python = ">=3.11"
# dependencies = ["z3-solver==4.15.3.0"]
# ///
"""Check a batch of SMT-LIB2 queries read from stdin with Z3.

Each query starts with a `; case NAME` line and ends in `(check-sat)`. Prints one
`NAME sat|unsat|unknown` line per query, in input order. Used by the deep
differential IR fuzzer (`crates/ir-fuzz/tests/oracles.rs`).
"""

import re
import sys

from z3 import Solver, Z3Exception


def main() -> int:
    prefix, *cases = re.split(r"^; case ", sys.stdin.read(), flags=re.MULTILINE)
    if prefix.strip():
        print("unexpected text before the first `; case` header", file=sys.stderr)
        return 2
    for case in cases:
        name, _, query = case.partition("\n")
        script, _, command = query.rstrip().rpartition("\n")
        if command != "(check-sat)" or not script:
            print(f"{name}: expected SMT assertions ending in (check-sat)", file=sys.stderr)
            return 2
        try:
            solver = Solver()
            solver.set(timeout=60_000)
            solver.from_string(script)
            status = solver.check()
        except Z3Exception as error:
            print(f"{name}: Z3 error: {error}", file=sys.stderr)
            return 2
        print(f"{name} {status}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
