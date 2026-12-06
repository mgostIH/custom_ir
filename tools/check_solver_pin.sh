#!/bin/sh
# Verify an offline sibling checkout, or print the validated pin for CI checkout.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
rev=$(cat "$root/sat_solver.rev")
case $rev in *[!0-9a-f]*|'') echo 'invalid sat_solver.rev' >&2; exit 1;; esac
[ "${#rev}" = 40 ] || { echo 'expected a full solver commit SHA' >&2; exit 1; }
if [ "${1:-}" = --print ]; then printf '%s\n' "$rev"; exit; fi
solver=${1:-"$root/../sat_solver"}
actual=$(git -C "$solver" rev-parse --verify HEAD)
[ "$actual" = "$rev" ] || { echo "sat_solver: expected $rev, found $actual" >&2; exit 1; }
status=$(git -C "$solver" status --porcelain --untracked-files=normal)
[ -z "$status" ] || { echo 'sat_solver: dirty checkout' >&2; exit 1; }
