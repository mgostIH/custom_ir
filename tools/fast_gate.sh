#!/bin/sh
# Pre-review only. Keep the workspace certification run unfiltered.
set -eu
CDPATH='' cd -- "$(dirname -- "$0")/.."

# Run independent test binaries concurrently. The index selection keeps the
# entire semantic and reuse matrices but omits isolated archive-size stress.
analysis=
index=
cleanup() {
    trap - INT TERM EXIT
    for pid in "$analysis" "$index"; do
        if [ -n "$pid" ]; then
            kill "$pid" 2>/dev/null || :
            wait "$pid" 2>/dev/null || :
        fi
    done
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
cargo test --locked -p ir-analysis -p ir-report --lib --test pseudo &
analysis=$!
status=0
cargo test --locked -p ir-index --lib -- \
    --skip the_header_preflight_agrees_with_the_writer \
    --skip linked_dispatch_record_budget_covers_full_width_tables_and_entry_witnesses \
    --skip optional_via_call_evidence_never_blocks_publication \
    --skip capped_call_arguments_remain_marked_after_index_round_trip &
index=$!
wait "$index" || status=$?
index=
wait "$analysis" || status=$?
analysis=
trap - INT TERM EXIT
[ "$status" = 0 ] || exit "$status"
cargo test --locked -p ir-cli --test mcp -- contract_matrix::
python3 -B -m unittest discover -s contracts/runtime
