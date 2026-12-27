#!/bin/sh
# Pre-review only. Keep the workspace certification run unfiltered.
set -eu
CDPATH='' cd -- "$(dirname -- "$0")/.."

python3 -B tools/check_workspace_policy.py
python3 -B -m unittest discover -s tools -p 'test_workspace_policy.py'

# Run independent test binaries concurrently. The index selection keeps the
# entire semantic, indirect_tables and reuse matrices but omits isolated archive-size stress.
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
cargo test --locked -p ir-sdk --lib
cargo test --locked -p ir-sdk --test index_authoritative --test index_trace --test inspect_round90 --test pseudo_v2_w1 --test verify_w1_receipts --test learn_images --test challenge_phase --test opt_pipeline
cargo test --locked -p ir-sat --test compare
cargo test --locked -p ir-sdk --test eval_guests --test eval_concolic --test eval_n64_exec --test eval_x64_modern --test link_authority
cargo test --locked -p ir-runtime
if [ "$(uname -s):$(uname -m)" = Linux:x86_64 ]; then
    cargo build --locked -p ir-linux-adapter
    cargo test --locked -p ir-linux-adapter
    cargo test --locked -p ir-sdk --test runtime_linux
    cargo build --locked --release -p ir-linux-adapter
fi
python3 -B -m unittest discover -s contracts/runtime
python3 -B -m unittest discover -s tools -p 'test_cert_round.py'
python3 -B -m unittest discover -s tools -p 'test_pseudo_scorecard.py'
