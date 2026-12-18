#!/bin/sh
# Pre-review only. Keep the workspace certification run unfiltered.
set -eu
CDPATH='' cd -- "$(dirname -- "$0")/.."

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
cargo test --locked -p ir-cli --lib -- query_pc_selectors_round_trip immutable_boot_table_is_conditional
cargo test --locked -p ir-cli --test audit --test challenge --test inspect -- \
    blast_sites_respect_context flat_memory_return_hint inspection_and_boot_reject_repeated \
    option_diagnostics_are_specific cartridge_command_selectors
cargo test --locked -p ir-cli -p ir-sat --test eval --test link --test compare
cargo test --locked -p ir-runtime
if [ "$(uname -s):$(uname -m)" = Linux:x86_64 ]; then
    adapter_dir=$(mktemp -d)
    trap 'rm -rf -- "$adapter_dir"' EXIT
    gcc -std=c11 -O2 -Wall -Wextra -Werror tools/runtime/linux_ptrace_adapter.c -o "$adapter_dir/linux_ptrace_adapter"
    CUSTOM_IR_TEST_ADAPTER="$adapter_dir/linux_ptrace_adapter" cargo test --locked -p ir-cli --test runtime
    rm -rf -- "$adapter_dir"
    trap - EXIT
fi
# Run the full MCP target (including contract_matrix and binary compare)
# against the optimized CLI: the relational queries dominate debug runtime.
cargo test --locked --release -p ir-cli --test mcp
python3 -B -m unittest discover -s contracts/runtime
python3 -B -m unittest discover -s tools -p 'test_cert_round.py'
python3 -B -m unittest discover -s tools -p 'test_pseudo_scorecard.py'
