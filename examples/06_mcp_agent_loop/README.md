# Demo 06: Scripted MCP agent loop (slim 12-tool contract)

Run `./examples/run_all.sh` from the repository root. The script starts
`custom-ir mcp` with demo 01's ELF, index, and temporary overlay, passing
`--writable-overlay` so presentation edits can be saved.

After `initialize` and `notifications/initialized`, the client:

1. Checks `tools/list` for the exact 12-tool surface (`find_symbols`,
   `query_index`, `disasm`, `read_image`, `inspect`, `explain_why`, `slice`,
   `annotate`, `eval`, `compare`, `check`, `patch`) and verifies compact
   `tools/list` JSON is at most 16,000 bytes.
2. Calls `find_symbols` (matching `sum_items`), `query_index`
   (`option="--list-functions"`), and `inspect` (`format="pseudo"`).
3. Uses `annotate` to add assumption `a1` (`action="assumption_add"`), confirm
   it appears via `action="assumption_list"`, and define enum `McpMode` via
   `action="batch"`. Saving an assumption or overlay record never turns it into
   a proof premise.
4. Verifies `custom-ir mcp --allow-live-runtime` is rejected cleanly. Live
   runtime execution is not served over MCP.
