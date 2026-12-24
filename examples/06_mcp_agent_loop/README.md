# Demo 06: Scripted MCP Agent Loop

Drives `custom-ir mcp` over stdio JSON-RPC exercising `initialize` -> `tools/list` (verifying `find_symbols`, `query_function`, `decompile_pseudo`, `overlay_apply_batch`, `assumption_add`, `assumption_list`) -> `decompile_pseudo` -> `assumption_add` -> `assumption_list` -> `overlay_apply_batch`, asserting clean schema enforcement and zero silent epistemic upgrades.

Run via `examples/run_all.sh`.
