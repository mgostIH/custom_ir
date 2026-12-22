# Demo 06: Scripted MCP Agent Loop

Drives `custom-ir mcp` over stdio JSON-RPC exercising `initialize` -> `tools/list` -> `find_symbols` / `query_function` -> `decompile_pseudo` -> `overlay_apply_batch` -> `workspace_status` -> `assumption_add` / `assumption_list`, asserting clean schema enforcement and zero silent epistemic upgrades.

Run via `examples/run_all.sh`.
