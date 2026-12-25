# Demo 06: Make an annotation through MCP

Run `./examples/run_all.sh` from the repository root. The script starts
`custom-ir mcp` with demo 01's ELF, index and temporary overlay. It grants
`--writable-overlay` so the client can save annotations.

After `initialize` and `notifications/initialized`, the client checks
`tools/list` for six names. It calls `decompile_pseudo`, adds assumption `a1`,
checks that `assumption_list` returns it, then adds `McpMode` through
`overlay_apply_batch`. Saving an assumption does not prove it.
