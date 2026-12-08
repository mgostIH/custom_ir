# Runtime contract packs

`sysv.jsonl` covers Linux x86-64 C, libstdc++ and Rust runtime imports;
`win64.jsonl` covers Windows x64 CRT and MSVC C++ runtime imports. Neither
pack is enabled by default. A match is an assumption about the bound
implementation, not a check of library bytes. Review each entry's `evidence`
before using it. Rows that depend on the pack are marked `declared-contract`.

```sh
custom-ir elf image.elf --index-all --index-out image.index
python3 contracts/runtime/make_project.py image.index contracts/runtime/sysv.jsonl image.project
custom-ir elf image.elf --index-all --project image.project --index-out image.runtime.index
```

For PE, use `custom-ir pe` and `win64.jsonl`. Keep the same loader
`--base` (and analysis flags) on both runs: the project is bound to the
image SHA-1 and records addresses for that placement. The generator needs
Python 3 only, creates a new project directory, and reports the number of
matched bindings. It does not declare unbound imports, local symbols, PE
delay-load slots or ordinals without an explicit match.

The first JSONL object is `{"version":1,"isa":"x86","abi":"sysv"}` or
its `win64` counterpart. Each following object is a project
`CalleeContract` without `address`, plus an exact, case-sensitive `symbol`.
Win64 entries also need `dlls`, a list of lowercase exact DLL names or
prefixes ending in `*`; both the symbol and a DLL pattern must match.

`reads`, `writes` and `must_write` name register IDs. Returning entries
allow all modeled ABI-volatile registers to change; the index models the
machine return's stack adjustment separately. `memory_reads` and
`memory_writes` are `"none"`, `"unknown"` or `{"ranges":[...]}`; a
`{"walk":7}` range covers a forward walk starting at the entry value of
register 7. A relative range such as `{"register":7,"start":0,"end":8}`
covers bytes at offsets 0 through 7. Unbounded lengths use walks, not a
guessed byte count. Allocation entries exclude allocator-private state
and unpublished fresh storage, but account for accesses through existing
allocation pointers. Returning Win64 entries include reads and writes to
the 32-byte caller-allocated home area. `noreturn` excludes only the normal
continuation; throwing and termination helpers leave memory effects unknown.
