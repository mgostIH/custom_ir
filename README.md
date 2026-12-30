# custom_ir

`custom-ir` lifts machine code into an intermediate representation (IR). The
primary API and workflow is the safe Rust crate [`crates/ir-sdk`](crates/ir-sdk/README.md)
(`#![forbid(unsafe_code)]`) together with its compiled Rust examples
(`01_inspect_and_annotate` through `15_simd_utf8_equivalence`). The thin
`custom-ir` launcher builds and queries indexes (`index`), audits traces
(`trace-audit`), renders pseudocode (`pseudo`), and checks installed packages
(`self-test`). Legacy CLI subcommands and the MCP server were retired in Round 90.

**Alpha.** The supported targets are ARM7TDMI (GBA ARM and Thumb), big-endian
VR4300 (N64, O32), and a user-mode x86-64 subset (ELF64 SysV and PE32+ Win64).
An index records what the analyzer could establish, not every possible behavior.
Live sessions can run or modify a real target. They are not a sandbox.

## Build and inspect a function

Start in this repository. Use Git, a native linker, and Rust 1.100.0
([rust-toolchain.toml](rust-toolchain.toml)). Cargo needs a **sibling checkout**
called `../sat_solver` even for the launcher. The solver runs in process;
installing Z3 or a `sat-solver` executable does not satisfy the path
dependencies.

If the sibling is missing, clone it beside this checkout at the
[pinned commit](sat_solver.rev) (**only for a new checkout**):

```sh
git clone "${SAT_SOLVER_REPOSITORY:-https://github.com/mgostIH/sat_solver.git}" ../sat_solver
git -C ../sat_solver checkout --detach "$(sh tools/check_solver_pin.sh --print)"
```

The pin check exits silently on success. It rejects a different commit or a
dirty solver checkout. The first Cargo build needs registry access or a populated
cache. No ROM, emulator, external solver, or theorem prover is needed here.

```sh
sh tools/check_solver_pin.sh
cargo test --locked --offline -p ir-sdk
cargo run --locked --offline -p ir-sdk --example 01_inspect_and_annotate
cargo build --locked --release -p ir-cli --bin custom-ir
ir=./target/release/custom-ir
"$ir" --version
"$ir" index elf tests/fixtures/link/host.elf --index-out /tmp/host.index.gz
"$ir" pseudo tests/fixtures/link/host.elf host_fill --format json
"$ir" self-test compare-ram
```

See [`crates/ir-sdk/README.md`](crates/ir-sdk/README.md) and
[`crates/ir-sdk/API.md`](crates/ir-sdk/API.md) for the SDK quickstart, feature
flags, compile-time soundness guarantees, and Rust examples. Remove
`--offline` on a first build without a populated Cargo cache.

`--version` prints `custom-ir 0.1.0 (IRPB v8, schema V34, qidx v15)`.
Live adapters negotiate IRPB v9 separately for dynamic code observations.
SDK proof scripts retain the separate `custom-ir-theorem-cert-v1` profile.
Examples 11, 12, 14 and 15 also export `custom-ir-symbolic-theorem-cert-v3r3`
and replay it in the standalone, solver-free `ir-cert-check` executable.

Look for `format_version: 3` in `pseudo --format json` and exit `0` from
`self-test compare-ram`. Add `--mutate` to see a replayed one-byte difference
(exit `1`). Run `"$ir" help COMMAND` for syntax.

## Thin launcher commands

| Command | Role |
|---|---|
| `index <elf\|pe\|gba\|n64> ...` or `index --query INDEX ...` | Build, replay, or query a V34/QIDX v15 image index through `ir-sdk`. |
| `trace-audit INDEX TRACE [--format text\|json]` | Check a captured trace against its image index. |
| `pseudo IMAGE SELECTOR [--format text\|json] [--strict] [--zoom SPEC]` | Render pseudocode as text or JSON v3, optionally zoomed to selected blocks. |
| `self-test SCENARIO` | Verify an installed package without Cargo or a checkout (`compare-ram [--mutate]`, `export-lean [--out FILE] [--check]`, `linux-adapter ELF`, `gdb-adapter ELF IP:PORT`, `mgba-adapter-stub`, `all [ELF [IP:PORT]]`). |

All other workflows (overlay edits, DWARF/C-header import proposals, patch
impact, `why`/`diff`/`audit`, `verify`, `compare`, `check`, `concolic`, `eval`,
`learn`, `challenge`, `opt`, `standalone`, `export-lean`, dynamic snapshots, and
live `Session<T, Linux|Gdb|Mgba>`) live directly in `ir-sdk` and its owning
crates.

## Examples and smoke tests

`examples/run_all.sh` runs the thin-launcher smoke checks (`index`, `pseudo`
JSON v3, `self-test`), `ir-sdk`'s live QEMU patch test when available, and all
thirteen compiled `crates/ir-sdk` examples (`01`..`13`).

```sh
cargo build --locked --release -p ir-cli -p ir-linux-adapter -p ir-gdb-adapter
REQUIRE_ALL=1 ./examples/run_all.sh
```

Success ends with `All 4 launcher/QEMU checks and 13 ir-sdk examples PASSED.`
Examples 11–13 need an x86-64 ELF compiler (`CC`); 11 expects the register
allocation tested with GCC 16, and 13 needs Linux x86-64 and `ir-linux-adapter`.
Without `REQUIRE_ALL=1`, missing adapters, QEMU, or Lean can cause skips. Live
Emerald replay in `09_emerald_rtc_gameplay` stays separate (set
`POKEEMERALD_DIR`, `MGBA_BUILD_DIR`, and `CUSTOM_IR_REQUIRE_LIVE=1` to require
it). The Lean crate pins [Lean 4.35.0](crates/ir-lean/lean-toolchain).

Live GBA runs are separate. Set `MGBA_BUILD_DIR` to an mGBA CMake build with
`libmgba.so` and Make or Ninja compile flags, then build `-p ir-mgba-adapter`
with the same Cargo options. An explicitly empty value disables live linking.
The portable alpha build uses that setting.

## How the crates fit

| Crates | Role |
|---|---|
| `ir-image`, `gba-image` | Check mappings, placement, ELF/PE auth certificates, and bytes available for decoding and numeric reasoning. |
| `lifters/arch-common`, `arch-gba`, `arch-mips`, `arch-x86` | Describe the machine and ABI. Lift instruction windows to L0 operations with byte provenance. |
| `ir-core`, `ir-eval`, `ir-cranelift` | Define and verify IR, interpret it, or compile eligible operations to native code. |
| `ir-passes`, `ir-analysis` | Build canonical L1 SSA under an observation contract. Record L2 evidence about values, frames, effects, types, calls, and snapshots. |
| `ir-index`, `ir-report` | Store and query image summaries; render briefs, dossiers, and verified `pseudo v2` AST projections (JSON v3, zoom, strict text) without a solver dependency. |
| `ir-sat`, `ir-lean`, `ir-fuzz` | Check contracts, L3 summary applications, parametricity, and symbolic state-machine learning; export Lean material; fuzz across independent oracles. |
| `ir-protocol`, `ir-runtime`, `ir-linux-adapter`, `ir-gdb-adapter`, `ir-mgba-adapter` | Exchange machine state and observations, drive targets, journal events, and compare runs. |
| `ir-workbench` | Bind images, indexes, proof claims, publication/re-admission, learning, challenges, traces, and workspaces. |
| `ir-sdk` | Primary typed Rust API (`#![forbid(unsafe_code)]`): target/revision markers, sealed proof tokens, scoped workspaces, `pseudo v2`, `learn`, `challenge`, `opt`, concolic exploration, Lean export, frozen snapshots, and `Session<T, Linux\|Gdb\|Mgba>`. |
| `ir-cli` | Thin `custom-ir` launcher (`ir-sdk` only, no library target). |
| `gba-replay`, `emerald-save` | Replay mGBA observations and exercise save-sector and input examples. |

## Checks and docs

- [Documentation index](docs/INDEX.md)
- [Round 90 contracts](docs/rounds/R90-contracts.md) and [inventory](docs/rounds/R90-inventory.md)
- [Format versions](versions.toml)
- [Archived reports & history](docs/archive/) (`REPORT.md`, `PROFILE.md`, `HISTORY.md`, `round78_project_state.md`)
- [Offline wiki](docs/wiki/index.html) (historical reference; may lag Round 90)
- Licensed under [Apache-2.0](LICENSE) (see [NOTICE](NOTICE)).
