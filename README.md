# custom_ir

`custom-ir` lifts machine code into an intermediate representation (IR). Use it to
inspect a function, search a saved index, or check whether two functions produce
the same result under a stated contract. For example, two routines can return
zero while writing different bytes. [Demo 08](examples/08_simd_equivalence/)
checks the output buffer and replays the difference.

**Alpha.** The supported targets are ARM7TDMI (GBA ARM and Thumb), big-endian
VR4300 (N64, O32), and a user-mode x86-64 subset (ELF64 SysV and PE32+ Win64).
An index records what the analyzer could establish, not every possible behavior.
Live commands can run or modify a real target. They are not a sandbox.

## Build and inspect a function

Start in this repository. Use Git, a native linker and Rust 1.100.0
([rust-toolchain.toml](rust-toolchain.toml)). Cargo needs a **sibling checkout**
called `../sat_solver` even for the CLI. The solver runs in process; installing
Z3 or a `sat-solver` executable does not satisfy the path dependencies.

If the sibling is missing, set `SAT_SOLVER_REPOSITORY` to the URL of a mirror
that contains the [pinned commit](sat_solver.rev) and run these two commands
**only for a new checkout**:

```sh
git clone "$SAT_SOLVER_REPOSITORY" ../sat_solver
git -C ../sat_solver checkout --detach "$(sh tools/check_solver_pin.sh --print)"
```

The pin check exits silently on success. It rejects a different commit or a
dirty solver checkout. The first Cargo build needs registry access or a populated
cache. No ROM, emulator, external solver or theorem prover is needed here.

```sh
sh tools/check_solver_pin.sh
cargo build --locked --release -p ir-cli --bin custom-ir
ir=./target/release/custom-ir
"$ir" --version
"$ir" inspect --fixture thumb --format brief --summary-only
"$ir" verify --demo GetCameraCoords --sat --require exact-total --format json
```

Look for `IRPB v8, schema V34, qidx v15` in the version line and `Discovery` in
the brief. The last command checks a separate embedded Thumb function. Success
means exit 0 with `verdict: proved_equivalent`, `termination: Total` and
`premises: Closed` in the JSON. Add `--mutant` to see a counterexample (exit 1).
Use `"$ir" help COMMAND` for syntax, for example `"$ir" help compare`.

## Choose the question

| Question | Command | What the answer covers |
|---|---|---|
| What does the function do? | `inspect`, `elf`, `pe`, `n64` | Lifted IR, a brief, pseudocode or a slice. `--format pseudo-json` includes source PCs and accounting, not recovered source code. |
| Which bytes are there? | `read-bytes`, `disasm`, `search-image` | Mapped image bytes, not live process memory. Disassembly does not imply the lifter models the instruction. |
| Who calls or writes here? | `query`, `why`, `audit` | Indexed evidence, rejected inferences and selected checks. Some queries need the matching image. |
| What happens for these inputs? | `eval` | A bounded IR execution. `--mem ADDR=HEX` supplies writable bytes for one guest run. |
| Can this site be reached? | `check`, `challenge` | A selected observation. Add `--require-reachable` when a proof at an unreachable site should fail. |
| Does the implementation meet my spec? | `verify` | An explicit interface. `--require exact-total` rejects samples, partial proofs and conditional proofs. |
| Are two functions equivalent? | `compare` | Only the chosen observations and premises. Comparing a shared property can yield `Agreement`, which is weaker than `Equivalent`. |
| Can I use the lift in Lean? | `export-lean` | Lean definitions. `--with-semantics` adds an interpreter; the exporter does not run Lean or prove a theorem. |

### Build once, query repeatedly

These commands use a fresh directory. `--index-out` can replace a file;
`--write-query-cache` requires a new path. Keep the index alongside its cache.

```sh
work=$(mktemp -d)
"$ir" inspect --fixture thumb --index-all --index-out "$work/thumb.index.gz"
"$ir" query "$work/thumb.index.gz" --stats
"$ir" query "$work/thumb.index.gz" --write-query-cache "$work/thumb.qidx"
"$ir" query "$work/thumb.index.gz" --cache "$work/thumb.qidx" --list-functions --format json
```

The build reports function records and bytes. `--stats` counts functions;
`--unmodeled` lists functions with a local modeling gap. For indirect transfers,
`Exhaustive` excludes other targets under the recorded assumptions,
`Corroborated` gives candidates without excluding others, and `Open` leaves the
site unresolved. A trace only shows a run. See the [index guide](docs/wiki/analysis-index.html)
for reusable builds, linking and query limits. Use a fresh output directory for
file-backed builds: [managed workspace publication can fail after replacing an index](docs/round78_project_state.md#errors-mismatches-and-blind-spots-discovered).

### Compare a scalar and a vector implementation

On Linux x86-64 with `cc` and an assembler that accepts AVX2, use the same
`work` directory. The CLI lifts these routines rather than executing the ELF.

```sh
cc -nostdlib -no-pie -e scalar_add8 examples/08_simd_equivalence/kernels.s -o "$work/add.elf"
"$ir" compare --left-elf "$work/add.elf" --left-symbol scalar_add8 \
  --right-elf "$work/add.elf" --right-symbol avx2_add8 \
  --ram 0x100000:32 --ram 0x200000:32 --ram 0x300000:32 \
  --init-reg rdi:0x100000 --init-reg rsi:0x200000 --init-reg rdx:0x300000 \
  --init-reg mxcsr:0x1f80 --assume-default-mxcsr --observe ram --format json
```

Expect `Equivalent` with `trust: Conditional`. Here `--ram` maps shared symbolic
bytes at hexadecimal addresses with decimal lengths. Without `--axioms`, this
mode requires two x86-64 ELF64 inputs. `--observe ram` checks the final spans
and any explicit `--register` values, not the order of stores or an implicit
`rax` result. Replace `avx2_add8` with `avx2_add8_buggy` to get `Divergent`
(exit 1, `ReplayedCounterexample`): byte 31 differs. `Unknown` or an input error
exits 2. See [comparison modes and Lean](docs/wiki/verification-smt.html).

### Inspect your own image or a revision

- Use `elf FILE --symbol NAME --format pseudo` or `pe FILE --entry 0xPC`.
  Select a known entry when possible: the ELF entry is not necessarily `main`.
  x86-64 support includes selected SSE, AVX, AVX2 and FMA3 encodings. Each YMM
  register has two 128-bit cells: `xmm0` through `xmm15` hold the low halves,
  `ymm0h` through `ymm15h` the high halves. [ISA limits](docs/wiki/lifters.html).
- `n64 --fixture --format brief` needs no ROM. `n64 FILE` starts from the
  uncompressed boot mapping. RDRAM is mutable by default.
- `inspect --real DIR --symbol NAME` uses matching `pokeemerald.elf` and
  `pokeemerald.gba` files. With no directory, `--real` uses `POKEEMERALD_DIR`.
  For a raw cartridge, use `inspect --rom FILE --entry 0xPC --thumb` or `--arm`.
- Use `overlay` for names and notes. Use `patch init`, `add` and `verify` for
  fixed-length edits in a JSON patch file (`"format_version": 1`). `--patch`
  selects derived bytes; `patch export` writes a new binary. [Demo 07](examples/07_patch_revision_loop/)
  compares the base and revision, then changes and restores a live QEMU target.

## Agents and live execution

`"$ir" mcp --index "$work/thumb.index.gz"` serves newline-delimited JSON-RPC on
stdin/stdout. Bind an image at startup for tools such as `decompile_pseudo` or
`export_lean`. Listing a tool does not guarantee its inputs are bound. Check
`isError`, then decode `content[0].text` as JSON and inspect `truncated` before
parsing `output`. The default output limit is 64 KiB; `--max-output-bytes` caps
it at 4 MiB. In-memory revisions do not write files. Enable persistent writes
or live control only when needed. [MCP permissions and examples](docs/wiki/cli-mcp-examples.html).

For all nine demos use Linux x86-64, Bash, `cc` with GNU-compatible binutils,
Python 3, permission to trace a child, `qemu-x86_64` (user mode), and Lean 4
on `PATH`. The script starts local processes and QEMU GDB stubs. Run it on a
trusted host. It removes its temporary files on exit.

```sh
cargo build --locked --release -p ir-cli -p ir-linux-adapter -p ir-gdb-adapter
REQUIRE_ALL=1 ./examples/run_all.sh
```

Success ends with `All 9 showcase demos PASSED.` Without `REQUIRE_ALL=1`,
missing adapters, QEMU or Lean can cause skips. [Demo 09](examples/09_lean_export/)
checks a concrete Lean execution and rejects a wrong result. The crate pins
[Lean 4.35.0](crates/ir-lean/lean-toolchain); the certified host used 4.37.1.

Live GBA runs are separate. Set `MGBA_BUILD_DIR` to an mGBA CMake build with
`libmgba.so` and Make or Ninja compile flags, then build `-p ir-mgba-adapter`
with the same Cargo options. An explicitly empty value disables live linking.
The portable alpha build uses that setting. [Runtime and evidence limits](docs/wiki/runtime-adapters.html).

## How the crates fit

| Crates | Role |
|---|---|
| `ir-image`, `gba-image` | Check mappings, placement and the bytes available for decoding and numeric reasoning. |
| `lifters/arch-common`, `arch-gba`, `arch-mips`, `arch-x86` | Describe the machine and ABI. Lift instruction windows to L0 operations with byte provenance. |
| `ir-core`, `ir-eval`, `ir-cranelift` | Define and verify IR, interpret it, or compile eligible operations to native code. |
| `ir-passes`, `ir-analysis` | Build canonical L1 SSA under an observation contract. Record L2 evidence about values, frames, effects, types and calls. |
| `ir-index`, `ir-report` | Store and query image summaries; render briefs, dossiers and pseudocode without a solver dependency. |
| `ir-sat`, `ir-lean`, `ir-fuzz` | Check contracts and L3 summary applications, export proof material, and compare independent executions on generated IR. |
| `ir-protocol`, `ir-runtime`, `ir-linux-adapter`, `ir-gdb-adapter`, `ir-mgba-adapter` | Exchange machine state and observations, drive targets, journal events and compare runs. |
| `ir-workbench`, `ir-cli` | Bind images, indexes, proof claims and workspaces to CLI commands and MCP tools. |
| `gba-replay`, `emerald-save` | Replay mGBA observations and exercise save-sector and input examples. |

## Checks and releases

CI fetches dependencies before running `cargo test --locked --workspace` and
`cargo clippy --locked --workspace --all-targets -- -D warnings` offline. Some
Linux tests compile C fixtures. `cargo test --locked -p ir-lean -- --ignored`
runs the separate Lean checks. Z3 is an optional independent cross-check.

- [Project state, source references and known errors](docs/round78_project_state.md)
- [Offline wiki](docs/wiki/index.html) and [Linux alpha packaging and smoke tests](docs/wiki/readme-blueprint.html)
- [Format versions](versions.toml), [historical reports](REPORT.md), [measurements](PROFILE.md) and [milestones](docs/HISTORY.md)
