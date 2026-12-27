# Round 90 Frozen Shared Contracts

**Baseline:** `custom_ir` `b29a11611078636c206b898c894772561fcb89bd`, `sat_solver` `eb4374daaa543ef9674ac3704e9c1b9ed370de5b` (read-only).

All three implementation arms (A, B, C) and the Helium integration lane program against these five shared contracts. Every semantic operation lives once in its owning crate; `ir-sdk` provides typed orchestration, never a generic JSON command bus.

Four axes remain strictly separate throughout:
- **Semantic identity** (image digest + target/ABI + placement + lift/analysis policy + `BodyId` / `SnapshotKey`)
- **Workspace generation** (persistent project/index build generation)
- **Presentation revision** (mutable overlay names, comments, display types, layout state)
- **Runtime execution epoch** (live debugger / emulator step or session epoch)

---

## 1. Index Contract (Arm A)
- **Request:** typed `IndexBuildRequest` carrying admitted image/module input (ELF, linked ELF, PE, GBA, or N64), explicit roots/policy options, linked export references, optional project binding, and worker count.
- **Pipeline ownership (respecting `tools/check_workspace_policy.py`):**
  - Raw ELF/PE authentication and load metadata -> `ir-image`
  - Callback partition authority, SCC conflict exclusion, archive encoding, deterministic compression, and replay -> `ir-index`
  - Discovery scheduling, SAT resolver composition, project/image binding, and `trace-audit v2` / `trace-diff` orchestration -> `ir-workbench::index_build` and `ir-workbench::trace`
  - Public typed entrypoints -> `ir-sdk::index` (replaces the old narrower `ir-sdk/src/index.rs` builder completely in W2)
- **Result:** `(IndexArtifact, IndexProfile, ReplayStats, Diagnostics)` with a nonempty `IndexProfile` and deterministic cold/warm reuse. V34 index and QIDX v15 bytes remain unchanged.

## 2. Inspection & `pseudo v2` Contract (Arm B)
- **Subject:** immutable admitted subject (`Program`, `Revision`, or `FrozenCode`) carrying canonical `BodyId`, owner, and context via `ir-analysis::body::BodyTable` projections (`FrozenLift::discovery()` + explicitly empty immutable-data view for frozen snapshots; never fabricate a static index contract for generated code).
- **AST representation (`ir-report::pseudo`):**
  - Arena-backed `DecompFunc { subject, nodes, expressions, root, provenance, diagnostics }` built directly over `plan.rs` (no second recovery engine, no `ir-decompiler` crate).
  - Many-to-many `ProvenanceMap` (`Node <-> Site/Value/PC` + original disposition).
  - `DecompVerifier` extending `plan.rs` checks (closed-loop ownership, edge/arity/width/parallel-bind/observable-effect/proof-subject invariants).
  - Checked AST edits (`edit.rs`) with strict invalidation: name/comment -> presentation only; type/field/enum -> affected recovery; verified constant/site -> dependent folding/accounting; verified CFG pruning -> new prepared body/identity; image/revision change -> new semantic subject. Deserialized `ProofAuthority` is never accepted as suppression authority.
  - Multi-backedge natural loops grouped by header preserving each latch's parallel bindings; irreducible multi-entry SCCs stay explicit labeled/goto regions (no side-effecting block duplication).
  - `PSEUDO_JSON_VERSION = 2` (bumped atomically by Helium at W2 join with `versions.toml` and `check_workspace_policy.py`): real AST nodes, expression refs, provenance, boundary edges, explicit proof status (`Unattempted` / `Incomplete` / `Proved` / `Conditional` / `Disproven`), and diagnostics. `Disproven` requires a replayable witness.
  - Byte-exact strict renderer retained (`0` strict SHA-256 mismatches on `tools/pseudo_scorecard.py`).

## 3. Verification Contract (Arm C)
- **Request:** typed verification / compare / check / concolic / eval / lean / learn / opt / challenge request over explicit semantic subjects and contracts (no CLI flag strings or JSON envelopes).
- **Pipeline ownership:**
  - Solver/SAT/parametricity/symbolic state-machine learner -> `ir-sat` (`spec`, `machine`)
  - Receipt publication/re-admission, proof DAG/evidence admission, challenge pre-effect binding, reset-contract & admitted-image learner orchestration -> `ir-workbench::claim`, `ir-workbench::evidence`
  - Typed orchestration -> `ir-sdk::{verify, compare, check, concolic, eval, lean, live, learn, opt, standalone, challenge}`
- **Result:** sealed decision types with explicit premises, provenance, evidence, and replayable concrete witnesses. Receipt v5 and IRPB v8 stay byte-unchanged.

## 4. Presentation Contract (Arms A, B & Helium)
- Presentation overlays (names, comments, display types, collapsed regions, zoom selections) hold a separate presentation revision and bind to immutable semantic identity (`BodyId` / `SnapshotKey`).
- Stale or wrong-body proof annotations are rejected; live rename/comment/zoom operations never re-lift or rediscover the binary.
- Legacy MCP server and transport are retired completely in W1 (zero active MCP code, startup paths, tests, demos, or release checks).

## 5. Thin Launcher Contract (`crates/ir-cli`) (Arm C + A/B leaves)
- Binary crate only (`custom-ir`, no `src/lib.rs`), `<= 3,000` production LOC, direct workspace dependency: **`ir-sdk` only** (inheriting `live`, `lean`, `gba-replay` via default features).
- Subcommands strictly limited to:
  - `--version` / `--help`
  - `index` (`src/launch_index.rs`, Arm A)
  - `trace-audit INDEX TRACE` (`src/launch_index.rs`, Arm A)
  - `pseudo IMAGE SELECTOR` (`src/launch_inspect.rs`, Arm B — strict, JSON v2, zoom)
  - `inspect IMAGE SELECTOR` (`src/launch_inspect.rs`, Arm B — quick IR/CFG/disasm/bytes)
  - `self-test SCENARIO` (`src/main.rs` / `src/self_test.rs`, Arm C — installed-tarball smoke without Cargo or source checkout)
- No legacy fallback dispatch, no `ir-cli-old`, no `ir-sdk::legacy`, and no generic JSON command bus.

---

## Rebalanced Ownership Split
To keep Arm C off the critical path while preserving zero file overlap:
- **Arm A (`Astra 6.3 Max`, `../custom_ir-r90a`):** `ir-index/**`, `ir-image/**`, `ir-workbench/src/{index_build*,workspace/**,trace*}`, `ir-sdk/src/{index*,workspace.rs,patch.rs,target.rs}`, `ir-sdk/tests/{index_*,inspect_index_patch.rs}`, `tools/{cert_round.py,test_cert_round.py,profile_index.py}`, `contracts/runtime/**`; W2: `ir-cli/src/launch_index.rs`.
- **Arm B (`Astra 6.3 Max`, `../custom_ir-r90b`):** `ir-analysis/**`, `ir-report/**`, `ir-sdk/src/{inspect/**,frozen.rs,program.rs,view.rs,options.rs}`, `ir-sdk/tests/{pseudo_*,report_*,dynamic_materialize.rs}`, `tools/{pseudo_scorecard.py,test_pseudo_scorecard.py}`; W2: `ir-cli/src/launch_inspect.rs`.
- **Arm C (`Astra 6.3 Max`, `../custom_ir-r90c`):** `ir-sat/**`, `ir-workbench/src/{claim*,evidence*,eval_status.rs,frames.rs}`, `ir-sdk/src/{check,compare,concolic,eval,lean,live,verify,learn,opt,standalone,challenge}*`, `ir-cli/**` (except A/B's 2 W2 leaves), `ir-sdk/tests/{verify_*,eval_*,live_*,authority_*,r88_authority.rs,learn_*}`.
- **Helium (integrator + optional `Helium XHigh` sibling):** workspace & crate `Cargo.toml`s, `Cargo.lock`, `ir-sdk/src/{lib.rs,prelude.rs}`, `ir-workbench/src/lib.rs`, `versions.toml`, `tools/check_workspace_policy.py`, `examples/**`, `tools/{release_package.py,release_smoke.py,test_release_tools.py,fast_gate.sh,bench_emerald.py,diff_mgba.py}`, `.github/workflows/**`, `docs/{archive/**,rounds/R90*.md,INDEX.md}`, `crates/ir-sdk/{API.md,README.md}`.
