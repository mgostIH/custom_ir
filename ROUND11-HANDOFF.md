# Round 11 Handoff: Blind Loop Bounds & Symbolic White-Box State-Machine Recovery

## Context & Starting State
Round 10 (`86c8346acc`, Rust freeze `e50b6ecc64`) passed independent verification with **zero soundness bugs**, **1,237 passed / 0 failed / 28 ignored**, byte-identical SM64 and Emerald full-ROM indexes at roughly half the peak RSS (SM64: 31.6 s / 335 MiB; Emerald: 80.7 s / 504 MiB, 0/15,913 failures), and working cutpoint Houdini (`FindTaskIdByFunc`, `CalculateChecksum`, `CreateTask`, and unseen `FuncIsActiveTask`) + parameter-table corroboration (`0x802a3e30` → 6 targets) + finite-alphabet `custom-ir learn`.

Live blind reverse-engineering tests on Pokémon Emerald and Super Mario 64 exposed two high-leverage gaps that separate "works under hand-supplied hints" from "genuinely effortless in blind RE":

1. **Track B (`check` on loops):**
   - Running blind on Emerald's `GetTaskCount --private-stack --ram --assert 'return:r0 <= 16'` returned `UNKNOWN`. The loop initializes `count = 0, i = 0` and conditionally increments `count` while `i < 16`, so the needed invariant is **`count <=u i`**. `crates/ir-sat/src/check/induction.rs` currently only generates strict `Less(a, b)` (`a <u b`), which fails initiation (`0 < 0` is false).
   - `check --bounds` (`crates/ir-sat/src/symabs.rs`) currently stops with `NotProjected` on `Encode::Loop`. In blind RE, you often don't yet know whether a loop returns `<= 15`, `<= 16`, or `<= 0xffff` — being able to run `--bounds return:r0` directly on a looping function and *discover* the proved outer range automatically is a huge ergonomics win.

2. **Track A (`custom-ir learn`):**
   - **Chicken-and-egg input values:** Right now `learn` evaluates a hand-listed finite set of input values in `ir-eval`, builds a lookup table (LUT), and runs `ir-sat` equivalence *against that LUT* rather than against the lifted handler IR. On SM64 `0x803303e8`, you had to *already know* `timer == 1` and `timer >= 118` to put `"values": [0, 1, 2, 30, 118, 119]` in `MACHINE.json`. In blind RE, **discovering** `1` and `118` is the whole point.
   - **Overly narrow helper disjointness (`disjoint()`):** In `crates/ir-cli/src/learn.rs`, `disjoint()` only proves a helper state-disjoint if *every* `WriteMem` has an `Operand::Imm` constant address. On real O32/Thumb binaries, even a trivial leaf that spills `$ra` to `sp+0x14` or writes another object field fails `disjoint()`, forcing manual `code` range clipping and a 12-entry `assume_disjoint` whitelist.
   - **Setup friction:** Running blind on a second SM64 table (`0x80330408`) hit whack-a-mole one-at-a-time `open helper` errors (`learn.rs:319`), and `MACHINE.json` requires 20-digit decimal addresses (`18446744071565411304`) and raw numeric register IDs (`"29"`, `"31"`, `"2"`).

---

## Goals & Milestones (Design Space — Choose Cleanest Core Abstractions)

The architecture notes below describe *why* each goal matters and suggest concrete designs, not rigid prescriptions. Prefer clean, general abstractions over special cases.

### M1. Track B Polish: Counting-Loop Invariants & Inductive `--bounds`
- **Why:** Unseen real counting/accumulator loops (`GetTaskCount`) fail today only because `<=u` isn't in Houdini's template set, and blind RE needs `--bounds` to discover proved ranges on loops without guessing `--assert` predicates first.
- **What to build:**
  1. Extend cutpoint Houdini (`crates/ir-sat/src/check/induction.rs`) with non-strict unsigned ordering **`LessEq(a, b)`** (`bvule(a, b)`) between same-width cutpoint parameters (and any other minimal, cheap, generic relational candidate you find helpful, kept strictly within existing solver/gate budgets).
  2. Extend `symabs::tighten` (`crates/ir-sat/src/symabs.rs`) so when `path::encode_site` returns `Encode::Loop`, it can compute proved outer bounds and known bits over the Houdini inductive cutpoint abstraction:
     - **Soundness invariant:** Keep `projection_exact = false` (or an explicit inductive status/label) so SAT models from the inductive over-approximation are **never** published as concrete `witnesses`, and clearly distinguish "proved outer bounds (inductive abstraction; not claimed tight on concrete runs)" from exact acyclic optimal bounds.
     - Concrete witnesses may still be included *only* if actually replayed through `ir-eval`.
- **Target live evidence (no hardcoded symbols/bounds):**
  - Emerald `GetTaskCount --private-stack --ram --assert 'return:r0 <= 16'` → `PROVED` (and false `<= 15` → `UNKNOWN` or replayed counterexample, never `PROVED`).
  - Emerald `--bounds return:r0` on `GetTaskCount`, `CalculateChecksum`, `FindTaskIdByFunc`, `FuncIsActiveTask` → discovers proved outer intervals (`[0, 16]`, `[0, 0xffff]`, `[0, 0xff]`, `[0, 1]`) with zero guessed assertions.

### M2. Track A Ergonomics & Real State-Disjointness Proofs
- **Why:** `custom-ir learn` should be usable on an unseen object table in minutes, not after manually clipping code ranges and converting 12 addresses to 20-digit decimal.
- **What to build:**
  1. **Real helper state-disjointness:** Upgrade helper classification beyond `Operand::Imm`-only stores. Suggestions:
     - Use existing `ir-analysis::frame` (private stack slots under the ABI frame contract) + value/pointer-offset facts (e.g., stores to `sp + k` or to `base + off` where `base` is a known distinct object/global or `off` is provably disjoint from `state.address` under the machine contract), or a bounded `ir-sat` non-overlap check on each store's address vs. `state`.
     - **Strict epistemic separation:** Keep at least three clearly distinguished helper categories in text + JSON output: (a) unconditionally proved state-disjoint leaf, (b) contract-proved state-disjoint (e.g., private stack / non-overlapping object field under the declared machine/frame contract — state the contract!), (c) `execute body` (possible state writer), and (d) explicitly `assumed state-disjoint`. Never silently promote an unproven store or computed pointer to disjoint.
     - Make transitive helper lifting in `n64/learning.rs` respect this classification (do not recurse blindly into callees already proved state-disjoint, or keep a clear depth/budget diagnostic).
  2. **Human-readable `MACHINE.json` & one-shot diagnostics:**
     - Accept `"0x..."` hex strings alongside unsigned integers for all addresses, values, `handlers`, `table.address`, and `assume_disjoint` (preserving backward compatibility with existing numeric JSON).
     - Accept ABI register names (e.g., `"$sp"`, `"$ra"`, `"$v0"`, `"r0"`, `"sp"`, `"lr"`) alongside numeric register IDs when an ISA/ABI is known.
     - Collect and report **all** open/unclassified helpers in a single diagnostic instead of stopping on the first missing helper.
  3. **Optional starter scaffold (if clean):** e.g., `custom-ir learn --scaffold ...` or an inspection helper that prints the discovered handlers, their direct callees, and a starter `MACHINE.json` skeleton (leaving `assume_disjoint` and state/input cells explicitly marked for user review — never silently guessing assumptions).

### M3. Track A Core Leap: Symbolic White-Box Equivalence in `custom-ir learn`
- **Why:** Pre-enumerating magic input values (`[0, 1, 2, 30, 118, 119]`) defeats the point of blind state-machine discovery. The lifted handler IR *already contains* the exact branch comparisons (`timer == 1`, `timer >= 118`); `ir-sat` should find those thresholds directly over full bitvector domains.
- **What to build:**
  1. Allow input dimensions in `MACHINE.json` to specify a **symbolic domain** (e.g. `"domain": "full"` for full cell width, or `"range": [lo, hi]`) in addition to existing explicit `"values": [...]`.
  2. **Symbolic white-box equivalence oracle against each handler's lifted IR:**
     - For each reachable state's handler (under the same machine contract: fixed initial state, fixed reset memory/registers, immutable ROM bytes, private stack / byte RAM, and abstracted `Disjoint`/`Assumed` helpers returning per-target 0/1 symbolic Booleans + ordered call-event tags — plus bounded inlining of `Helper::Execute` bodies):
     - Compare the current hypothesis guard tree against the **lifted handler IR itself** via `ir-sat` (finding a concrete input assignment where either `next_state` or the ordered emitted call sequence differs from the hypothesis).
     - **Mandatory replay gate:** Every counterexample returned by `ir-sat` MUST replay concretely through `ir-eval` from `initial` along its access word and match the handler's concrete `(next_state, emits)`. Never accept an unreplayed or imprecise SAT model as a counterexample, and never claim equivalence if the handler hits an unmodeled feature (e.g. unbounded loop, open indirect jump, solver/gate budget) — fail closed clearly with a diagnostic (and allow explicit fallback to finite `"values"` sampling if desired).
  3. **Interval / predicate guard trees (not single-point equality leaves):**
     - Split symbolic numeric inputs using range/comparison predicates (e.g. `timer == 1`, `timer < 118`, `timer >= 118`, mined from counterexample midpoints and/or IR comparison constants) so the learned machine converges in a handful of equivalence queries instead of enumerating $2^{32}$ values, and prints readable guards like `timer == 1`, `timer >= 118`, `call_ret@0x... == 1`.
- **Target live evidence:**
  - **SM64 `0x803303e8` blind run (no magic timer values!):** Supply `timer` as a symbolic `bv32` (or wide range like `0..=0xffffffff`), with *no* `[0, 1, 2, 30, 118, 119]` hint. The learner automatically discovers `timer == 1` and `timer >= 118` via replayed counterexamples and proves the 3-state machine over the full declared domain!
  - **Second SM64 action table (e.g., `0x80330408` or another caller of `0x802a3e30`):** Exercise M2 + M3 on a second real SM64 object table to verify zero overfitting to `0x803303e8`.
  - **Owned self-contained fixture (no ROM required):** Include a handler with a needle-in-a-haystack trigger (e.g. `input == 0x1337` or `input >= 50000`) that finite/random sampling would miss, proving the symbolic equivalence oracle finds and replays it deterministically.

### M4. Soundness Controls, Fuzzing & Full-ROM Freeze Verification
- **New soundness controls & fuzz coverage:**
  - Extend the Verdict Fuzzer (`crates/ir-fuzz/tests/verdicts/checks.rs`) so `Shape::Loop` also cross-checks inductive `--bounds` against concrete `ir-eval` runs (every concrete execution value must fall inside the proved `outer` interval and obey proved known-zero / known-one bits).
  - Add negative controls for M2/M3:
    1. A helper that writes `state` through a stack-spilled pointer or indirect alias is **NOT** proved state-disjoint.
    2. A symbolic `learn` handler with an unmodeled loop or open indirect jump refuses / reports incomplete rather than claiming equivalence.
    3. A wrong `assume_disjoint` omission fails closed with the complete list of missing helpers.
- **No regressions on whole-ROM performance or precision:**
  - Re-measure default SM64 (2,301 roots) and full Emerald (15,913 functions) indexes; retain 0 Emerald failures, all R10 precision counts, and R10's wall/RSS envelope.

---

## Behavioral & Verification Rules (Strict)

1. **Zero game/symbol/address hardcoding:** Never mention Emerald, SM64, symbol names, or ROM addresses in `crates/*/src/`. Every analysis, template, disjointness check, and learner rule must be 100% generic.
2. **Never inspect commercial game source:** Use only the ELF/ROM binaries (`pokeemerald.elf`, `pokeemerald.gba`, `Super Mario 64 (USA).n64`) for live verification — never read C/asm/header source files from `pokeemerald` or SM64.
3. **Strict epistemic honesty:** Clearly separate proved facts, contract-conditional facts, corroborated witnesses, assumed-disjoint helpers, and inconclusive/open results in code, CLI output, JSON schemas, and `REPORT.md`. Every published counterexample or reachability witness must concretely replay in `ir-eval`.
4. **No `unsafe` expansion and no Lean axioms:** Keep `unsafe` limited to the single existing site in `crates/ir-cranelift/src/lib.rs`, and zero `sorry`/`admit`/`axiom`/`native_decide` in Lean.
5. **Clean commit history & frozen code:** Commit per milestone with clear messages, finish with a clean Rust code-freeze commit followed by a docs-only commit updating `REPORT.md` and `PROFILE.md` with exact reproduction commands and honest proof boundaries.
6. **Mandatory unscoped verification at code freeze (never skip full workspace tests):**
   - `cargo clippy --locked --workspace --all-targets -- -D warnings`
   - Full unfiltered `cargo test --locked --workspace` (0 failures; report exact passed/failed/ignored counts)
   - External gates: Lean, Z3 rules + translation cases, both 256-case fuzzers (including mutant controls), native x86, MIPS QEMU, `emerald-save`, `rewrite_corpus`, release CLI smoke checks
   - Full-ROM release measurements for SM64 + Emerald and checksum-verified evidence archive in `~/.cache/`.

Additional user rule: use at most one Task subagent; prefer implementing the hard parts yourself.
