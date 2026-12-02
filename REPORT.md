# Implementation report

The executable pipeline is L0 lift/replay → L1 canonicalization and equality saturation → additive L2 analysis. `cargo test` does not invoke Python, an assembler, a compiler for a guest ISA, or an emulator. No ROM or third-party test executable is bundled.

## What landed

| Commit | Scope |
| --- | --- |
| `4e7d80fb81` | Versioned the existing Phase 0 smoke implementation before retiring it. |
| `24d067c8d0` | Arbitrary-width bitvectors, multi-result SSA, mnemonic text, verifier, byte provenance, host events, stepping interpreter. |
| `7e8c282c99` | ARM7TDMI ARM/Thumb lifting, interworking, banked registers, bus accesses, multiply flags, Unicorn and pokeemerald oracle. |
| `1138f84c2e` | Linked CFGs, register promotion, propagation, dead flags, memory address normalization, SMT-LIB counterexample queries. |
| `05b983420f` | F32/F64 integer-only softfloat, policy and rounding controls, ordered result and exception flags. |
| `359cfc09c0` | Width-indexed egglog rules, Z3 rule checks, x86-64 GPR/subregister and SSE2 subset using the same L0/L1 pipeline. |
| `40567d92a3` | Stack recovery, field variance, type and call-site sketches, ABI summaries, compiled ARM/Thumb benchmark. |

Later fixes address post-commit review findings; the hashes above identify the feature introductions, not isolated versions to use instead of HEAD.

## Handoff: choosing the right boundary

- **Memory.** `canonicalize` and `optimize` use `MemoryContract::Normal`: the address, width, value and order of each ordinary memory access are observable, but CPU registers are not inspected or replaced by RAM. Choose `canonicalize_with_contract` / `optimize_with_contract` with `PreciseFaults` when a fault handler inspects the register bank. It commits dirty registers before each access without discarding still-valid reads. Devices, explicit traps, barriers, and calls remain observation/clobber boundaries under both contracts. Use `ir_core::smt::equivalence_with_contract` with the same contract; a proof under Normal is not a precise-fault proof.
- **GBA replay.** Execute ARM7TDMI L0 with `arch_gba::bus::GbaBus` around the physical host. The IR presents a CPU-width request at the original effective address. The adapter aligns normal bus accesses and implements the 8-bit save window and its mirror. The CPU still performs load rotation, signed extension and multiply carry in IR. A host that needs MMIO to change registers must expose that as a device or trap boundary; arbitrary register changes behind ordinary memory are outside both contracts.
- **Analysis.** Direct callees are processed before callers; mutually recursive functions share an SCC region. External call sites instantiate interface constraints and relevant witnesses, not copies of SSA bodies. Modular displacement facts participate in solving and variance. In a cyclic displacement graph, widening keeps boundary evidence rather than claiming infinitely many distinct fields. A generic variable rotate is not a pointer copy: the recognized special case is the little-endian word-load idiom with the very same effective address.
- **FP faults and values.** `nan=first_negative` preserves input NaN payloads while using a negative default NaN for invalid operations with no NaN input. Scalar SSE uses it for infinities and NaNs. A synchronous FP fault sends one `Event::Trap` before either result is bound; an accepting handler gets `Exit::Trap(reason)`, not a fabricated FP result. Rejection by the host is still an error. For text, e.g. `trap[fp_rounding_mode]` and `barrier[fence]`, named reasons are distinct from numeric architecture codes.
- **Address identity.** Select an architecture/address space before indexing by `(ContextId, Pc)`; ARM state and x86 long mode may both have context `0`. `Lifted::direct_call` comes from the original decode. `cfg::link_with_provenance` preserves bundles for surviving L0 sites, including rewritten branches; it does not invent provenance for synthetic operations. Large mnemonic-IR immediates use hexadecimal, e.g. `0x08000006:bv32`.

The handoff integration passed 201 Rust tests with the two optional Z3 CLI tests also run separately, and Clippy with warnings denied. The 15 translation cases include a deliberate missing precise-fault snapshot and a stale post-call register; Z3 found both counterexamples. A fresh differential smoke run matched 64 randomized GBA sequences plus all 29 real fixture executions, and 132 x86 sequences. On the checkout's `GetBackgroundEventAtPosition` (`0x0809d11c`) the analysis reported a word pointer load at `r0+4` and five word stack slots from `SP−20` through `SP−4`, with no byte-sized shadow slots.

Post-review regressions cover a caller and callee reading the same field through an unchanged register, and two loop backedges that share their first induction step. Exact register versions preserve the former; the latter widens on actual path recurrence rather than shortest-path rank. The follow-up passed all 51 analysis tests. Field enumeration is bounded: an acyclic graph can itself have exponentially many displacements, so exceeding the projection budget returns an error rather than publishing a partial sketch.

The 62-node loop that exhausted the budget at `ae38d6445f` is now a regression test. Its 20 copy diamonds and one `+4` return produce exactly the byte fields at `+0` and `+4`. The solver reuses a completed projection across branches while the ancestors that limited it are still active. A separate two-arm test checks the converse: once a blocking ancestor leaves, the other arm can expose a previously unreachable `+12` field. The projection budget is unchanged.

The regression also covers bidirectional copy diamonds before and after a choice of `+4` or `+8` at the same recurrence point. When all internal affine edges leave one node in projection order, the solver can visit the copy region without tracking ancestors: a second shift must revisit that node. Multi-source cycles retain path-sensitive widening and can still require distinct traversal contexts. Their blocker bookkeeping merges sets at frame exit rather than rescanning the active stack on every backedge.

## Read-only memory views

`ir_passes::fold_readonly_memory(&l1, &[(base, bytes)])` specializes uses of read results, **not the callbacks**. L0, default L1, precise faults and ordered traces are unchanged. Each matching range must be a true immutable byte image on the chosen bus; do not include MMIO, cartridge GPIO, EEPROM or save windows. Only constant, naturally aligned accesses satisfying the IR alignment and wholly contained in one slice qualify. Unaligned ARM7 rotations remain the bus and CPU's responsibility. L2's `constant_accesses` reports exact addresses and typed payloads per site, not a guessed alias class for equal constants.

On this pokeemerald `GetCameraCoords`, folding changed 25 SSA values to 22 and 1 constant memory site to 2. The newly visible load of `0x03005d8c` yields a pointer with unsigned 16-bit fields at `+0` and `+2`. `uv run tools/diff_gba.py --fold-readonly --require-real-fixtures --cases 0` checks the full trace; it observed 11 executed literal replacements across `CalcCRC16` cases and one in `GetCameraCoords`.

## Measured rewrite expansion

`cargo run --locked -p ir-passes --example rewrite_corpus` measures the three compiled C fixtures and, when available, five named functions from the unstripped Emerald ELF. Use `--case NAME --dump` to inspect optimized IR and all per-rule egglog match counts, including zeros. ARM mapping symbols exclude inline data from the code. Counts exclude terminators; depth follows pure SSA operands, stopping at constants, events and block/function parameters. ROM folding is off.

The corpus meter rejects recognized direct calls and symbols with unlinked code windows: it does not publish an intraprocedural prefix as a whole-function measurement. All eight functions below linked completely.

| Function | Canonical L1 ops | 80-rule ops | 84-rule ops | Max depth: canonical / 80 / 84 |
|---|---:|---:|---:|---|
| recover (ARM) | 39 | 39 | 39 | 5 / 5 / 5 |
| recover (Thumb) | 46 | 46 | 46 | 6 / 6 / 6 |
| recover (x86-64) | 202 | 200 | 188 | 14 / 14 / 14 |
| GetBackgroundEventAtPosition | 102 | 102 | 98 | 9 / 9 / 9 |
| GetCameraCoords | 32 | 32 | 32 | 8 / 8 / 8 |
| CalcCRC16 | 81 | 77 | 71 | 4 / 4 / 3 |
| CalcCRC16WithTable | 73 | 70 | 66 | 10 / 9 / 9 |
| CountTrailingZeroBits | 36 | 34 | 33 | 5 / 5 / 4 |

Across these functions, optimized IR fell from 600 to 573 operations. The x86 fixture contains 12 tests of whether sign-extending a truncated word recovers its original value. `signed-narrow-fits` replaces these with a biased unsigned range check. The other new rules collapse equal-distance shift pairs to a mask (11 matches) and prove shifted-out sign or slice bits zero (4 and 2 matches). Total engine matches rose from 263 to 338; matches are not instructions saved. The existing 128-op region limit, six-round limit and 8,192-tuple stopping threshold are unchanged. No general associative expansion or concat splitting was added. These are static IR measurements, not native execution speedups.

## x86 canonical-address specialization

`X86` remains the lossless lifter, including the distinction between stack-segment and general-protection faults. Use `arch_x86::assume_canonical_memory()` on a **separate** lift when all bytes of each data access are known canonical. This does not imply the address loaded by RET is a valid instruction address. Use `assume_canonical_memory_and_control_targets()` only when that second guarantee also holds. A host that needs to observe noncanonical-address exceptions, including the register snapshot before a fault, must use the checked lift.

Compare the two views with `cargo run --locked -p ir-passes --example rewrite_corpus -- --case recover-x86 --dump`, with and without `--assume-canonical-addresses`. Both report the original L0 count.
Checked L1: 200 canonical ops → 186 optimized, 25 blocks. Under both assumptions: 44 → **43 ops in one block**, versus 188 optimized ops at `aac3892`. All nine windows link through RET; both versions pass the same field-type, spill, and return-slot assertions. The last arithmetic flags remain observable on return. Low reads bypass unused sign/zero-extension bits even across a memory event; the event stays put.

On the checked path, `simplify` moves total-pure dependency chains into their sole consuming trap block. Hot uses, distinct trap consumers, and edge arguments pin their definitions. `uv run tools/verify_equiv.py` found no counterexample to the sunk chain and found one when a hot return was incorrectly replaced.


## Pure-Rust SAT

`ir-sat` links the Rust `sat-cdcl` and `sat-types` libraries from the sibling `../sat_solver` checkout (tested revision `bbc576a`). They are build-time source dependencies, not subprocesses. Cargo's lockfile does not pin the contents of path dependencies. `cargo test --locked -p ir-sat` requires neither Z3 nor Python.

The bit-level representation uses little-endian bit vectors, complemented AIG edges, and one shared node per distinct AND. Each AND emits three Tseitin clauses. `Aig::encode` retains clauses for incremental assumption queries; `SatSolver` isolates the CDCL API. Only UNSAT proves a fixed-width identity; `Unknown` is an error, not success.

The rule validator instantiates the actual 84-rule registry, checks the match guard and RHS domain, and reports concrete inputs for a false identity. `equiv::equivalence_with_contract` compares acyclic exits, registers and ordered host observations; responses are fresh at each dynamic ordinal. Cycles and FP are errors, not proofs. `concolic::Concolic` instead follows concrete loops, shadows selected RAM bytes and inputs, and re-executes generated witnesses. Symbolic addresses are constrained to their observed values; RAM must be ordinary and nonaliasing. Uncovered branch and indirect-target search is bounded. An imported trace is evidence for its original input and must not be used as a host for a changed path.

## Native execution

`ir_cranelift::Native::compile(&l1)?.start(&args)?.run(&mut host, block_budget)` executes verified IR on the compiling CPU. Guest indirect transfers are **guest addresses**, not callable host pointers. `Exit::Call` suspends after sampling the continuation arguments; resume by calling `run` on the same machine after the callee. A budget counts entered blocks, not interpreter steps.

`compile_object` exports the four-argument `ir_entry` for a native C caller. `compile_object_with` keeps that ABI for zero windows; a positive `fast_regions` count adds a fifth argument pointing to that many immutable C descriptors (see its rustdoc). Objects contain no backing-buffer addresses. Fuel is carried across internal edges and is visible in `cells[0]` at callbacks and exits; AOT callbacks may update it.

`Native::compile_with` supports up to four flat memory windows per invocation. Use `run_fast` with a `FastMemoryEnv` exposing ordinary, callback-free bytes (`&[Cell<u8>]` for writable memory, `&[u8]` for ROM). A hit checks bounds, permission and guest alignment. `NaturalOnly` sends unaligned accesses to the bus even if the IR permits them. Unmapped, unsupported and device accesses still use `ir_eval::execute_op`; never advertise MMIO or a watched range as flat RAM. Plain `run` disables all windows even on a fast compilation, preserving complete `Recorder`/`Replay` traces. Guest addresses and transfer targets are never treated as native pointers.

`uv run tools/diff_native.py --aot` matched nine ARM, Thumb and x86 loop runs against Unicorn (1, 3 and 7 iterations per ISA), including a scalar SSE rounding tie. The native/evaluator comparison includes ordered host replies at both raw and optimized levels; Unicorn checks the guest-visible state and data accesses, not IR register callbacks. The C harness links and executes both `ir_entry` ABIs, including a fast read/write, a cold miss, and callback changes to fuel. Rust tests check exact exhaustion at loop and resume boundaries and compare memory hits, misses and errors against the evaluator.

## Emerald save-sector showcase

```sh
cargo test --locked -p emerald-save
cargo run --release --locked -p emerald-save -- --real --iterations 200
uv run tools/diff_save.py --real
```

Without `--real`, the binary and the Unicorn oracle use an offline Thumb fixture. `--checkout DIR` selects a specific unstripped ELF and its matching ROM. Missing images skip the opt-in case; an unrecognized or mismatched build is not replaced with the fixture.

The real entry is the first-slot predicate in `GetSaveValidStatus`, immediately **after** `ReadFlashSector`. The caller supplies one staged 4 KiB sector and the sector-location table. Execution includes the actual BL to `CalculateChecksum`, its stack-based return, both conditional rejects, and the update of the accepted-sector bitmask. This establishes acceptance of one sector, not the validity of an entire 14-sector slot. RAM and the counter are not inferred from the ROM; actual literal loads remain observable even after folding.

In the tested build, Thumb `CalculateChecksum` is at `0x08153164`, the sector path is `[0x08152eee, 0x08152f34)`, and `gReadWriteSector` is at `0x03006204`. Five ROM literal substitutions leave 156 optimized operations across 13 blocks including the checksum callee. The separate checksum has 42 operations and 7 blocks.

| Sector offset | Load | Retypd payload evidence | Source layout label |
|---|---:|---|---|
| `+0xff4` | 16 bits | integer, unsigned; observed before and after the call | ID |
| `+0xff6` | 16 bits | integer, unsigned | checksum |
| `+0xff8` | 32 bits | pointer tag, **not** a source-type guarantee | signature word |
| `+0xffc` | 32 bits | no scalar/pointer tag | counter |

These are loads through the sector-pointer cell, not projected fields from unrelated loads. `CalculateChecksum` has 32-bit stack slots at entry SP−8 and SP−4 (one write and read each); the isolated validator path has none. L2 inferred a pointer in `r0` and an integer in `r1` at checksum entry.

**Release timings on the real ROM.** At `498ec2aa91`, 20 checksum runs took 6.107793 ms in the interpreter and 1.459254 ms in callback-only Cranelift (4.19×). The following are execution totals for **200 runs per backend** with the updated code. Each timed fast invocation includes window setup and validation, but excludes compilation, machine initialization, RAM cloning, trace recording and the final state comparison.

| Guest workload | Interpreter | Cranelift callbacks | Cranelift fast RAM | Fast vs. callbacks | Fast vs. interpreter |
|---|---:|---:|---:|---:|---:|
| 4 KiB `CalculateChecksum` | 53.230189 ms | 11.802284 ms | 0.312844 ms | 37.73× | 170.15× |
| Accepted sector predicate (3,968 data bytes) | 58.011159 ms | 12.018772 ms | 0.443415 ms | 27.11× | 130.83× |

Both current native columns use register-carried fuel; their ratio measures enabling the three memory windows, not a separate fuel-only speedup. EWRAM and IWRAM are writable, ROM is read-only, and all require natural alignment for inline accesses. Checksum returned `0xfdff`. Fast execution agreed with L0 and the evaluator on final registers, RAM and exit for checksum, acceptance and rejection. The separate callback-only run strictly replayed 1,045 checksum events and 1,030 accepted-predicate events.

**SAT synthesis:** starting with zero signature/checksum and a nonzero data byte, 64 input bits were symbolic (two payload bytes plus the two footer fields). Three concrete runs and prefix solves took **4.89 ms** together and covered 8/10 branch outcomes. One witness had signature `0x08012025`, checksum `0x8000` over the 3,968 data bytes, and payload bytes `a5 7f` at `+4`. L0, optimized evaluator, Cranelift and Unicorn accepted ID 1 (`r6=2`, `r8=7`); each one-bit footer corruption was rejected. The complete 4 KiB benchmark and the shorter in-format data checksum are different operations.

After the native memory and fuel changes, `cargo test --locked --workspace` passed 310 tests (5 optional Lean/Z3 tests ignored). `cargo clippy --locked --all-targets -- -D warnings`, `uv run tools/diff_save.py --real`, and `uv run tools/diff_native.py --aot` passed. Cargo separately warns that two external solver manifests do not inherit their own workspace lints.

## Phase 7: interfaces and limits

- **Lean 4.** `ir_lean::export` verifies an IR function and emits its algebraic syntax as Lean data, with exact-width `BitVec` constants. Function names are data, not generated identifiers. Source spans and provenance remain side tables. `ir_lean::rules::proved_registry` emits proofs of every executable egglog rewrite. `IRRewrite.all_valid` contains one theorem per registry entry, quantified over all legal widths and inputs and subject to the actual match guards; it also proves any additional RHS width requirements. The opt-in kernel check audits its axioms. No Python, Z3, mathlib, or external SAT solver is required. This proves the translated word identities, not the Rust-to-Lean translator, e-graph implementation, extraction, or whole-pass soundness.
- **Execution backends.** `ir_eval::execute_op` executes one verified operation on concrete operands, appends the ordered results, and calls the same host and softfloat implementation as the interpreter. `ControlFlow::Break(reason)` means the host already received the synchronous trap; do not bind a result or deliver the trap again. This is a Rust reference fallback, not a C ABI, native-code emitter, or host-float fast path.
- **Concrete traces.** `ir_eval::trace::Recorder` observes actual host replies, including errors, without calling the host twice. `Replay` accepts an iterator of typed `Record`s. It rejects different requests and early EOF; call `finish()` to reject unread records and compare the machine's `Exit` separately. Choose the same IR level, initial arguments and side of the bus adapter. `Machine::step_with_branch` reports the concrete condition operand, selected edge and source `Site`, including branches whose two edges target the same block. It does not infer a symbolic path, inject interrupts, model DMA timing, or parse a vendor-specific emulator file.

The public borrowed `Event` remains an enum (variant imports work); `trace::Request` owns payloads only when retaining a record. The interpreter binds host read results directly, without allocating a scratch buffer for event-only code. Phase 7 verification included 174 affected-package Rust tests, Clippy with warnings denied, both opt-in Lean tests on Lean 4.35.0, and all four full Unicorn sweep modes described below.

```sh
cargo run --quiet -p ir-lean --example export < function.ir > Function.lean
cargo run --quiet -p ir-lean --example export -- --rules > Rewrites.lean
cargo run --quiet -p ir-lean --example export -- --proofs > Certified.lean
cargo test --locked -p ir-lean --test rules -- --ignored   # check all rewrites with Lean
cargo test --locked -p ir-lean -- --ignored   # opt-in: Lean 4
```

The tests run `lean` from `PATH`. With elan, `crates/ir-lean/lean-toolchain` selects the default; set `ELAN_TOOLCHAIN` to override it. Set `LEAN_BIN` to use a specific Lean executable directly, without requiring elan.

## Reproduction

```sh
cargo test --locked
cargo clippy --locked --all-targets -- -D warnings
uv run tools/diff_gba.py --require-real-fixtures
uv run tools/diff_gba.py --l1 --require-real-fixtures
uv run tools/diff_gba.py --egglog --require-real-fixtures
uv run tools/diff_x86.py
uv run tools/verify_equiv.py
uv run tools/verify_rules.py
uv run --with z3-solver==4.15.3.0 cargo test -p ir-core --test smt -- --ignored
```

The full GBA differential compares 10,240 seeded sequences and 29 executions of real routines from `../Github/pokeemerald/pokeemerald.elf` at each pipeline level, including all GPRs, PC, NZCV/T, test RAM and ordered data accesses. The expanded x86 differential compares 916 sequences on Unicorn, L0 and optimized IR, including code-page reads and stack calls. For undefined flags it checks every defined bit before a guest CMP normalizes the flags, and checks the chosen input bits on the Rust side. `RET imm16` values above `0x7fff` have a Rust architectural regression because Unicorn 2.1.4 sign-extends the immediate. `verify_equiv.py` checks equivalent ARM/Thumb blocks and deliberate counterexamples. `verify_rules.py` consumes the **actual** egglog registry, checks guards and width-indexed identities, and rejects deliberately bad controls.

At the 84-rule milestone, `cargo test --locked` passed 242 tests; all five opt-in Lean/Z3 tests also passed when enabled. Workspace Clippy passed with warnings denied. Lean checked the aggregate 84-field certificate, Z3 accepted every registered identity and rejected the negative controls, and all 15 translation cases returned their expected results. Each full Unicorn sweep above completed with zero mismatches.

An additional temporary oracle compared **3,456,000** results and complete exception-flag words in **288** F32/F64 operation, rounding and tininess combinations against [Berkeley TestFloat](https://www.jhauser.us/arithmetic/TestFloat.html). Quiet NaNs were compared by class in that external check; Rust tests check configured payload/sign propagation separately. The temporary generator and harness are not project dependencies.

A separate structural sweep lifted and verified all 65,536 standalone Thumb halfwords, 131,072 seeded ARM words, and the 114,475 decodable members of 131,072 seeded x86 windows. It checked the bytes and provenance for every emitted operation and terminator, with sampled text round trips. This verifies IR well-formedness, **not** hardware semantics. Z3 also returned `unsat` for L0/L1 counterexample queries on the actual pokeemerald `GetCameraCoords` and `SetCameraCoords` instruction regions.

The 29 real fixture executions were also repeated with each routine linked into one whole-function CFG before optimization. Unicorn matched linked L0, canonicalized L1 and saturated L1 on all 29, including loop backedges.

To inspect IR or recovered evidence:

```sh
cargo run -p ir-passes --example gba_ir -- thumb 08000000 884200d00220
cargo run -p ir-analysis --example gba_types -- ../Github/pokeemerald/pokeemerald.gba thumb 08088b80 14
```

The second example reads one contiguous region from the caller's ROM; address and size are hexadecimal. `08088b80` is `GetCameraCoords` in the checkout used here. Check the ELF symbols if using a different build.

## Boundaries and doubts

- **Lossless is a replay contract**, not a claim that testing proves every instruction sequence on physical hardware. The GBA lifter targets the ARM7TDMI CPU, not a cycle-accurate console. Host code supplies RAM, MMIO, interrupt and trap behavior. Unmodeled privileged/banked transfer forms and unsupported encodings do not silently succeed.
- Unicorn’s TI925T model is not a hardware oracle for ARM7-specific multiply carry, unaligned transfers, or the Game Pak save bus. Those use separate Rust goldens and [hardware-derived reference cases](https://github.com/mgba-emu/suite). The [multiply carry model](https://bmchtech.github.io/post/multiply/) is deliberate. No compared-state mismatches were discarded.
- **x86-64 is a subset**, not a general x86 process emulator. Scalar arithmetic, bitwise operations, masked shifts/rotates, CMOVcc/SETcc and flat near stack transfers are modeled. Architecturally unspecified flags are explicit ordered `read_input` choices, not guessed constants: supply a bv16 in RFLAGS bit positions or reject the instruction. The input is not MMIO and cannot modify CPU registers. Integer pushes/pops support 16- and 64-bit operands; near CALL and RET use 64-bit targets and RET can discard an immediate byte count. Direct calls carry analysis metadata; indirect calls and returns remain machine jumps. No segment stack manipulation, far transfers or CET shadow stack. Unsupported operations and unsupported MXCSR configurations/operands trap. The Unicorn corpus avoids relying on newly raised SSE sticky flags in Unicorn; Rust goldens exercise them.
- L1 assumes independent, initialized, infallible architectural register cells, not MMIO hidden inside register callbacks. The bitvector SMT checker supports acyclic CFGs including external call/resume with arbitrary register clobbering. It rejects cyclic CFGs and FP instead of proving weakened substitutes. Interpretation covers loops; FP has separate differential and flag tests.
- **L2 is evidence, not a recovered C declaration.** Pointer fields, scalar interpretations and possible return registers can be ambiguous. This is a finite [Retypd-style](https://arxiv.org/abs/1603.05495) solver for observed labels, not the unrestricted paper algorithm. The caller supplies code boundaries, ABI and function entries. A direct-call analysis view can distinguish a GBA BL from a jump; dynamic indirect targets are not guessed. Argument/result registers are not a full aggregate or varargs calling-convention classifier.
- The checked-in C benchmark and relocation-free machine bytes exercise nested pointers, signed and unsigned byte fields, and a word spill at entry SP−4 on ARM, Thumb and x86-64 SysV. The fixture contains exact regeneration commands; generating it is not part of `cargo test`.
