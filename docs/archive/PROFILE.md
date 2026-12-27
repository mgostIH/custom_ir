# Whole-ROM profile: Pokémon Emerald and SM64

## 1. Baseline measurements (`9df15a6754`)

For the newer coverage, timing, memory and precision measurements, see [the re-profile](#3-re-profile-shared-sketches-guarded-summaries-and-bounded-witnesses) and, for the current tree, [round 3](#5-round-3-copy-folding-spill-isolation-and-a-compact-closure).

**Full Emerald: 94.162 seconds, 472.13 MiB peak RSS, 1,750,448 bytes on disk.** The index includes all 15,856 distinct executable ELF function entries. A successful record is an analysis result under the declared contracts, not proof that all paths or all callers were found. There are 337 explicit analysis failures; none is silently replaced by an empty summary.

### Reproduce

```sh
CARGO_NET_OFFLINE=true cargo build --locked --release -p ir-cli   # target/release/custom-ir
python3 tools/profile_index.py --out target/whole-rom-profile/reproduction \
    --emerald ../Github/pokeemerald --sm64 '/home/dennis/Desktop/Super Mario 64 (USA).n64'
IDX=target/whole-rom-profile/reproduction/emerald-all.index
target/release/custom-ir query "$IDX" --callers ReadKeys
target/release/custom-ir query "$IDX" --global-struct gBattleMons
```

Use a new/empty output directory. `tools/profile_index.py` is an optional Linux/standard-library benchmark driver, not a test dependency. It saves **all** invocations, stdout/stderr, five index/profile pairs and 12 fresh-process query timings (`timings.json`). This run used `target/whole-rom-profile/final`. Release defaults, Ryzen 9 9950X, Linux 7.3.6 x86-64, rustc 1.100.0 (LLVM 23.1.5). Serial processes, prebuilt executables, warm input files, no build or concurrent differential sweep in the measured interval; one observation per command, not a median and not a cold-disk measurement. `wait4` reports child CPU time and maximum RSS. Optional `/proc/self/status` sampling identifies phase boundaries, not allocations.

Emerald ROM SHA-1 `f3ae088181bf583e55daf962a92bb46f4f1d07b7` agrees with the paired ELF in the declared readonly ranges. Canonical discovery L1, normal memory and ABI-private frame analysis; **no** aligned-load lifting, Mem2Reg, compiler-idiom saturation, L3 receipts or observed-target overlay in this index. The `.n64` input actually has `.v64` byte order; normalized `.z64` SHA-1 `9bef1128717f958171a4afac3ed78ee2bb4e86ce`. Only the mapped, reachable boot code at `0xffffffff80246000` was admitted for SM64. ROM file bytes are not a declaration that runtime RDRAM is immutable.

| Prebuilt release workload | Records | Analyzed / failed | Wall s | User / sys s | Peak KiB | Index bytes |
|---|---|---|---|---|---|---|
| Emerald: all ELF entries | 15,913 | 15,576 / 337 | 94.161931 | 93.172400 / 0.617926 | 483,460 | 1,750,448 |
| CB2_Overworld, cap 358 | 358 | 355 / 3 | 1.157844 | 1.111922 / 0.039691 | 167,856 | 283,346 |
| AgbMain, cap 358 | 296 | 296 / 0 | 0.607156 | 0.568172 / 0.036322 | 106,068 | 281,351 |
| CalculateBaseDamage, cap 1 | 1 | 1 / 0 | 0.176788 | 0.148230 / 0.027801 | 112,424 | 253,365 |
| SM64 boot, cap 32 | 25 | 25 / 0 | 0.047585 | 0.041737 / 0.005492 | 23,276 | 2,296 |

The full index is 22,504,244 bytes before gzip. The single Emerald root still carries image-wide ELF labels; its 253,365 bytes are not a typical per-function storage cost. `AgbMain` and the SM64 boot closure stopped below their caps. The index omits executable bytes, emulator state and internal SSA graphs.

### Where time went

| Full Emerald, disjoint wall categories | Seconds | % of wall |
|---|---|---|
| ELF/ROM, mappings, SHA-1, symbol catalog | 0.050032 | 0.05 |
| Instruction decode/lift | 1.203432 | 1.28 |
| Window linking + register promotion + canonical simplification | 9.849128 | 10.46 |
| Other discovery (including recovery and two-pass plumbing) | 5.102447 | 5.42 |
| Frame recovery, ValueAnalysis/Pentagons, literals and strides | 2.401807 | 2.55 |
| Retypd extraction, call interfaces, closure and scheme projection | 62.553426 | 66.43 |
| SCC-local effects/layout, evidence recording, call graph and finalization | 7.357151 | 7.81 |
| Cross-image global/shape-coordinate census | 0.022441 | 0.02 |
| Index validation, encoding, compression and publication | 0.199681 | 0.21 |
| RSS sampling (separate profiler overhead) | 0.407821 | 0.43 |
| Unattributed remainder | 5.014565 | 5.33 |

Inside Retypd, 58.685049 s was the solver kernel and 0.638944 s was projection of callee schemes. These are **nested**, not additional stages. “Other” includes uninstrumented cleanup, destruction, profile output and process overhead. The 22 ms global census is measured separately; the persisted records retain the local observations and the query driver can rebuild the census. `--profile-out` metadata is deliberately **not** part of the deterministic index. Largest SCC: three functions; largest *materialized* local graph: 10,626 nodes, `CreateInterfaceSprites` (`0x080bdb7c`, 138 blocks). A function hitting a guard has no invented node count.

### Outliers and memory

Top ten **attributable elapsed times**, not sampled CPU time or a count of the game’s executions. Direct sites and stage times come from the full sweep. Shared work on a multi-member SCC is reported once, not divided equally among members. All ten below are singleton regions. Repeated calls to a field-ID getter expose a particularly expensive interface; the timings do not establish that each call costs the same.

| Function | Thumb entry | Blocks / ops | Direct sites | Total ms | Retypd ms | Measured workload / outcome |
|---|---|---|---|---|---|---|
| InitDomeTrainers | `0x0818f02c` | 127 / 2512 | 31 | 792.681 | 689.265 | 11 `GetMonData2` calls; shape cap |
| UpdateHealthboxAttribute | `0x08074860` | 79 / 751 | 34 | 574.186 | 568.895 | 11 `GetMonData2` calls; shape cap |
| BattleIntroDrawPartySummaryScreens | `0x0803af80` | 44 / 390 | 18 | 475.146 | 470.754 | 12 `GetMonData2` calls; shape cap |
| SetDisplayMonData | `0x080cec00` | 71 / 957 | 38 | 473.004 | 465.831 | 8 calls each to `GetMonData2` and `GetBoxMonData2`; shape cap |
| ExtractMonDataToSummaryStruct | `0x081c00f0` | 62 / 736 | 38 | 462.527 | 458.162 | 34 `GetMonData2` calls; relation cap |
| CreateHatchedMon | `0x08071348` | 28 / 442 | 19 | 435.592 | 432.539 | 9 `GetMonData2`, 8 `SetMonData`; shape cap |
| DisplayTrainerInfoOnCard | `0x081924e0` | 293 / 2274 | 36 | 425.838 | 326.500 | 4,612 materialized nodes; flags, icons and party loops; succeeded |
| SetBattlePartyIds | `0x08033050` | 42 / 275 | 9 | 409.702 | 406.874 | All 9 direct sites call `GetMonData2`; shape cap |
| GetEvolutionTargetSpecies | `0x0806d098` | 98 / 863 | 18 | 386.654 | 372.797 | 12 `GetMonData2` calls; relation cap |
| BuildEggMoveset | `0x08070470` | 82 / 733 | 13 | 373.111 | 357.550 | 3 `GiveMoveToMon`, 3 `DeleteFirstMoveAndGiveMoveToMon`; shape cap |

Top ten **block counts**. Control-flow descriptions are from the paired Emerald source and the actual lifted body. Block count alone is a poor predictor of memory or solver cost: the 28-block `CreateHatchedMon` took seven times longer than the 294-block movement routine.

| Function | Thumb entry | Blocks | Ops | Direct sites | Total ms | Control-flow evidence |
|---|---|---|---|---|---|---|
| GetMewMoveDirection | `0x081d427c` | 294 | 1528 | 41 | 62.117 | Movement candidates, player/rock coordinate branches |
| DisplayTrainerInfoOnCard | `0x081924e0` | 293 | 2274 | 36 | 425.838 | Trainer card flags, sprite selection and per-party loops |
| CalculateBaseDamage | `0x0806957c` | 281 | 2751 | 55 | 78.331 | Damage modifiers and helper calls |
| rfu_LMAN_REQ_callback | `0x0800c7b4` | 239 | 1819 | 37 | 36.468 | RFU request-ID switch and protocol state transitions |
| CB2_HandleStartMultiBattle | `0x08037df4` | 202 | 1487 | 62 | 43.292 | Start-battle communication state machine |
| SetMoveEffect | `0x08048760` | 197 | 1541 | 31 | 28.826 | Battle-effect dispatch and status guards |
| SecretBasePerStepCallback | `0x080ea3e4` | 190 | 994 | 37 | 13.699 | Task states, position and metatile tests |
| DoMoveRelearnerMain | `0x08160868` | 189 | 1361 | 58 | 114.889 | Menu-state switch; shape cap |
| GetBoxMonData2 | `0x0806a674` | 184 | 1203 | 9 | 104.099 | Shared box-getter field-ID dispatch, including packed data |
| DoTVShowPokemonContestLiveUpdates | `0x080f2a10` | 182 | 1496 | 30 | 48.711 | Contest TV state switch and nested outcome switches |

Largest ten **sampled process high-water checkpoints** (in descending order), not per-function private heap usage. VmRSS can already have fallen by the time the profiler samples a new VmHWM. Two phases of the same getter appear because both raised the process high-water mark. Later allocations below that historical peak cannot be ranked with this instrumentation.

| Region (first entry) | Thumb PC | Checkpoint | SCC members | VmHWM KiB | VmRSS KiB |
|---|---|---|---|---|---|
| ExtractMonDataToSummaryStruct | `0x081c00f0` | type_region | 1 | 483,460 | 375,280 |
| CopyPlayerPartyMonToBattleData | `0x0806b9fc` | type_region | 1 | 413,836 | 335,588 |
| ConvertPokemonToBattleTowerPokemon | `0x080686fc` | type_region | 1 | 358,484 | 316,184 |
| Cmd_jumpifcantswitch | `0x0804cbb0` | type_region | 1 | 312,924 | 312,924 |
| GetEvolutionTargetSpecies | `0x0806d098` | type_region | 1 | 312,636 | 302,936 |
| CalculateMonStats | `0x08068d0c` | type_region | 1 | 307,952 | 267,720 |
| GetHighestLevelInPlayerParty | `0x08165cb4` | type_region | 1 | 211,460 | 211,460 |
| GetDeoxysStat | `0x08068a10` | type_region | 3 | 211,084 | 211,084 |
| GetBoxMonData2 | `0x0806a674` | record_region | 1 | 209,536 | 209,536 |
| GetBoxMonData2 | `0x0806a674` | type_region | 1 | 199,316 | 199,316 |

**CB2_Overworld: why the reported 956 MB spike was plausible.** Before streaming, the solver already ran per SCC, but `module.rs` retained the module's discovered bodies, value environments, constraints, solved types and provenance across SCCs. Each solve therefore ran on top of state accumulated for prior components. Inherited sketches also copied target and witness sets to each missing-field recipient. This identifies two amplification mechanisms in the old code, **not** an allocator reconstruction of the earlier process. We did not reproduce or reinterpret the units of the historical 956 MB observation.

The 358-record CB2 sweep now peaked at **167,856 KiB (163.92 MiB)** by `wait4`. `CB2_Overworld` itself cost 1.220 ms and materialized 86 nodes. The `/proc` samples for `GetBoxMonData2` went from 100,396 KiB HWM at reload to 158,276 after type solving and 167,856 after recording. Later sampled HWM reached 168,584 in the three-member `GetDeoxysStat` region and 168,780 after `SetBoxMonData` hit the field-sketch cap. The sampled `/proc` and `wait4` counters are reported independently. Three CB2-region records failed: `SetBoxMonData`, `UpdatePartyPokerusTime`, `IsMirageIslandPresent`. The detailed live IR now scales with the largest admitted SCC; **total RSS** also includes the image, catalog, compact records, still-needed callee schemes and allocator retention.

### Coverage: symbols, transfers and budgets are different denominators

* The ELF contains 15,858 `STT_FUNC` rows: 15,471 `.text`, 387 `lib_text`. `GetMonData2/3` and `GetBoxMonData2/3` are exact address-alias pairs, giving 15,856 roots (12 ARM, 15,844 Thumb). All were indexed. Another 57 Thumb entries were reached by direct edges. They are **not** necessarily additional source functions: `GetOpponentMonData` uses `BL` at `0x0806002a` to its own epilogue at `0x0806079a`.
* Of 15,913 records, **15,576 (97.88%)** produced summaries. **6,440** have no unresolved-transfer/call/body marker, **9,136** are analyzed with one, and **337** failed. Of the 6,440, only 2,801 also have neither unknown read nor unknown write. Across all records there are 12,761 with unknown reads and 11,599 with unknown writes. May-effects and structural evidence are not complete execution coverage.
* **337 bounded failures:** 326 exceeded 1,000,000 materialized field-target/provenance slots, seven exceeded the 1,000,000-row/candidate-insert relation limit, two exceeded 16,000,000 affine projection work units, and two exceeded the affine projection state limit. No `BlockLimit` or 100k-node module wall. These are work/representation bounds, not claimed byte limits. Failing rows consumed 33.188 s of attributable time including 31.819 s in Retypd. The index keeps their identities and diagnostics, not partial types presented as solved.
* Discovery recorded 1,421 residual indirect sites in 1,409 functions; 12 `IndirectAnalysisLimit`, two `IndirectLimit`, and 25 `Unavailable` sites (12 functions). Categories overlap. The box getter and setter tables have 69 and 65 distinct ROM destinations against a cap of 64. `CallCallbacks` is different: `gMain.callback2` loaded at `0x0800052a` reaches the mutable `_call_via_r0` thunk (`bx r0`). A trace witness would not prove its remaining targets absent.
* All **17** Emerald unsupported-site diagnostics were Thumb `SVC/SWI`: 15 BIOS library wrappers, sound BIOS `#0x2a` (`0x082e04b0`), and `RunScriptCommand`'s inline HALT `#2` (`0x08098d64`). Discovery stops at such an instruction, so e.g. `SoftReset`'s adjacent `svc #0` after a diagnosed `svc #1` is not counted twice. These are diagnosed reached sites, not every unsupported encoding that could ever execute.
* SM64: 25 analyzed, 14 without an unresolved marker, 12 global clusters, zero recovered pointer cells or strided tables in this boot view. Eleven unsupported sites in nine bodies: four `CACHE`, five `MFC0`, two `MTC0` (e.g. `0xffffffff80324648` word `bd100000`; `0xffffffff80327e10` word `409b7000`). None of these eleven was COP1. Two other indirects remain open. No RSP code, DMA-loaded overlay or rest-of-ROM code coverage is implied.

### Query costs and what the index buys

| Fresh process on the full index | Wall ms | Peak KiB | Output bytes |
|---|---|---|---|
| `--who-touches 0x03005d90` | 151.167 | 71,816 | 498,289 |
| `--global-struct 0x03005d8c` | 150.830 | 71,872 | 544,516 |
| `--global-struct 0x02024084` | 152.781 | 71,752 | 1,028,303 |
| `--callers ReadKeys` | 124.197 | 49,560 | 274 |

Each process opens, decompresses, parses and validates the index before answering. Includes formatting/writing its answer, not terminal rendering. The seven named-global queries took 148.931–159.713 ms; `--stats --top-globals 10` took 175.063 ms. No relifting. 24,636 labels, 2,488 observed direct global layouts, 159 pointer cells, 2,152 constant-base strided table groups. Per-site counts: 37,176 direct, 17,082 through pointer cells, 20,120 strided; observation classes are not disjoint.

Selected fields from the actual query output, omitting intervening rows and most witnesses. **R/W count static sites, not executions.** Absolute storage and the unknown pointee of a mutable pointer cell are different objects. Array offsets are zero-index coordinates, not proved allocation extents or array lengths.

```text
gSaveBlock1Ptr  0x03005d8c  cell bv32 R1120 W1
  pointee +0x0 bv16 R42 W11; +0x2 bv16 R40 W8
  W SetPlayerCoordsFromWarp @0x08084b7e, @0x08084b88
gSaveBlock2Ptr  0x03005d90  cell bv32 R1269 W2
  pointee +0x8 bv8 R66 W1; +0x9 bv8 R13 W9
gBattleResources 0x020244a8 cell bv32 R187 W2; read at BattleStartClearSetData @0x08039faa
gMain           0x030022c0  +0x4 bv32 R9 W2 (CallCallbacks @0x0800052a)
                            +0x2a bv16 R0 W2 (InitKeys @0x080005d4)
gBattleMons     0x02024084  stride 88: +0x0 bv16 R18 W0; +0x6 bv16 R5 W0
                            +0x14 retains bv8, bv16 and bv32 observations
gBattleMoves    0x0831c898  stride 12: +0..+8 bv8, R28/29/20/5/7/2/18/3/5, W0
                            other sites use stride 4; not merged with stride 12
gSprites        0x02020630  stride 68: +0x5 bv8 R210 W178
gTasks          0x03005e00  stride 40: +0x0 bv32 R18 W468; +0x8 bv16 R610 W524
                            W Task_WaitForSaveFileErrorWindow @0x0802fa96
```

The witness aggregates preserve distinct widths/directions; coalescing a table does not assert that every byte in the address envelope was touched. `ReadKeys` illustrates the distinction between an ABI register surviving and a C return value:

```text
Callers of ReadKeys@0x80005e4/ctx1
  AgbMain@0x80003a4/ctx1 via direct (proved) at 0x800042c/ctx1 continuation-reads=[1]
  unknown callers possible (open world)
```

The index marks 2,491 output-register cases caller-dead among **known callers only**. It does **not** mark `ReadKeys.r1` dead. Looking at the code: the reset path reads `gMain.heldKeysRaw` into a fresh `r1` at `0x08000436`; on the bypass path a nested call overwrites `r1` before reading it (`0x0808769c` or `0x080876b2`). The backward caller-use analysis cannot treat callee *may*-writes as *must*-kills; later opaque calls therefore keep a possible `r1` use alive. The real useful result is the global write at `0x08000636`. Removing this false positive requires a normal-return must-overwrite transfer, not declaring all caller-saved registers dead.

## 2. Independent engineering second opinion

1. **Share inherited field sketches and their witnesses before raising any limits.** 326/337 failures were sketch capacity, and nine of the ten slowest bodies failed. `solve/shape.rs` computes per-component, per-field alternatives; nodes without their own observation should reference that set rather than duplicate it. Preserve own-field precedence and make `layout.rs` consume it without re-expanding. Judge this by newly recovered witnesses and peak RSS as well as time to rejection. The 31.819 s in failed Retypd rows includes work *before* materialization, not 31.819 s of measured copying.
2. **Measure and specialize the type-closure kernel, not the instruction decoder.** The solver alone used 58.685 s; scheme projection used 0.639 s. Separate rule setup, variance closure, affine propagation and sketch materialization before implementing deltas. One promising workload is an exact constant field-ID specialization: 31/34 `GetMonData2` sites in `ExtractMonDataToSummaryStruct` explicitly write an immediate `r1` in the call block, as do 11/11 in `UpdateHealthboxAttribute`. Cache a bounded, guarded interface for that argument and retain the generic one for nonconstant calls. This is a hypothesis worth testing, not a measured speedup.
3. **Avoid repeating canonicalization without retaining all bodies.** Discovery took 16.155 s, 9.849 s in linking/canonicalization and only 1.203 s in decode. Instrument catalog vs reload, then test a byte-bounded cache or a cheaper catalog that reproduces exactly the same edges and byte provenance. Keeping every canonical SSA body in RAM would lose the main CB2 improvement. Likewise, SCC-local effects/layout/recording took 7.357 s: measure repeated scans of identical shape memberships before optimizing the 22 ms global merge.
4. **For interactive use, reuse one loaded index and one global census.** A cold CLI call already answers in 0.12–0.18 s; printing a megabyte of witnesses is less useful to an LLM than a field summary and one representative PC per claim. Offer paged evidence, with the exhaustive list still available. A new on-disk database, faster compression, broad SCC parallelism and JIT tuning are not the first remedies: encoding costs 0.2 s, and concurrent heavy solves would trade unmeasured speed for higher peak memory.

**Capability priorities.** Distinguish shared epilogues and interworking callback thunks from real source-level calls using byte provenance; add must-overwrite-on-normal-return summaries independently of may-effects. Make IRQ/BIOS and MIPS system-control/cache effects explicit before claiming more coverage. For larger N64 programs, require a segment/overlay map or witnessed load epoch before treating a PC as mapped executable code. Keep `image, context, PC, width, contracts, origin` on each query result across ISAs; a declared label, observed field, dynamically seen callback, bounded-fuzz receipt and exhaustive proof answer different questions. [REPORT.md](REPORT.md) records the opt-in rule-pack, Mem2Reg and L3 comparisons; they are not optimizations secretly included in this canonical sweep.

## 3. Re-profile: shared sketches, guarded summaries and bounded witnesses

Baseline: `9df15a6754` (sections 1–2). After: `ef1811b4e6`, the same release configuration, ROM digests and fresh-process methodology. One serial observation per command, not a median. The after index explicitly opts in to **aligned value-preserving private stack byte RAM for guarded interfaces only**; generic effects and executable canonical L1 do not acquire that assumption. SM64 still uses the default contract. The two schemas differ: rebuild the v2 snapshot instead of reading an absent v1 liveness fact as an empty set.

```sh
CARGO_NET_OFFLINE=true cargo build --locked --release -p ir-cli   # target/release/custom-ir
python3 tools/profile_index.py --out target/retypd-scaling/final --private-stack-values \
  --emerald ../Github/pokeemerald --sm64 '/home/dennis/Desktop/Super Mario 64 (USA).n64'
I=target/release/custom-ir; DB=target/retypd-scaling/final/emerald-all.index
export POKEEMERALD_DIR=../Github/pokeemerald
"$I" query "$DB" --callers ReadKeys
"$I" query "$DB" --global-struct gSaveBlock1Ptr --offset +0x490 --reads-only
"$I" inspect --real --symbol CalculateBaseDamage --max-functions 1 --index "$DB" --format brief \
  --view clean --mem2reg --use-summaries --project project
```

| Full Emerald, same ROM | Before | After |
|---|---|---|
| Indexed function records | 15913 | 15913 |
| Analyzed | 15576 | 15871 |
| Failed | 337 | 42 |
| Wall (s) | 94.161931 | 126.819 |
| Peak RSS (KiB) | 483460 | 580796 |
| Compressed index (bytes) | 1750448 | 1821802 |

15,858 ELF rows → 15,856 distinct entries plus 57 discoveries in both runs. Coverage improved by **295 net functions**, not by skipping work: 315 previous failures now succeed, 22 still fail, and 20 formerly successful entries now hit bounds (19 closure, 1 affine state). The 1,000,000-slot field-sketch cap remains enforced against distinct stored slots. Failures *at that cap*: **326 → 0**. Remaining: 35 relation-budget, 5 affine-state, 2 affine-work. A record with unsupported instructions, unknown effects or indirect callers can succeed without being exhaustive. SM64 boot still reports 11 unsupported sites in 25 successful records.

| Cluster (canonical discovery) | Before: analyzed/failed · wall · RSS | After: analyzed/failed · wall · RSS |
|---|---|---|
| emerald-cb2-overworld | 355 / 3 · 1.1578 s · 167,856 KiB | 358 / 0 · 1.0959 s · 111,252 KiB |
| emerald-agb-main | 296 / 0 · 0.6072 s · 106,068 KiB | 296 / 0 · 0.6543 s · 105,848 KiB |
| emerald-summary-getter | — | 22 / 0 · 0.8695 s · 207,936 KiB |
| emerald-calculate-base-damage | 1 / 0 · 0.1768 s · 112,424 KiB | 1 / 0 · 0.2058 s · 109,772 KiB |
| sm64-boot | 25 / 0 · 0.0476 s · 23,276 KiB | 25 / 0 · 0.0539 s · 23,328 KiB |

| Disjoint full-ROM phase | Before s | After s |
|---|---|---|
| image/symbols | 0.050 | 0.050 |
| decode | 1.203 | 0.523 |
| canonical | 9.849 | 4.693 |
| value/frame/stride | 2.402 | 10.893 |
| Retypd | 62.553 | 98.705 |
| SCC aggregation | 7.357 | 4.677 |
| cross-module globals | 0.022 | 0.025 |
| encode | 0.200 | 0.221 |
| RSS sampling | 0.408 | 0.397 |
| other discovery | 5.102 | 3.821 |
| remainder | 5.015 | 2.815 |

**Retypd breakdown** (nested in 98.705 s above; never added again):

| Sub-stage | After s | % of Retypd |
|---|---|---|
| rule_setup | 6.209 | 6.29 |
| variance_closure | 51.185 | 51.86 |
| affine_projection | 22.247 | 22.54 |
| sketch_record | 2.702 | 2.74 |
| scalar_evidence | 5.846 | 5.92 |
| scheme_projection | 2.618 | 2.65 |
| other interface / instrumentation | 7.898 | 8.00 |

The closure kernel totals 91.245 s. The specialization kernel subset is 1.447 s, **not** the entire cost of specialization: guard analysis, restricted CFG preparation and interfaces also cost time. 2,042 variants built, 7,861 applications, 28,173 fallbacks to generic interfaces; 371,494 aggregate guarded-solve nodes, 23,965 peak held under a 24,000-node cap. Generic conservative effects remain in force. In the 22-function getter closure, 21/34 canonical `GetMonData2` calls in `ExtractMonDataToSummaryStruct` used an exact guarded interface; nonmatching sites kept the generic one. In the separate `SetDisplayMonData` closure all 16 getter sites matched, including `0x080cec30` → `GetMonData2(r1=65)` and `0x080ced40` → `GetBoxMonData2(r1=1)`. These are exact call-site witnesses, not a closed world of field IDs.

The bounded canonical body cache served 1,391 RAM + 14,522 spool hits, **zero re-lifts**, 8,388,575 RAM bytes and 86,507,909 spool bytes. Its enabled/disabled controls compare index bytes and provenance; v1 and v2 indices as a whole are intentionally different.

### Precision at real sites

Each row uses `--symbol NAME --max-functions 1 --format brief`. `stack` = `--view clean --mem2reg`; `l3` adds `--use-summaries --project project`; `aligned` additionally opts into `--assume-aligned-loads`. The first three keep ARM7 load rotation semantics; Mem2Reg/ABI-private L3 are conditional analysis views, not lossless executable IR.

| Function | L1 view | Before blocks/ops/shapes | After blocks/ops/shapes |
|---|---|---|---|
| CB2_Overworld | canonical | 8 / 67 / 1 | 8 / 67 / 1 |
| CB2_Overworld | stack | 8 / 61 / 1 | 8 / 61 / 1 |
| CB2_Overworld | l3 | 8 / 61 / 1 | 7 / 30 / 1 |
| CB2_Overworld | aligned | 8 / 61 / 1 | 7 / 30 / 1 |
| AgbMain | canonical | 43 / 257 / 5 | 43 / 257 / 5 |
| AgbMain | stack | 43 / 256 / 5 | 43 / 256 / 5 |
| AgbMain | l3 | 43 / 256 / 5 | 43 / 139 / 5 |
| AgbMain | aligned | 43 / 253 / 5 | 43 / 136 / 5 |
| ExtractMonDataToSummaryStruct | canonical | 62 / 736 / 7 | 62 / 736 / 7 |
| ExtractMonDataToSummaryStruct | stack | 62 / 702 / 7 | 62 / 702 / 7 |
| ExtractMonDataToSummaryStruct | l3 | 62 / 702 / 7 | 62 / 442 / 7 |
| ExtractMonDataToSummaryStruct | aligned | 59 / 693 / 7 | 59 / 433 / 7 |
| CalculateBaseDamage | canonical | 281 / 2751 / 17 | 281 / 2751 / 17 |
| CalculateBaseDamage | stack | 281 / 2450 / 21 | 281 / 2254 / 17 |
| CalculateBaseDamage | l3 | 217 / 2042 / 21 | 196 / 971 / 14 |
| CalculateBaseDamage | aligned | 215 / 1756 / 17 | 196 / 881 / 14 |

`CalculateBaseDamage`, without assuming all dynamic loads are aligned: promoted-spill rotations **37 → 0** (stack), **31 → 0** (L3). L3 still has 30 nonstack rotates; deleting them would be wrong. PC/NZCV writes went from 55/172 to **0/0**. LR writes went from 53 to **18**, one for each remaining call under the link-register interface. The ABI-private L3 brief without assumed load alignment shrank from 159,885 to 91,117 bytes. Defender fields at +4, +10, +46 and +76 now share the input pointer, with guest witnesses before and after the held-item calls. `GetMonData2` now reports `0x806a538+0+4*%24, index 0..33` at `0x0806a52e`; `0x0806a45c` was a bias-distribution artifact.

### Query size, liveness and remaining uncertainty

| Query, fresh process | Before ms / stdout bytes | After ms / stdout bytes |
|---|---|---|
| who-touches-03005d90 | 151.167 / 498,289 | 161.022 / 79,503 |
| global-struct-03005d8c | 150.830 / 544,516 | 158.808 / 152,426 |
| global-struct-02024084 | 152.781 / 1,028,303 | 160.818 / 35,948 |
| callers-ReadKeys | 124.197 / 274 | 138.001 / 327 |

The smaller outputs are not faster cold starts: these processes still open and decode the entire, now larger, index. Samples are capped per field; counts are not sampled. Narrow a large layout with `--offset` or use `--all-witnesses` for the underlying sites. Querying `KEYINPUT --reads-only` gives two exact bv16 witnesses (`ReadKeys` at `0x080005e8`, `GetKeyInput` at `0x081d4174`), plus four withheld possible strided overlaps, **not** six proved reads. `gSaveBlock1Ptr +0x490 --reads-only` has no matching observed layout in this index; that is not proof no code reads it.

`ReadKeys` now shows `AgbMain … at 0x800042c/ctx1 continuation-reads=[]` and `caller-dead outputs (among known callers only): [1]`. There are 2,987 caller-dead output cases **among known callers**; every function still allows unknown callers. `UpdateLinkAndCallCallbacks` has two local direct edges and separately reports transitive unresolved transfers. The full-ROM `ExtractMonDataToSummaryStruct` still exceeds the **relation** budget: its 34 original direct getter sites say `continuation-reads=unknown`, not `[]`. The smaller getter closure succeeds; it is not evidence that the full-ROM environment passed.

### Updated engineering assessment

**Prioritize variance closure and imported interface size**, not the field-sketch cap or another decoder rewrite. Variance closure alone takes 51.185 s (40.4% of wall) and relation capacity accounts for 35/42 failures. Affine projection is second at 22.247 s. Profile candidate-row generation per imported field before changing either bound. `InitDomeTrainers` spent 0.759 of 0.935 s in Retypd (15,948 nodes), `SwapHpBarsWithHpText` 0.708 of 0.746 s (19,967 nodes). `InitWindows` instead spent 0.654 of 0.874 s in abstract analysis: cap and measure repeated guard work separately. The optional JSON keeps every per-function row and separately attributes shared SCC work.

**This is a coverage improvement, not a whole-ROM speed or memory win.** Total wall rose 34.7% and peak RSS rose 20.1%, despite halving canonicalization and lowering isolated CB2 peak RSS by 56,604 KiB. The highest full-ROM process watermark was observed at `ExtractMonDataToSummaryStruct` (`0x081c00f0`), 580,796 KiB peak vs 497,020 KiB resident at sampling. Phase-boundary RSS is cumulative and allocator-sensitive, not a measurement of one function's private allocations. This experiment changes both reachable imported evidence and guarded analysis; it does not assign the whole increase to either. Measure generic-vs-specialized closure rows and live allocation sizes before recommending broader specialization or parallel heavy SCCs.

## 4. Condensed Retypd closure: three-way comparison

Same Emerald image (`f3ae088181bf583e55daf962a92bb46f4f1d07b7`), 15,858 ELF symbols / 15,913 records. The last column is release `187b6aa24c`; timed processes ran serially, before the oracle suite. Times are single runs, not confidence intervals. The specialization contract in the last two columns permits private stack loads. The first run did not instrument the Retypd sub-stages.

| Emerald, full sweep | `9df15a6754` | `bbfdec2138` | Condensed |
|---|---:|---:|---:|
| Analyzed / failed | 15,576 / 337 | 15,871 / 42 | **15,886 / 27** |
| Wall, s | 94.162 | 126.819 | **72.779** |
| Peak RSS, KiB (child process) | 483,460 | 580,796 | **768,600** |
| Gzipped index, bytes | 1,750,448 | 1,821,802 | 1,875,225 |
| Image load, s | 0.050 | 0.050 | 0.050 |
| Decode, s | 1.203 | 0.523 | 0.531 |
| Link + canonicalize, s | 9.849 | 4.693 | 4.638 |
| Other discovery, s | 5.102 | 3.821 | 3.996 |
| Value / frame / stride / planning, s | 2.402 | 10.893 | 10.394 |
| Retypd, s | 62.553 | 98.705 | **44.555** |
| SCC aggregation, s | 7.357 | 4.677 | 4.981 |
| Cross-module globals, s | 0.022 | 0.025 | 0.030 |
| Encode, s | 0.200 | 0.221 | 0.231 |
| RSS sampling, s | 0.408 | 0.397 | 0.338 |
| Remaining wall, s | 5.015 | 2.815 | 3.034 |

| Within Retypd (not additive to the table above), s | `9df15a6754` | `bbfdec2138` | Condensed |
|---|---:|---:|---:|
| Rule setup | — | 6.209 | 0.757 |
| Variance closure | — | 51.185 | **4.325** |
| Affine projection | — | 22.247 | **14.305** |
| Sketch recording | — | 2.702 | 3.875 |
| Scalar evidence | — | 5.846 | 7.410 |
| Scheme projection | — | 2.618 | 3.968 |
| Other interfaces / instrumentation | — | 7.898 | 9.914 |

The new closure stores `SuperField` once per mutually reachable base and joins only matching field labels. Original projection target IDs and source witnesses survive condensation. The result is **11.83× faster variance closure**, not an 11.83× faster index. Full wall fell 42.6% from `bbfdec2138`, while peak RSS **rose 32.3%**. The first run had 326 field-sketch-cap failures; the last two had none. The new 27 failures are 13 live relation-row, 11 affine-state, 2 affine-work, and 1 type-node limit; all return failures, not truncated solutions.

| Fresh-process query, ms | `9df15a6754` | `bbfdec2138` | Condensed |
|---|---:|---:|---:|
| `--who-touches 0x03005d90` | 151.167 | 161.022 | 176.611 |
| `--global-struct 0x03005d8c` | 150.830 | 158.808 | 180.327 |
| `--global-struct 0x02024084` | 152.781 | 160.818 | 176.574 |
| `--callers ReadKeys` | 124.197 | 138.001 | 149.831 |

| Independent run | Analyzed / failed | Wall, s | Peak RSS, KiB |
|---|---:|---:|---:|
| CB2_Overworld | 358 / 0 | 0.721 | 105,496 |
| AgbMain | 296 / 0 | 0.501 | 102,472 |
| ExtractMonDataToSummaryStruct cluster | 22 / 0 | 0.415 | 171,956 |
| CalculateBaseDamage alone | 1 / 0 | 0.148 | 105,508 |
| SM64 boot (not a whole-ROM decode) | 25 / 0 | 0.040 | 19,652 |

**Precision at actual call sites.** `ExtractMonDataToSummaryStruct` now also succeeds in the **full-ROM** environment: 31,272 materialized nodes, 62 blocks / 736 ops; all 38 outgoing edges have known continuation reads, including 34 `GetMonData2` calls. The isolated getter cluster still specializes 21/34, and `SetDisplayMonData` still specializes 8 `GetMonData2` + 8 `GetBoxMonData2` calls. Whole-ROM: 2,043 variants built, 7,893 uses, 28,426 generic fallbacks. Exact planning examined 9,907 functions / 52,082 interested lanes in 1.839 s, using 728 in-memory and 9,179 spooled bodies, with **zero re-lifts**. This is not a return to the historical 2.402 s value-analysis stage.

Both `--who-touches gSaveBlock1Ptr --offset +0x490` and `--global-struct` report `field +0x490 bv32 R0 W0; via_call R20 W10`. One witness: `ScrCmd_addmoney` calls `AddMoney` at `0x0809b47c`; its leaf load is `GetMoney@0x080e511a`, its store `SetMoney@0x080e5132`. The pointer-cell address is known, the pointee's concrete address is not. These are counts of distinct witnessed call/leaf observations, not runtime executions or local reads. Only bounded nonrepeating direct-call paths contribute. The index distinguishes PC-literal fetches from loads of external readonly data.

`CalculateBaseDamage` canonical: **281 blocks / 2,751 instructions / 17 shapes**. Clean Mem2Reg + L3 with matched index, no assumed aligned loads: **196 / 952 / 14** (previously 971 instructions). Nine `read_reg[sp]` results remain; **all nine have SSA uses**. Thirty nonstack `ror`s remain, zero PC/NZCV writes. No indexed snapshot for 33 fully inlined signed or 4 unsigned divisions. The retained `AbilityBattleEffects` snapshot names `"gBattleMons"+0x20 [ELF]` at stride 88. `SetBoxMonData` omits 64 local transfers by default and shows all 64 with `--include-local`; the unresolved-local diagnostic remains. `AgbMain@0x0800042c` has `continuation-reads=[]` for `ReadKeys`: r1 is dead among **known callers only**. The scanline DMA slice footer has 14 seed rows instead of repeated site lists; e.g., the write at `0x080ba10c` selects 3 blocks / 37 instructions / 2 terminators / 11 memory reads.

**Engineering assessment.** Affine projection is now the largest individually measured sub-stage: **14.305 s, 19.7% of wall**, and 13/27 failures. Another 13 fail at the live-row limit. The last process watermark sample was in the `_GiveEggFromDaycare` type region (`0x080708c8`, live-row failure); a phase watermark is not an allocation profile. Sample peak allocations by field key and by imported interface there before changing limits. Test callee-interface trimming against the differential oracle: discard no reachable field, directional subtype edge or witness. Do not parallelize large SCC solves yet: transient per-worker peaks would add to an already larger resident set. A bounded small-component experiment needs a measured memory admission threshold. The oracle coverage and separated witnesses are suitable baselines for a hardening/fuzzer round; the data do not make a case for a crate split as a performance fix.

**Reproduce** (a fresh output directory; see §3 for build commands):

```sh
CARGO_NET_OFFLINE=true python3 tools/profile_index.py --out target/retypd-datalog/final \
  --private-stack-values --emerald ../Github/pokeemerald --sm64 '/home/dennis/Desktop/Super Mario 64 (USA).n64'
I=target/release/custom-ir; DB=target/retypd-datalog/final/emerald-all.index
export POKEEMERALD_DIR=../Github/pokeemerald
"$I" query "$DB" --global-struct gSaveBlock1Ptr --offset +0x490 --all-witnesses
"$I" query "$DB" --who-touches gSaveBlock1Ptr --offset +0x490 --all-witnesses
"$I" query "$DB" --callees SetBoxMonData --include-local
"$I" inspect --real --symbol CalculateBaseDamage --max-functions 1 --format brief --view clean \
  --mem2reg --use-summaries --project project --index "$DB"
"$I" inspect --real --symbol ScanlineEffect_InitHBlankDmaTransfer --max-functions 1 --format brief --slice mmio --slice-only
```

## 5. Round 3: copy folding, spill isolation and a compact closure

Same Emerald image and ELF, release builds, `tools/profile_index.py --private-stack-values`, one serial fresh-process run per column (not a median). The first two columns are copied from §4 and were measured at `ef1811b4e6` and `187b6aa24c` (recorded in `bbfdec2138` and `73051a59c4`). `38c5a602fc` was re-measured this round. `d038f9634c` closes the five milestones; `4724006f3f` adds the two review rounds. M3 and M5 left the Emerald index byte-identical to M2's; the review fixes changed 29 records (below).

| Emerald, full sweep | `ef1811b4e6` | `187b6aa24c` | `38c5a602fc` | M2 `c67947e5f7` | `d038f9634c` | **`4724006f3f`** |
|---|---:|---:|---:|---:|---:|---:|
| Analyzed / failed | 15,871 / 42 | 15,886 / 27 | 15,886 / 27 | 15,890 / 23 | 15,890 / 23 | **15,890 / 23** |
| Wall, s | 126.819 | 72.779 | 72.907 | 66.160 | 59.456 | **61.103** |
| Peak RSS, KiB | 580,796 | 768,600 | 774,260 | 654,688 | 602,688 | **603,332** |
| Gzipped index, bytes | 1,821,802 | 1,875,225 | 1,875,225 | 1,897,462 | 1,897,462 | 1,896,628 |
| Value / frame / stride / planning, s | 10.893 | 10.394 | 10.251 | 10.170 | 7.852 | 8.303 |
| Retypd, s | 98.705 | 44.555 | 44.792 | 37.296 | 32.908 | 34.016 |
| … variance closure | 51.185 | 4.325 | 4.422 | 5.717 | 4.619 | 4.711 |
| … affine projection | 22.247 | 14.305 | 14.273 | 8.053 | 6.488 | 6.808 |
| … rule setup | 6.209 | 0.757 | 0.762 | 1.065 | 1.033 | 1.067 |
| … sketch recording | 2.702 | 3.875 | 3.993 | 2.726 | 2.519 | 2.611 |
| … scalar evidence | 5.846 | 7.410 | 7.397 | 6.531 | 6.386 | 6.567 |
| … scheme projection | 2.618 | 3.968 | 3.929 | 4.035 | 4.003 | 4.136 |
| SCC aggregation, s | 4.677 | 4.981 | 5.050 | 5.769 | 5.703 | 5.858 |
| Encode, s | 0.221 | 0.231 | 0.253 | 0.246 | 0.258 | 0.259 |

Against `38c5a602fc` the round cut wall by **16.2%** and peak RSS by **22.1%**; from M2 to the final head, −7.6% wall and −7.8% RSS. The review fixes cost 1.6 s over `d038f9634c` (bounded bucket tables, hash finalizer, the extra charged and checked work). No solver, closure, projection, delegation or record budget changed. M2 raised two limits on purpose: indirect targets per exit from 64 to 128 in discovery and from 16 to 128 in the auxiliary L3 scan. These runs do not isolate the cost of that change.

| Coverage and precision (index and `--stats`) | `38c5a602fc` | M1 `fe71dcafd5` | M2 / `d038f9634c` | `4724006f3f` |
|---|---:|---:|---:|---:|
| Failed: live relation rows / affine state / affine work / node budget | 13 / 11 / 2 / 1 | 26 / 2 / 2 / 1 | 18 / 2 / 2 / 1 | 18 / 2 / 2 / 1 |
| Functions with unresolved local transfers | 1,441 | 1,448 | **749** | 749 |
| … of which without a proved machine return | 1,420 | 1,427 | 730 | 730 |
| Functions with an unresolved indirect effect | 9,412 | 9,405 | **8,259** | 8,259 |
| Proved machine returns (sites) | 14,494 | 14,487 | **15,184** | 15,184 |
| Preserved-register facts (sum over records) | 36,901 | 36,881 | **39,840** | 39,840 |
| Strided observations (incl. strided pointees) | 22,172 | 23,826 | 24,545 | **24,413** |
| Pointer-cell observations | 17,718 | 17,826 | 18,085 | 17,991 |
| Ops in indexed canonical bodies | 1,958,382 | 1,906,341 | 1,906,700 | 1,906,700 |
| `via_call` R / W (pointer-cell layouts) | 2,179 / 1,326 (155) | 2,179 / 1,326 (155) | 2,204 / 1,337 (156) | 2,204 / 1,337 (156) |
| Delegation-truncated functions | — | — | 0 | 0 |

M1 folds zero-identity copies (`add x,0`; after branch idioms are rewritten, `sub x,0` and `adc`/`sbb` with zero operands) and lets stride recovery follow aliases and registers across calls whose imported effects prove preservation. M2 keeps prologue spills private under `AbiPrivateLocals` when every stack address published to a callee is an exact ABI call argument below the spill region, prints that contract in ABI-private index headers, raises the two indirect-target limits and moves the return-address proof into `ir-passes::returns`. The machine-return and unresolved-indirect rows moved at M2: callers whose return-address spill used to count as escaped now prove a machine return.

**The review fixes withdrew 132 strided and 94 pointer-cell observations in 29 functions.** Frame recovery keeps SP and the callee-saved registers across every call, so a callee's restoration proof is now trusted only while no callee below it may clobber one of them. The withdrawn observations had followed a register across such a call.

**Failures moved, they did not disappear.** From `38c5a602fc` to M1, 9 functions left the affine-state category: 2 now succeed and 7 hit the live-row limit. Another 13 successful functions also hit it, and 7 earlier live-row failures succeed. Live-row failures went from 13 to 26: 20 entered, 7 left. More precise copies connect more fields. M2 then recovered 14 live-row failures and introduced 6, a net reduction of 8. All 18 remaining live-row failures sit in the `CreateBoxMon` / `CalculateMonStats` / party-construction cluster, whose `GetMonData2`/`SetMonData` schemes are instantiated dozens of times per caller. `CalculateMonStats` proves a machine return in the single-function brief and in a `--symbol CalculateMonStats --max-functions 256` cluster run (19 functions, measured at M2), but the full sweep still fails it at the row limit. Cluster runs import different callee schemes than the full sweep.

| Stride histogram, R+W by stride (`--global-struct`) | `38c5a602fc` | `4724006f3f` |
|---|---|---|
| `gTasks` (40-byte `Task`) | 40: 6,232 · 8: 486 · 1: 39 | 40: **7,393** · 8: 289 · 1: 38 |
| `gSprites` (68-byte `Sprite`) | 68: 4,224 · 4: 78 · 1: 41 | 68: **4,735** · 4: 62 · 1: 15 |
| `gBattleMons` (88-byte `BattlePokemon`) | 88: 616 · 1: 51 | 88: **656** · 1: 30 |
| `gRngValue` withheld possible overlaps | R180 W246 | R190 W246 |

| Independent run | `38c5a602fc` wall · RSS | `4724006f3f` wall · RSS |
|---|---|---|
| CB2_Overworld | 0.740 s · 108,828 KiB | 0.709 s · 107,212 KiB |
| AgbMain | 0.503 s · 105,276 KiB | 0.473 s · 105,572 KiB |
| ExtractMonDataToSummaryStruct cluster | 0.419 s · 175,792 KiB | 0.381 s · 128,580 KiB |
| CalculateBaseDamage alone | 0.151 s · 107,948 KiB | 0.136 s · 108,104 KiB |
| SM64 boot | 0.039 s · 23,396 KiB | 0.040 s · 21,692 KiB |

Fresh-process queries stay at 0.14–0.20 s (`--callers ReadKeys` 0.148 s, `--global-struct` 0.167–0.176 s, `--stats --top-globals` 0.196 s). The new lookups take the same time in three shell-timed runs each (not in `timings.json`): `--function Random` 0.141–0.143 s, `--find Encrypt` 0.139–0.144 s, `--failures` 0.137–0.140 s. Every query first loads the whole 1.9 MB index (decompress, CRC check, full validation); that equal floor suggests loading dominates [INFERENCE: not profiled]. A sub-0.1 s lookup would need a reader that skips the other records; none was built.

### Where the memory went

Perf sampling of the M2 build over the full sweep (`perf record -e page-faults -c 64 -g`; first touch of new heap pages, which approximates growth to the peak because freed memory is reused without new faults): **58%** of samples were in the field closure: `Bucket::add_super` 33%, `VecDeque<Fact>` growth 20.6%, `BTreeMap<Label, Bucket>` node allocation ~18%, `BTreeSet<Node>` leaves 15% (overlapping call paths). Discovery and canonicalization held about 12%, the ROM read 7.6%. The CPU profile (`-F 499`) had malloc/free at ~13%, SipHash on `ValueId` at ~5%, `project_affected` 4.4%, `Relations::close_with` 4.0%.

M3 changed only storage and traversal sharing:

- the closure uses `u32` ids, interned labels and 16-byte facts (from 40); bucket tables and target/edge sets are sorted vectors that become trees past 64 labels or 256 ids; iteration order is unchanged;
- affine projection reads only the base node and offset, so adjacent observations with the same base and offset share one traversal; each still emits, and is charged for, its own rows and witnesses (a 400-seed clustered-cycle oracle checks this against the path reference);
- the projection memo and the value-analysis environments use an in-crate multiplicative hasher with a MurmurHash3 finalizer where no iteration order is observable.

The profiler records RSS only at new high-water marks, after each region. Current RSS stays at or near the mark (15 of 76 final samples below it), so freed memory mostly stays with the process. The largest step, at the `CreateBoxMon` type region, fell from 161,320 KiB (M2) to 108,444 KiB.

**Callee-interface trimming was measured and not adopted.** Over the full sweep, 56,538 scheme instantiations appended 5,441,873 nodes. Only 11,430 (0.2%, at 12 sites) are weakly disconnected from every bound port, and no formal port was ever left unbound. Projection already keeps only port-reachable nodes, so trimming cannot pay for its code.

### Live checks on the final head

- `CalculateMonStats`, `--view clean --mem2reg --use-summaries --project project --index`: `machine-return (proved under ABI)` at `0x8069002` (absent before); `__divsi3` **1 of 6** sites inlined (before 0); potentially aliased local slots 30 → 22; L1 `read_mem` 43 → 35, `write_mem` 33 → 25. The other five `__divsi3` sites stay retained: the continuation may read `r3`, which the summary does not model.
- `ApplyNewEncryptionKeyToAllEncryptedData`, `--view clean --mem2reg`: five `adc x, 0, 0` before, none now.
- `VBlankIntr --slice mmio --slice-only`: no MMIO site in the function, so it prints `Slice-only selection has no available slice; L1 blocks omitted.`, then the function header and summary with `L1 blocks omitted (no available slice)`: 68 lines (before: the full L1, 303 lines).
- `query --global-struct gSaveBlock1Ptr --offset +0x490` still reports `field +0x490 bv32 R0 W0; via_call R20 W10`; `--failures` lists the 23 failures under 4 reasons; `--function NoSuchFunctionXyz` exits 1; `--top-globals` gives `gSaveBlock1Ptr` one row with separate pointee and labelled cell-storage lines.

**Assessment.** The closure and projection are no longer the dominant costs: Retypd is 56% of wall, with the closure at 4.7 s and projection at 6.8 s; scalar evidence, scheme projection, aggregation and canonical discovery are now comparable. The remaining failures are a precision/budget trade in one Pokémon-construction cluster, not a general limit: measure its relation rows per instantiated `GetMonData2`/`SetMonData` scheme before raising the row limit. Peak RSS now tracks the single largest solve plus allocator retention; a further cut needs a smaller live set for that one solve (region graph sets, projected maps), not more compaction of the closure.

```sh
CARGO_NET_OFFLINE=true cargo build --locked --release -p ir-cli
mkdir -p target/round3-profile/bin-after && cp target/release/custom-ir target/round3-profile/bin-after/
python3 tools/profile_index.py --out target/round3-profile/final --bin-dir target/round3-profile/bin-after \
  --private-stack-values --emerald ../Github/pokeemerald --sm64 '/home/dennis/Desktop/Super Mario 64 (USA).n64'
I=target/release/custom-ir; DB=target/round3-profile/final/emerald-all.index
export POKEEMERALD_DIR=../Github/pokeemerald
"$I" query "$DB" --stats; "$I" query "$DB" --failures; "$I" query "$DB" --global-struct gTasks
"$I" inspect --real --symbol CalculateMonStats --max-functions 1 --format brief --view clean \
  --mem2reg --use-summaries --project project --index "$DB"
```

## 6. Round 4: closure hubs, a variant cache and summary fallbacks

Same Emerald image and ELF. Release builds, `custom-ir inspect --real --index-private-stack-values --index-all --profile-out`, one serial fresh-process run per column under an 8 GiB memory cap (not a median). Round 3 is its release binary (`89f9116`, the `baa32d2` code) re-measured in this round; round 4 is the frozen `eeed62f` (`custom-ir` SHA-256 `defe92f4d47eb37d9fc4cb7fed251469bc43dc9da5ba7c66768288dd27513252`). The last column adds the opt-in `--index-sat-indirect`.

| Emerald, full sweep | Round 3 | **Round 4** | Round 4, `--index-sat-indirect` |
|---|---:|---:|---:|
| Analyzed / failed | 15,890 / 23 | **15,909 / 4** | 15,909 / 4 |
| Wall, s | 61.6 | 63.2 | 63.7 |
| Peak RSS, KiB | 601,556 | 753,256 | 758,044 |
| Gzipped index, bytes | 1,896,628 | 1,880,602 | 1,884,554 |
| Discovery and lift, s | 9.30 | 9.24 | 10.31 |
| Value / frame / stride / planning, s | 8.41 | 11.64 | 11.55 |
| Retypd, s | 34.14 | 33.85 | 33.52 |
| … variance closure | 4.74 | 3.30 | 3.26 |
| … affine projection | 6.93 | 4.82 | 4.77 |
| … rule setup | 1.06 | 0.93 | 0.92 |
| … sketch recording | 2.61 | 1.81 | 1.78 |
| … scalar evidence | 6.61 | 5.75 | 5.70 |
| … scheme projection | 4.07 | 8.98 | 8.92 |
| SCC aggregation, s | 5.92 | 5.02 | 4.95 |
| Largest type region, nodes | 33,905 | 91,200 | 91,200 |

The 19 newly analyzed functions are the round 3 relation-row and node-budget failures (the `CreateBoxMon` / `CalculateMonStats` / party-construction cluster and `GiveMonContestRibbon`). Four failures remain, all affine-projection budgets: `RenderText` and `FontFunc_Braille` (work) and `ScrCmd_givemon` and `MEScrCmd_checkcompat` (state). The round's target of 15,913 was not reached. The live-row cap stayed at 1,000,000.

What changed (`43c4b09`, with review fixes in `7e1e169`):

- **Closure hubs.** A store or load slot with more than 16 super targets goes through one hub node instead of explicit pairs. Hubs are never affine-walk frames. Oracle tests compare reachability, weak components, sketches and evidence with hub-free solves, and a re-solve of every hub region of the Emerald sweep without hubs found no type or scheme difference (356 regions, 45,159 hubs).
- **Variant cache.** Up to 96 keys per callee (from 24). A variant is released once every caller expected to select it has been analyzed; above 128,000 resident nodes the least recently used variants are evicted (none were on Emerald). The planner records at most 2^22 requester entries; past that a callee's variants are only released with its generic scheme.
- **Summary fallbacks** (generic index regions only). A summary over 16,000 nodes, or over the 16 M-step subtype projection budget, is re-derived without oversized callee instances, or withheld; a region over a solve budget retries at the same omission levels. On Emerald: 21 reduced summaries, 1 withheld (`ExtractMonDataToSummaryStruct`), 7 partial regions.
- **Callers of planned callees** use register-aware value analysis, chosen from the planner's demand rather than from which variants are resident, and a register version crosses a call there only where the callee is proved to preserve it.

The cost is memory: peak RSS rises 25% (601,556 → 753,256 KiB), from the larger regions the fallbacks now solve instead of failing (91,200 nodes against 33,905) and from resident variants (peak 108,012 nodes; round 3 capped at 24,000). Retypd time is flat; scheme projection doubles and value analysis grows by 3.2 s, offset by a faster closure and projection.

| Coverage and precision (index and `--stats`) | Round 3 | Round 4 | Round 4, `--index-sat-indirect` |
|---|---:|---:|---:|
| Functions with unresolved local transfers | 749 | 734 | **722** |
| Residual indirect-transfer diagnostics | 720 | 720 | **708** |
| Proved direct calls (external) | 53,126 (60) | 53,126 (8) | **53,360** (8) |
| Proved machine returns (sites) | 15,184 | 15,199 | 15,199 |
| Variant selections used / generic fallbacks | 8,074 / 28,408 | 15,833 / 27,895 | 15,945 / 28,037 |
| Direct / pointer-cell / strided observations | 40,315 / 17,991 / 24,413 | 40,476 / 18,035 / **23,496** | 40,559 / 18,084 / 23,565 |
| Recovered accesses in records | 80,432 | 79,697 | 79,895 |
| `via_call` R / W (pointer-cell layouts) | 2,204 / 1,337 (156) | 2,204 / 1,337 (156) | 2,249 / 1,357 (161) |

**Strided observations fell 3.8% (24,413 → 23,496).** The final review fix makes callers of planned callees carry a callee-saved register across a call only with a preservation proof for that callee; round 3 carried it on the AAPCS callee-saved list alone, which the index contract does not state. Just before that fix the same tree recorded 24,912 strided observations and 81,059 accesses. The functions with unresolved local transfers go from 749 to 734 because 15 of the 19 recovered functions were counted only for their failure.

**`--index-sat-indirect`** gives each residual indirect transfer a bounded SAT/SMT projection (48 blocks, 384 operations, 25,000 gates, 160 calls, 2 M ticks, 4 KiB of ROM and 512 bytes per table window, 128 targets per site), and admits a target set only when the solver proves it exhaustive, the table window is proved to contain every reachable entry, and every target decodes. It closes 12 switch tables (133 targets) in 12 functions whose local bounds the fast static analysis did not finish enumerating, for +0.5 s wall and +4,788 KiB. The other 708 residual sites are 635 return-like transfers through a register or stack slot whose value the bounded projection does not determine, 40 ROM-table dispatches (39 with an out-of-range path into a BL treated as a call, 1 carrying its scaled index across calls), 14 register veneers and 19 other transfers (for example into RAM). When the flag landed (M4), the index without it was byte-identical to the one before the change.

```sh
CARGO_NET_OFFLINE=true cargo build --locked --release -p ir-cli
I=target/release/custom-ir; CK=../Github/pokeemerald
/usr/bin/time -v "$I" inspect --real --checkout $CK --index-private-stack-values --index-all \
  --index-out /tmp/r4.index --profile-out /tmp/r4.profile.json [--index-sat-indirect]
"$I" query /tmp/r4.index --stats; "$I" query /tmp/r4.index --failures
```

## 7. Round 5: the full Emerald index, indirect-call evidence and SM64 jal roots

Same Emerald image and ELF and the same method as §6: release builds, `custom-ir inspect --real --index-private-stack-values --index-all --profile-out`, one serial fresh-process run per column under an 8 GiB memory cap (not a median). Round 4 is its frozen binary (`eeed62f`) re-measured in this round; round 5 is the frozen `d013fcd` (`custom-ir` SHA-256 `ad854fa53e3f97f23d7078b8dd7bdea6c4cea08db14b8eb81c5802934a4278c5`). `tools/profile_index.py --private-stack-values` on the same binary measured the full sweep at 64.3 s and 762,444 KiB.

| Emerald, full sweep | Round 4 | **Round 5** | Round 5, `--index-sat-indirect` |
|---|---:|---:|---:|
| Analyzed / failed | 15,909 / 4 | **15,913 / 0** | 15,913 / 0 |
| Wall, s | 61.5 | 64.5 | 65.7 |
| Peak RSS, KiB | 755,564 | 762,832 | 764,640 |
| Gzipped index, bytes | 1,880,602 | 1,947,175 | 1,951,319 |
| Discovery and lift, s | 9.18 | 9.11 | 10.28 |
| Value / frame / stride / planning, s | 11.49 | 11.52 | 11.51 |
| Retypd, s | 32.69 | 35.56 | 35.57 |
| … variance closure | 3.18 | 3.21 | 3.19 |
| … affine projection | 4.74 | 7.23 | 7.22 |
| … scheme projection | 8.56 | 8.87 | 8.91 |
| SCC aggregation, s | 4.82 | 4.97 | 4.99 |
| Widened regions | — | 12 | 12 |

The four round 4 failures (`RenderText`, `FontFunc_Braille`, `ScrCmd_givemon`, `MEScrCmd_checkcompat`) hit affine-projection budgets. A region whose exact projection exceeds its budget now retries once with shifting cycles that have several affine sources widened after one internal step, before the reduced-region fallback; 12 regions take that path. The retries cost 2.5 s of affine projection. The widened rows are derivable from translated steps but need not be in the exact fixpoint, which the region's diagnostic records. Reduced (21), withheld (1) and partial (7) summaries are unchanged; the withheld summary now keeps its known register interface.

| Coverage and precision (index and `--stats`) | Round 4 | Round 5 | Round 5, `--index-sat-indirect` |
|---|---:|---:|---:|
| Functions with unresolved local transfers | 734 | 730 | **718** |
| Residual indirect-transfer diagnostics | 720 | 720 | **708** |
| Proved direct calls (external) | 53,126 (8) | 53,126 (0) | **53,360** (0) |
| Proved machine returns (sites) | 15,199 | 15,203 | 15,203 |
| Indirect call edges (sites with edges) | — | 11,564 (298) | 11,588 (298) |
| Caller-dead outputs among known callers | 2,701 | 2,639 | 2,639 |
| Variant selections used / generic fallbacks | 15,833 / 27,895 | 15,839 / 27,929 | 15,951 / 28,071 |
| Direct / pointer-cell / strided observations | 40,476 / 18,035 / 23,496 | 40,500 / 18,041 / 23,510 | 40,583 / 18,090 / 23,579 |
| `via_call` R / W (pointer-cell layouts) | 2,204 / 1,337 (156) | 2,204 / 1,337 (156) | 2,249 / 1,357 (161) |

**Indirect-call evidence** (M2) is published as `indirect:*` call edges, never as proved direct calls: of 563 indirect sites, 58 have a proved constant target (58 edges), 6 a bounded read-only table whose every selectable word decodes (65 edges), 180 a read-only table run without proved bounds (4,990), 65 a writable field (53 corroborated by stored code pointers, 6,440), 1 an entry parameter (11), and 253 no classified origin. The sites read 176 distinct table locations and 39 distinct field locations; no site hit the 4,096-edge function allowance or the join budget, and 12,884 trampoline evaluations ran (none refused). Every evidenced target withholds its caller-dead claims: those among known callers fall from 2,701 to 2,639. The index grows by 66,573 bytes (3.5%: the edges and the four recovered functions). The opt-in SAT closure resolves the same 12 tables as in round 4.

### SM64: `jal`-target roots

Round 4 indexed only the 25-function boot closure. `tools/profile_index.py` now also writes a project whose entries are the targets of `jal` words in a linear decode of the mapped 1 MiB boot payload (`0x1000..0x101000` of the normalized ROM, mapped at `0x80246000`): 2,300 distinct targets inside the payload. These are call targets found by a linear sweep, not proof that any of them runs, and no RAM, overlay or RSP code is assumed beyond the payload.

| `custom-ir n64 --project sm64-jal-roots.project --index-all --max-functions 4096` | Round 5 |
|---|---:|
| Records / analyzed / failed | 2,356 / 2,301 / 55 |
| Wall / peak RSS | 8.76 s / 100,640 KiB |
| Gzipped index | 210,898 bytes |
| Blocks / operations | 147,381 / 1,054,009 |
| Proved direct calls (external) / machine returns | 6,885 (718) / 2,154 |
| Unknown calls | 1,044 |
| Observed global layouts / strided tables / widened regions | 671 / 284 / 5 |

- The 55 failures are `no canonical function body`: direct-call targets at or above `0x80378800`, outside the mapped payload.
- Diagnostics: 2,154 machine returns, 305 residual indirect transfers, 156 `BlockLimit` sites in 62 functions (512 lifted blocks per function), 39 `ReadOnlyBytesUnavailable` (ROM file bytes are not declared immutable RDRAM), and 22 `UnsupportedInstruction` sites in 17 functions: 10 `MFC0`, 9 `CACHE`, 3 `MTC0`. No COP1 instruction is unsupported.
- **Code-pointer evidence finds no site on SM64** (0 sites, 0 edges): the 1,044 unknown calls stay unknown. The cause was not investigated; the MIPS lifter emits `jalr` as a link write and a register-target transfer.
- **COP1.** The linear sweep (data look-alikes included) contains 9,123 `lwc1`, 7,411 single-format, 5,435 `swc1`, 5,230 `mtc1`, 1,530 `bc1`, 888 word-format, 820 `mfc1`, 727 double-format, 334 `ldc1`, 161 `sdc1`, 107 `cfc1`, 93 `ctc1`, 42 `dmtc1` and 7 long-format words, and 556 COP1 words with an invalid format (data). COP1 arithmetic lifts to `Op::Fp`; the index treats its results as unknown values (no floating-point folding), so FP code costs coverage but no failure. `ir-sat` lowers `Op::Fp` to `QF_FP` only in `check` and `verify`, which this sweep does not run.
- The boot-closure run is unchanged: 25 / 0 in 0.04 s; 21,408 KiB (round 4) and 21,624 KiB (round 5) peak RSS when run directly (the profile driver's own run reports 34,156 KiB).
- At this scale `inspect`, `brief` and `--emit-ir` over the whole closure stop at the whole-module type-inference budget ("type constraints exceed analysis node budget", measured on the M3 build); the index path succeeds.

```sh
CARGO_NET_OFFLINE=true cargo build --locked --release -p ir-cli
python3 tools/profile_index.py --out target/round5-profile --bin-dir target/release --private-stack-values \
  --emerald ../Github/pokeemerald --sm64 '/home/dennis/Desktop/Super Mario 64 (USA).n64'
I=target/release/custom-ir; CK=../Github/pokeemerald
/usr/bin/time -v "$I" inspect --real --checkout $CK --index-private-stack-values --index-all \
  --index-out /tmp/r5.index --profile-out /tmp/r5.profile.json [--index-sat-indirect]
"$I" query /tmp/r5.index --stats; "$I" query target/round5-profile/sm64-jal-roots.index --stats
```

## 8. Round 6: MIPS `jalr` computed calls and the frozen index

The method is §7's: release builds, one serial fresh-process run per column under
an 8 GiB memory cap (not a median). Round 5 is §7's published run of `d013fcd`.
Round 6 is the frozen `adc7855` (`custom-ir` SHA-256
`6e7c3b5b1cd7b8626743146bb44892e70c8fb950768c0c78474afb860e2206b0`).

| Emerald, full sweep | Round 5 | **Round 6** |
|---|---:|---:|
| Analyzed / failed | 15,913 / 0 | 15,913 / 0 |
| Wall, s | 64.5 | 65.8 |
| Peak RSS, KiB | 762,832 | 763,108 |
| Gzipped index, bytes | 1,947,175 | 1,947,175 |
| Discovery and lift, s | 9.11 | 9.30 |
| Value / frame / stride / planning, s | 11.52 | 11.67 |
| Retypd, s | 35.56 | 36.31 |
| SCC aggregation, s | 4.97 | 5.07 |
| Indirect call edges (sites with edges) | 11,564 (298) | 11,564 (298) |
| Caller-dead outputs among known callers | 2,639 | 2,639 |

`query --stats` is identical for the two rounds. Round 6 changes nothing the
GBA index computes:
- **Computed calls.** M4's call handling applies only to computed calls, and the
  Thumb/ARM lifter produces none: indirect calls go through `bl _call_via_rN`.
- **Caller-dead accounting.** The stricter M4/M5 accounting changes only targets
  of computed-call, witnessed or hinted edges, and this index has none.
- **Presentation.** ELF labels and register names are added only when queries
  print.

The timing differences are run-to-run noise of one serial run each (±2%).

### SM64: `jal`-target roots with `jalr` computed calls

Same project as §7 (2,300 linear `jal` targets in the mapped boot payload),
`n64 --index-all --max-functions 4096`. Round 5 is its frozen binary re-measured
in this round.

| | Round 5 | **Round 6** |
|---|---:|---:|
| Records / analyzed / failed | 2,356 / 2,301 / 55 | 2,356 / 2,301 / 55 |
| Blocks / operations | 147,381 / 1,054,009 | 147,444 / 1,054,093 |
| Proved direct calls (external) / machine returns | 6,885 (718) / 2,154 | 6,894 (722) / 2,155 |
| Unknown calls | 1,044 | 1,055 |
| Indirect call sites: field / unclassified | 0 | **17**: 3 / 14 |
| Indirect call edges / `static_call` edges | 0 / 0 | 0 / 0 |
| Gzipped index, bytes | 210,898 | 210,994 |
| Wall / peak RSS | 8.87 s / 100,472 KiB | 8.99 s / 101,040 KiB |

- **`jalr` as computed calls.** A `jalr` that links `$ra` is now a computed call
  (the delay slot runs first, and the target is the pre-delay-slot register).
  17 sites in analyzed functions become indirect call sites. Round 5 counted none
  because `jalr` was a link write plus a register jump. Nine `jalr` sites with
  constant targets become proved direct calls. There are 11 more unknown calls,
  because computed calls are calls now.
- **No edges (negative result).**
  - The 3 field sites read 2 RDRAM locations that no analyzed function stores a
    constant code pointer to.
  - The 14 unclassified sites load `$t9` through struct pointers that are not
    fixed.
  - No site reads a table: the ROM file's bytes are not declared immutable
    RDRAM (`ReadOnlyBytesUnavailable` stays at 39 sites), so no read-only table
    exists.

  The linear sweep of the payload contains 85 `jalr $ra` words, 84 through
  `$t9`. Why the other 68 produce no site (unreached code, functions outside the
  closure, or data that looks like code) was not checked one by one.
- **Other diagnostics** are as in §7: residual indirect transfers (305), block
  limits (156) and unsupported instructions (22).

```sh
I=target/release/custom-ir; CK=../Github/pokeemerald
/usr/bin/time -v "$I" inspect --real --checkout $CK --index-private-stack-values --index-all \
  --index-out /tmp/r6.index --profile-out /tmp/r6.profile.json
"$I" n64 --rom 'Super Mario 64 (USA).n64' --project target/round5-profile/sm64-jal-roots.project \
  --max-functions 4096 --index-all --index-out /tmp/sm64.index --profile-out /tmp/sm64.profile.json
"$I" query /tmp/r6.index --stats; "$I" query /tmp/sm64.index --stats
```

## 9. Round 7: site coverage and O32 pointer cells

Release `7fbf38bf9c`, SHA-256 `843aa9106b08ac2f1c659ebb2533bdb5730fd1f5ee4b3fbc6c68746bc10edc8a`.
Same inputs and root selection as §8. One fresh process per index with an
8 GiB limit; other verification jobs were active. The timings are not medians.

| Emerald, full executable ELF map | R6 | R7 |
|---|---:|---:|
| Analyzed / failed | 15,913 / 0 | 15,913 / 0 |
| All sites: closed / partial / open | not inventoried | 677 / 234 / 959 |
| Trampoline calls: closed / partial / open | not inventoried | 64 / 234 / 265 |
| Code-pointer call edges | 11,564 | 11,564 |
| Gzipped index, bytes | 1,947,175 | 2,042,518 |
| Wall, s / peak RSS, KiB | 65.8 / 763,108 | 77.43 / 760,808 |

`CallCallbacks` bb1 has corroborated field evidence, not a closed target set.
Its bb4 is now visible without an edge: `unclassified_origin`. The index does
not establish the field address or a writer for that second site. Counts of
known edges alone previously concealed this distinction.

| SM64, boot mapping + 2,300 `jal` roots | R6 | R7 default | R7 immutable boot |
|---|---:|---:|---:|
| Records / failed | 2,356 / 55 | 2,356 / 55 | 2,357 / 56 |
| Pointer-cell layouts | 0 | 53 | 13 |
| Computed calls | 17 | 17 | 16 |
| All sites: closed / partial / open | not inventoried | 0 / 0 / 305 | 6 / 4 / 275 |
| Code-pointer call edges | 0 | 0 | 0 |
| Gzipped index, bytes | 210,994 | 265,113 | 255,085 |
| Wall, s / peak RSS, KiB | 8.99 / 101,040 | 9.87 / 100,320 | 9.43 / 96,196 |

Without immutability, all 17 computed calls are open (3 field, 14 unclassified).
The other 288 sites are jumps. Under the stronger contract, 3 computed calls
are exhaustive constants and 13 remain open. The 269 jumps account for the
other 3 closed sites and all 4 partial sites. Discovery resolution is not an
additional code-pointer call edge. `query --stats` counts all three site kinds;
the profile's historical `indirect.sites` counts calls, not the whole inventory.
Failed functions have no inventory; they do not prove an absence of sites.

`--global-struct 0x80361160` now distinguishes the 4-byte O32 pointer cell from
64-bit address arithmetic. The default profile has 4,011 direct reads at that
location and 5,730 through-cell observations across all locations. An immutable
boot payload changes which loads and branches survive folding; it is a
different assumption and population, not a strictly more precise analysis of
the default population. Text `--emit-ir` produced 2,301 functions (41,844,634
bytes) from the default whole closure without type inference.

## 10. Round 8: bounded comparisons

These are paired single-root observations, **not** a rerun of §9's 2,300-root
SM64 profile. R7 is the handoff source at `28d4308284`, rebuilt separately.
R8 is the release identified in [REPORT](REPORT.md#round-8-what-crosses-a-call).
Both use the same normalized ROM (`9bef1128717f958171a4afac3ed78ee2bb4e86ce`).

| Boot memory contract | FP leaf `0x802a3634`: inputs → possible outputs | Switch `0x802abc04`: ROM-static local jump edges |
|---|---|---:|
| R7 default | none → none | Unresolved; immutable bytes unavailable |
| R8 default | `$f4,$f12,$fcsr` → `$f0,$f4,$fcsr` | 0 |
| R8 explicit 20 bytes | same as R8 default | 5 |
| R8 whole boot payload | same as R8 default | 5 |

The explicit contract selected `[0xffffffff80337974, 0xffffffff80337988)`,
the five indexed words read by the switch. All five edges had the resolver's
`residual_exhaustive` flag. This is a result **under the stated assumption**,
not section discovery or proof that RDRAM never changes. The selected-range
dossier had no extra immutable literal; the whole-payload dossier had one.
This does not measure image-wide pointer-cell counts or computed-call coverage.

In Emerald, all 13 strided access annotations in `DestroyTask` already used
scale 40 on R7; all 13 still do on R8. That observation does not justify
rewriting unrelated scale-8 observations as scale 40. On `ModifyStatByNature`,
the benchmark's structured-event consumer counted **one** `__udivsi3` receipt
application, unguarded, with no refusal. This smoke exercises the accounting,
not a 452-caller comparison. No C sources from either game were used.

## 11. Round 9: frozen whole-image measurements

Release SHA-256 `04bf600567337f8635c5d7d776d79a441fa8a39c99a9f108d877e6fa162605f8`.
The Emerald ELF and ROM were paired (`f3ae088181bf583e55daf962a92bb46f4f1d07b7`
ROM SHA-1); SM64 used the normalized image from §10. Inputs were binaries, ELF
metadata and entry manifests, not game sources. Counts below are observations
from the full indexes, not extrapolations from individual functions.

### Emerald

| Observable | R7 | R8 full-image audit | R9 | R9 target |
|---|---:|---:|---:|---:|
| Failed functions | 0 | 1 | 0 | 0 |
| Local pointer-cell layouts | 160 | 146 | 161 | ≥160 |
| Strided observations | 23,510 | 23,248 | 27,614 | ≥24,413 |
| Delegated read observations | 2,204 | 1,885 | 4,488 | ≥2,204 |
| Delegated write observations | 1,337 | 1,101 | 1,682 | ≥1,337 |
| Direct / through-cell observations | 40,500 / 18,041 | — | 38,588 / 17,822 | — |
| Indirect sites: closed / partial / open | 677 / 234 / 959 | — | 700 / 323 / 847 | — |

R7 figures are from its archived full-index stats; **24,413** is the earlier
strided-observation threshold, not R7's recorded value. A dash means not
measured here. R9 analyzed all **15,913** functions in 101.99 s, peak RSS
930,392 KiB. `GetRibbonCount` retains 17 direct `GetMonData2` calls; its
diagnostic explicitly says some callee type constraints were withheld or
reduced. Zero failed functions does not mean every type or transfer is known.

The local layout count excludes delegated-only cells. A fixed-address word
load plus a bounded byte index can identify a strided pointee without knowing
the pointer value or array length. The 156 layouts with `via_call` evidence
are reported separately; no delegated witness budget was exhausted.
For example, `GetTrainerHillOpponentClass` loads the word at `0x0203cf58` and
reads a byte at `loaded_word + 0x16 + index` (`0x081d5544`, index 0–255).
It also indexes a separate absolute table. Neither table was assumed to have
256 valid elements.

`CallCallbacks` bb1 has four corroborated candidates. At bb4, the cell
`0x030022c4` (`gMain+4`) has 196 candidates conditional on open-call ABI
preservation. One writer PC is `0x08000542` in `SetMainCallback2`, storing
its caller-supplied `r0`. `RunTasks` bb4 has 542 conditional candidates;
some retained writers are to other possible addresses in the inferred range.
Neither list is exhaustive, and the 32-writer cap is not a target-set bound.

### SM64

Both R9 runs use 2,301 roots (boot entry plus 2,300 `jal` targets). The
explicit immutable range is **only** `[0xffffffff80337974,0xffffffff80337988)`,
the five switch words audited in §10. It does not declare all `.rodata` or
the entire boot payload immutable.

| Observable | R7 default | R9 default | R9 explicit 20 bytes |
|---|---:|---:|---:|
| Records / failed | 2,356 / 55 | 2,356 / 55 | 2,356 / 55 |
| Local pointer-cell layouts | 53 | 52 | 52 |
| Through-cell observations | 5,730 | 5,729 | 5,729 |
| Closed / partial / open sites | 0 / 0 / 305 | 0 / 0 / 305 | 1 / 0 / 304 |
| Computed calls / jumps | 17 / 288 | 17 / 288 | 17 / 288 |
| Index bytes (gzip) | 265,113 | 347,934 | 348,081 |
| Wall time (s) | 9.87 | 52.06 | 44.29 |
| Peak RSS (KiB) | 100,320 | 794,104 | 795,432 |

These are whole-index elapsed times and process peaks, not isolated
microbenchmarks. R9 used substantially more memory than R7. R7's much
stronger whole-boot immutability experiment (13 layouts, 5,055 through-cell
observations) is **not** the comparator for the R9 20-byte contract. All 55
failed records report `no canonical function body` and have no site inventory.

In both R9 indexes, **235** functions report any of `$f4,$f6,$f8,$f10,$f18`
as inputs, down from 1,185 in the R8 full-image audit. The individual counts
are 75, 129, 37, 40 and 101 respectively; a function may appear in several.
These are possible machine inputs, not 235 proven false positives. O32 tests
distinguish a full `sd`/`ld` restore from `sw`/`lw`, which sign-extends the
loaded word and cannot preserve arbitrary high bits.

At `0x802a3e30`, the indirect call at `0x802a3e60` is **Parameter / Open**:
`$a0`, stride 4, signed-bv32 sum, zero inner and outer displacements. The
spill/reload is ABI-private evidence; the target table contents are unknown.
Seven direct callers are witnessed. At `0x802a7ffc` in `0x802a7fbc`, as at
the other six sites, continuation demand is only `$v0,$v1`. These are possible
result lanes, not evidence that the game-level function returns two values.

`0x8024b798` is a setter, **not** an indirect-call site. PC `0x8024b7ac`
stores the low 32 bits of `$a1` at `0xffffffff8033b240`. The two consumers at
`0x8024b814` and `0x8024b8a8` remain **Field / Open**: no stored target was
admitted as code by this project. A store witness alone does not add a call edge.

### Emerald receipt sweep

`tools/bench_emerald.py` selected all 452 indexed direct callers, without
`--limit-callers`, once for each receipt contract. Counts are application
events from `custom-ir-check-v2`, **not** unique callers or proofs that a
guard was always true. Helper order is `__udivsi3 / __divsi3 / __modsi3`.
The current sweep requires `custom-ir-check-v3`; the table records the earlier run.

| Contract | Applied | Of those, guarded | Inconclusive callers | Refused runs |
|---|---:|---:|---:|---:|
| r0 only | 124 / 303 / 80 | 0 / 0 / 45 | 39 | 0 |
| Extra results | 125 / 315 / 79 | 0 / 0 / 44 | 37 | 0 |
| Extra results, nonzero divisor | 118 / 272 / 82 | 14 / 95 / 47 | 128 | 0 |

The five real exact-total demos and nine division receipt exports all passed.
`__modsi3` uses its own dividend bound in all three variants. The complete run
took 269.85 s in an 8 GiB cgroup. The SHA-256 recorded by the sweep matched
the release executable that produced the indexes.

### Reproduction

`B` is the frozen release binary, `C` is the paired Emerald checkout, `ROM`
is the normalized-compatible SM64 image, and `D` is a fresh output directory.
The `sm64-default` and `sm64-range` project directories contain the root lists
and memory contracts, not game code.
The local evidence bundle is `~/.cache/custom_ir-round9-48ed2eb423-evidence.tar.gz`
(SHA-256 `392ee5b5e22eba61cc6ec470a33616a6f91cc4b0e239338329719e24c437f355`).
It includes both manifests, gate commands, logs, inventories, the sweep
summary and owned compiler-fixture evidence; it does not redistribute either
commercial game image.

```sh
"$B" inspect --real --checkout "$C" --index-private-stack-values --index-all \
  --index-out "$D/emerald.index" --profile-out "$D/emerald.profile.json"
"$B" query "$D/emerald.index" --stats
for p in sm64-default sm64-range; do
  "$B" n64 --rom "$ROM" --project "$D/$p" --max-functions 4096 --index-all \
    --index-out "$D/$p.index" --profile-out "$D/$p.profile.json"
  "$B" query "$D/$p.index" --stats
done
systemd-run --user --scope -p MemoryMax=8G python3 tools/bench_emerald.py \
  --bin "$B" --checkout "$C" --index "$D/emerald.index" --out "$D/sweep"
POKEEMERALD_DIR="$C" cargo test --locked -p ir-cli --test emerald_receipt -- --ignored
"$B" check --real --checkout "$C" --symbol SanitizeItemId --private-stack \
  --assert 'return:r0 < 376'   # exit 1, concrete counterexample
```

## 12. Round 10: frozen whole-image measurements

Code `e50b6ecc64eb74052c90604aaca05e059f3b25ed`; release executable SHA-256
`c3590d21cca38b5ebbb04e172e7fd4575431b422ba5666f0b5dc7671561df443`.
Same paired Emerald ELF/GBA and normalized SM64 SHA-1s as §11. One release
process per index, `/usr/bin/time` elapsed seconds and peak KiB, serial
after the external gates. These are individual runs, not medians.

| Full release index | Wall s | Peak KiB | Scheme projection s | Scalar evidence s | Records / failed |
|---|---:|---:|---:|---:|---:|
| SM64 default, R9 | 52.06 | 794,104 | 16.180 | 5.584 | 2,356 / 55 |
| SM64 default, R10 | 31.58 | 337,608 | 4.867 | 3.116 | 2,356 / 55 |
| SM64 switch words only, R9 | 44.29 | 795,432 | 12.368 | 4.992 | 2,356 / 55 |
| SM64 switch + action tables, seeded R10 | 32.57 | 336,260 | 4.904 | 3.151 | 2,362 / 55 |
| Emerald, R9 | 101.99 | 930,392 | 15.845 | 9.864 | 15,913 / 0 |
| Emerald, R10 | 79.39 | 493,388 | 9.255 | 5.553 | 15,913 / 0 |

Phase times are nested counters from the archived profiles matched to their
whole-process `.time` files. For the default SM64 index, total Retypd time
fell from 32.867 to 16.875 s, and aggregation from 9.546 to 7.553 s.

**SM64 default.** The compressed R9 and R10 indexes are byte-identical:
SHA-256 `c1dae6e7a421c4a27485714bf6f70925c00643361641b15727ab203f1d1000bf`.
The 77,178-node largest region, 21 reduced summaries, 37 partial regions
and 55 missing-body records are unchanged. The improvement did not come
from dropping O32 ports, evidence, roots or callees. Projection refines
changed partitions rather than rebuilding every signature each round.
Immutable witness sets share storage, and projected scalar claims need not
be re-seeded at every port when a retained subtype edge propagates identical
evidence. The result remains above R7's 9.87 s and 100,320 KiB.

**Explicit SM64 contract.** The 2,301 starting roots and boot mapping are
unchanged. In addition to R9's five switch words, this project admits
`[0x803303e8,0x803303f8)` and `[0x80330408,0x80330410)` (sign-extended
guest addresses). With `--index-seed-parameter-tables`, six new handler
records bring the total to 2,362. The 305 indirect sites divide into
1 exhaustive, 1 partially evidenced, and 303 open. The latter two categories
are not proved targets. At `0x802a3e60`, the four candidates from the first
table are `802b20a0`, `802b1d7c`, `802b1e6c`, `802b1ff4`; the second gives
`802b26a4` and `802b27d8`. The stack-reloaded dispatch argument remains
ABI-conditional. This run's extra roots and immutable bytes make it a
different workload from the R9 20-byte experiment.

**Emerald.** The compressed index is also byte-identical to R9 (SHA-256
`fbfb331383d29cbeed327015d025f9451a99981915856f85b14dac17ef404182`).
No failed functions; 161 pointer-cell layouts, 27,614 strided observations,
4,488 delegated reads and 1,682 delegated writes. The largest region is
99,846 nodes, with 28 reduced summaries and 108 partial regions across the
image. None of these counts is evidence that all calls or memory are closed.

**Reproduction.** The local bundle
`~/.cache/custom_ir-round10-e50b6ecc64-evidence.tar.gz` has SHA-256
`00240ef493a6a4223f5631661a7fc9bf15ba37cfc9dc8ca2db2fe637b5d3dc66`;
all 200 inventoried files were checksum-verified from the archive. It includes
the three indexes, input manifests, gate and live-query commands, per-process
timings, solver output, learned machine and owned fixture diffs. Neither
commercial ROM nor the host executable is bundled. Run from the repository
root, with fresh copies of the archived project directories and machine
contract; `B`, `C`, `ROM`, `D` have the meanings in §11:

```sh
"$B" n64 --rom "$ROM" --project "$D/sm64-range" --max-functions 4096 \
  --index-all --index-seed-parameter-tables --index-out "$D/sm64-range.index" \
  --profile-out "$D/sm64-range.profile.json"
"$B" query "$D/sm64-range.index" --indirect-sites 0x802a3e30 --witness-limit 6
"$B" learn "$D/machine.json" --rom "$ROM" --project "$D/sm64-machine-project" --format json
"$B" check --real --checkout "$C" --symbol FindTaskIdByFunc --private-stack --ram \
  --assert 'return:r0 <= 15 || return:r0 == 255'
```

In the contracted real-machine run, 597 evaluator membership queries and 19
SAT equivalence queries produced 16 replayed counterexamples and 17 guarded
rows over three reachable states. In the owned build diffs, seven named
functions matched in each pair: all seven changed structurally from `-O0`
to either optimized build; two changed from `-O2` to `-Os`.

## 13. Round 11: frozen whole-image measurements

Rust freeze `1137c89e0728a75047771e55678b7b65ae79625a`. The index workloads
are the **default** 2,301-root SM64 boot project and the full Emerald ELF/GBA
pair with `--index-private-stack-values`. Neither command runs a learner or
narrows the index to the functions used for the proof demonstrations.

One process per image, serial, measured with `/usr/bin/time` after the other
gates. Both compressed indexes compared byte-for-byte equal to the R10
artifacts, so all stored precision counts match, not only the totals:

| Default index | R10 wall s | R11 wall s | R10 peak KiB | R11 peak KiB | Records / failed |
|---|---:|---:|---:|---:|---:|
| SM64 | 31.58 | 30.69 | 337,608 | 332,836 | 2,356 / 55 |
| Emerald | 79.39 | 78.36 | 493,388 | 496,908 | 15,913 / 0 |

These are individual measurements, not medians. Emerald used 3,520 KiB
more peak memory than the §12 measurement (+0.71%); neither run indicates
a material change to the whole-ROM envelope. The blind learners were timed
separately, on the full declared timer domains:

| Table | Reachable states | Guarded rows | Membership queries | IR equivalence queries | Replayed counterexamples |
|---|---:|---:|---:|---:|---:|
| `0x803303e8` | 3 | 8 | 34 | 21 | 18 |
| `0x80330408` | 1 | 2 | 2 | 3 | 2 |

Evidence archive: `~/.cache/custom_ir-round11-1137c89e07-evidence.tar.gz`,
SHA-256 `0589c5aaf47818303546088017cb130f418b137077aef22b92b0017bbd1004ee`.
After extraction, all 161 manifest entries passed `sha256sum -c`. Input
digests and the separately built release executable digest are recorded in
`inputs.sha256` and `outputs.sha256`. The archive contains both indexes,
release profiles, complete gate logs, machine contracts, guard trees and
counterexample words, but no commercial binaries.

### Reproduction

From the repository root at the freeze, extract the evidence archive into
`D`. Set `POKEEMERALD_DIR` to a directory containing just the paired
`pokeemerald.elf` and `pokeemerald.gba`, and `ROM` to the `.n64` image.
The manifests, root list and machine contracts are bundled; the input images
and executable are not. Use a fresh directory for generated outputs.

```sh
export D=$(mktemp -d)
tar -xzf ~/.cache/custom_ir-round11-1137c89e07-evidence.tar.gz -C "$D"
(cd "$D"; sha256sum --quiet -c contents.sha256)
E=$D; export D=$(mktemp -d)
cp -r "$E"/{sm64-default,sm64-machine,first.json,second.json,second-open.json,frozen.sh,smoke.sh} "$D/"
export POKEEMERALD_DIR=/path/to/paired-images ROM='/path/to/Super Mario 64 (USA).n64'
for gate in clippy workspace external release live indexes; do bash "$D/frozen.sh" "$gate" || exit; done
cmp "$E/sm64-default.index" "$D/sm64-default.index"
cmp "$E/emerald.index" "$D/emerald.index"
```

In particular, the `workspace` gate is `cargo test --locked --workspace`
without a test-name or target filter. The two measured release commands are:

```sh
"$D/custom-ir" n64 --rom "$ROM" --project "$D/sm64-default" --max-functions 4096 \
  --index-all --index-out "$D/sm64-default.index" --profile-out "$D/sm64-default.profile.json"
"$D/custom-ir" inspect --real --checkout "$POKEEMERALD_DIR" --index-private-stack-values \
  --index-all --index-out "$D/emerald.index" --profile-out "$D/emerald.profile.json"
```

For the blind proofs alone, with the frozen executable `B=$D/custom-ir`:

```sh
for f in GetTaskCount CalculateChecksum FindTaskIdByFunc FuncIsActiveTask; do
  "$B" check --real --symbol "$f" --private-stack --ram --bounds return:r0 --format json
done
"$B" check --real --symbol GetTaskCount --private-stack --ram --assert 'return:r0 <= 16'
"$B" check --real --symbol GetTaskCount --private-stack --ram --max-blocks 65 --assert 'return:r0 <= 15'
for c in first second; do
  "$B" learn "$D/$c.json" --rom "$ROM" --project "$D/sm64-machine" --format json
done
```

The false assertion is expected to exit 1 with a replay. Both learners use
`"domain":"full"` for the 32-bit timer. The broad boot code envelope admits
decoding, not immutable RAM; the immutable table/sentinel bytes are separate
manifest entries. Neither machine has an assumption about *timer values*.

## 14. Round 12: frozen whole-image measurements

Rust freeze `7ece3d0075220a86ea5df17c140e4deeecbe793f`. The workloads are the
ones §13 measured: the **default** 2,301-root SM64 boot project and the full
Emerald ELF/GBA pair with `--index-private-stack-values`. One process per
image, serial, measured with `/usr/bin/time` after the other gates.

| Default index | R11 wall s | R12 wall s | R11 peak KiB | R12 peak KiB | R11 index bytes | R12 index bytes | Records / failed |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 | 30.69 | 25.77 | 332,836 | 292,472 | 347,934 | 479,067 | 2,356 / 55 |
| Emerald | 78.36 | 74.35 | 496,908 | 529,948 | 2,385,181 | 3,605,501 | 15,913 / 0 |

These are individual measurements, not medians. The indexes are schema V6
and are not comparable byte for byte with round 11's; a second build of each
with the frozen executable was byte-identical to the first (`determinism.log`
in the archive). Emerald's peak memory rose 6.6% and its index 51%, almost all
of the latter `via_call` witnesses. SM64 became faster and smaller because
calls that reach an instruction the lifter does not model no longer carry
register facts across (REPORT, round 12).

Stored counts, with the middle column from commit `41f49f9`, before that
correction:

| Emerald | R11 | R12 at `41f49f9` | R12 frozen |
|---|---:|---:|---:|
| Functions with unknown reads / writes | 11,727 / 10,910 | 10,600 / 10,170 | 10,952 / 10,620 |
| Same, among functions with closed control | 6,871 / 6,054 of 11,041 | 5,746 / 5,316 of 11,043 | 6,098 / 5,766 of 11,043 |
| `via_call` reads / writes | 4,488 / 1,682 | 67,046 / 17,043 | 64,513 / 16,619 |
| Delegated coordinates: cell pointee / global bytes / strided elements | 6,170 / – / – | 10,398 / 19,431 / 54,260 | 9,585 / 18,391 / 53,156 |
| Observations: direct / pointer-cell / strided | 38,588 / 17,822 / 27,614 | 38,601 / 17,825 / 27,620 | 37,160 / 17,057 / 26,693 |
| Observed global layouts / pointer-cell layouts / strided tables | 2,849 / 161 / 2,352 | 3,819 / 161 / 3,235 | 3,769 / 153 / 3,163 |
| Indirect sites closed / partial / open | 700 / 323 / 847 | 707 / 316 / 847 | 707 / 315 / 848 |
| Proved constant / proved table edges | 81 / 65 | 81 / 100 | 81 / 100 |
| Caller-dead outputs among known callers | 47,434 | 47,419 | 47,417 |
| Functions with return values / register facts | – | 8,794 / 30,035 | 8,794 / 30,035 |
| Functions with known-caller argument evidence / registers | – | 6,616 / 17,848 | 6,616 / 17,848 |
| Bodies holding an unmodeled instruction / marked functions | 17 / – | 17 / – | 17 / 4,081 |

| SM64 | R11 | R12 at `41f49f9` | R12 frozen |
|---|---:|---:|---:|
| Functions with unknown reads / writes | 1,941 / 1,876 | 1,717 / 1,648 | 1,732 / 1,652 |
| Same, among 1,002 analyzed functions with closed control | 603 / 538 | 379 / 310 | 394 / 314 |
| `via_call` reads / writes | 183 / 86 | 722 / 640 | 722 / 640 |
| Observations: direct / pointer-cell / strided | 9,449 / 5,729 / 800 | 9,449 / 5,729 / 800 | 9,449 / 5,708 / 800 |
| Observed global layouts / pointer-cell layouts / strided tables | 673 / 52 / 287 | 694 / 52 / 301 | 694 / 52 / 301 |
| Functions with return values / register facts | – | 860 / 6,276 | 860 / 6,276 |
| Functions with known-caller argument evidence / registers | – | 1,289 / 6,577 | 1,289 / 6,577 |
| Bodies holding an unmodeled instruction / marked functions | 17 / – | 17 / – | 17 / 471 |

The unknown-read and unknown-write rows count index rows, so SM64's 55 failed
rows are in them; the closed-control row counts analyzed functions only. The
layout counts grew because a delegated direct or strided witness now joins the
layout of the global it names. The R11 cell-pointee count is that round's
total of `via_call` witnesses, all of which were pointer-cell fields.

Fresh-process query times on the frozen Emerald index, three runs each:

| Query | Wall s | Peak KiB |
|---|---:|---:|
| `--function Random` | 0.19 to 0.20 | 141,572 to 142,512 |
| `--transitive-effects CB2_InitBattle` | 0.19 to 0.20 | 141,360 to 142,600 |
| `--call-paths CB2_InitBattle Random` | 0.19 | 141,204 to 142,220 |
| `--stats` | 0.23 to 0.24 | 140,644 to 141,508 |

The reader decompresses and frames lines sequentially under the existing byte
and record limits, then parses each batch of up to 32 MiB on at most eight
threads. With the sequential parser an index of this size (3,715,904 bytes,
from before the review) took 0.32 s and 91,700 KiB for `--function`; round
11's executable on its smaller index takes 0.19 s and 66,000 KiB. The batch
held while it is parsed accounts for the rest of the peak.

Evidence archive: `~/.cache/custom_ir-round12-7ece3d0075-evidence.tar.gz`,
SHA-256 `b5a2607a1c4b81226e62ed37f8481b8c1b9a6ae987311e37eae3ea85f9bd903c`.
After extraction, all 206 manifest entries passed `sha256sum -c`. It holds
both indexes and release profiles, every gate log and timing, the query
outputs named in the report, the three review reports, the round 11 and
pre-correction statistics used in the tables above, the determinism record
and the four additional 2,048-case fuzz seeds, but no commercial binaries. Input digests and the release executable's
digest are in `inputs.sha256` and `outputs.sha256`.

### Reproduction

From the repository root at the freeze, with `POKEEMERALD_DIR` naming a
directory that holds just the paired `pokeemerald.elf` and `pokeemerald.gba`,
and `ROM` the `.n64` image:

```sh
export D=$(mktemp -d)
tar -xzf ~/.cache/custom_ir-round12-7ece3d0075-evidence.tar.gz -C "$D"
(cd "$D"; sha256sum --quiet -c contents.sha256)
E=$D; export D=$(mktemp -d)
cp -r "$E"/{sm64-default,sm64-machine,first.json,second.json,second-open.json,frozen.sh,smoke.sh} "$D/"
export POKEEMERALD_DIR=/path/to/paired-images ROM='/path/to/Super Mario 64 (USA).n64'
for gate in clippy workspace external release live indexes; do bash "$D/frozen.sh" "$gate" || exit; done
cmp "$E/sm64-default.index" "$D/sm64-default.index"
cmp "$E/emerald.index" "$D/emerald.index"
```

The `workspace` gate is `cargo test --locked --workspace` without a test-name
or target filter. The `external` gate adds, to round 11's list,
`IR_FUZZ_CASES=256 cargo test --locked -p ir-fuzz --test oracles interprocedural -- --nocapture`,
which runs the interprocedural fuzz and its mutant controls. The two measured
release commands are unchanged:

```sh
"$D/custom-ir" n64 --rom "$ROM" --project "$D/sm64-default" --max-functions 4096 \
  --index-all --index-out "$D/sm64-default.index" --profile-out "$D/sm64-default.profile.json"
"$D/custom-ir" inspect --real --checkout "$POKEEMERALD_DIR" --index-private-stack-values \
  --index-all --index-out "$D/emerald.index" --profile-out "$D/emerald.profile.json"
```

The round's queries alone, with the frozen executable `B=$D/custom-ir`:

```sh
"$B" query "$D/emerald.index" --stats
"$B" query "$D/emerald.index" --function Random
"$B" query "$D/emerald.index" --function CalculateBoxMonChecksum
"$B" query "$D/emerald.index" --transitive-effects CB2_InitBattle
"$B" query "$D/emerald.index" --transitive-effects GetMonData2 --all-witnesses
"$B" query "$D/emerald.index" --call-paths GetMonData2 CalculateBoxMonChecksum
"$B" query "$D/emerald.index" --call-paths CB2_InitBattle Random --all-witnesses
"$B" query "$D/emerald.index" --call-paths AgbMain GetMonData2
for g in gBattleMons gTasks gSprites gSaveBlock1Ptr gMain; do
  "$B" query "$D/emerald.index" --global-struct "$g"
done
"$B" query "$D/sm64-default.index" --function 0x802a3e30
"$B" query "$D/sm64-default.index" --global-struct 0x80361160
"$B" query "$D/sm64-default.index" --transitive-effects 0x802a3e30
```

`--call-paths AgbMain GetMonData2` is expected to find no path: the main loop
reaches the rest of the game through callbacks, and the query says that
indirect transfers were not followed. The sibling `sat_solver` checkout these
gates built against was one documentation-only commit past the revision in
`sat_solver.rev`.

## 15. Round 13: frozen whole-image measurements

Rust freeze `95b41988557dd8a99b2304e9cf9ab059a3f65d0d`. The workloads are the
ones §14 measured: the **default** 2,301-root SM64 boot project and the full
Emerald ELF/GBA pair with `--index-private-stack-values`. One process per image, serial, measured
with `/usr/bin/time` after the other gates.

| Default index | R12 wall s | R13 wall s | R12 peak KiB | R13 peak KiB | R12 index bytes | R13 index bytes | Records / failed |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 | 25.77 | 30.21 | 292,472 | 380,392 | 479,067 | 485,735 | 2,356 / 55 |
| Emerald | 74.35 | 87.28 | 529,948 | 544,680 | 3,605,501 | 3,381,973 | 15,913 / 0 |

These are individual measurements, not medians. The indexes are schema V7
and are not comparable byte for byte with round 12's; a second build of each
with the frozen executable was byte-identical to the first (`determinism.log`
in the archive). Emerald's build is slower: the abstract-analysis phase grew
from 11.1 s to 21.8 s, nearly all of it the effect summaries per
entry constant (6,449 built; each takes up to three register
analyses of the callee and one footprint-only analysis of the reached part).
Its index is smaller because those summaries remove more `via_call`
witnesses than the new regions add. SM64 builds 241 such
summaries.

Stored counts:

| Emerald | R12 frozen | R13 frozen |
|---|---:|---:|
| Functions with unknown reads / writes | 10,952 / 10,620 | 9,898 / 8,953 |
| Same, among functions with closed control | 6,098 / 5,766 of 11,043 | 5,048 / 4,103 of 11,047 |
| `via_call` reads / writes | 64,513 / 16,619 | 36,496 / 18,655 |
| Delegated coordinates: cell pointee / global bytes / strided elements | 9,585 / 18,391 / 53,156 | 9,081 / 8,456 / 37,614 |
| Observations: direct / pointer-cell / strided | 37,160 / 17,057 / 26,693 | 37,160 / 17,093 / 26,729 |
| Observed global layouts / pointer-cell layouts / strided tables | 3,769 / 153 / 3,163 | 3,811 / 153 / 3,962 |
| Indirect sites closed / partial / open | 707 / 315 / 848 | 707 / 315 / 848 |
| Proved constant / proved table edges | 81 / 100 | 81 / 100 |
| Caller-dead outputs among known callers | 47,417 | 47,469 |
| Functions with return values / register facts | 8,794 / 30,035 | 8,794 / 30,035 |
| Functions with known-caller argument evidence / registers | 6,616 / 17,848 | 6,616 / 17,848 |
| Bodies holding an unmodeled instruction / marked functions | 17 / 4,081 | 17 / 4,081 |
| Effect summaries for entry constants built | – | 6,449 |
| Rows marked `guarded-effects` | – | 1,491 |

| SM64 | R12 frozen | R13 frozen |
|---|---:|---:|
| Functions with unknown reads / writes | 1,732 / 1,652 | 1,696 / 1,626 |
| Same, among analyzed functions with closed control | 394 / 314 of 1,002 | 375 / 305 of 1,018 |
| `via_call` reads / writes | 722 / 640 | 701 / 413 |
| Observations: direct / pointer-cell / strided | 9,449 / 5,708 / 800 | 9,796 / 5,769 / 828 |
| Observed global layouts / pointer-cell layouts / strided tables | 694 / 52 / 301 | 664 / 52 / 387 |
| Functions with return values / register facts | 860 / 6,276 | 876 / 6,458 |
| Functions with known-caller argument evidence / registers | 1,289 / 6,577 | 1,311 / 7,416 |
| Bodies holding an unmodeled instruction / marked functions | 17 / 471 | 17 / 475 |
| Blocks / unresolved functions | 147,444 / 1,354 | 155,617 / 1,338 |
| Effect summaries for entry constants built / rows marked | – | 241 / 0 |

The unknown-read and unknown-write rows count index rows, so SM64's 55 failed
rows are in them; the closed-control row counts analyzed functions only. All
55 SM64 failures are still "no canonical function body"; none is a block
limit (`sm64-blocklimit.txt`). SM64's rows hold more blocks than round 12's,
196 more proved direct calls and 23 more indirect sites; see REPORT, round
13. The round 12 columns are that round's published figures; the archive
also holds both round 12 indexes, their statistics and the index-to-index
diffs (`diff-r12-r13-*.txt`: 2,117 of 15,913 Emerald rows and 742 of 2,356
SM64 rows changed).

Fresh-process query times on the frozen Emerald index, three runs each:

| Query | Wall s | Peak KiB |
|---|---:|---:|
| `--function Random` | 0.17 | 124,260 to 124,716 |
| `--transitive-effects CB2_InitBattle` | 0.17 | 124,136 to 125,076 |
| `--call-paths CB2_InitBattle Random` | 0.17 | 123,636 to 124,844 |
| `--stats` | 0.21 | 124,108 to 124,920 |

Evidence archive: `~/.cache/custom_ir-round13-95b4198855-evidence.tar.gz`,
SHA-256 `b7ed2e533b55c0bdf838219ec543965ef7de66185d9575a2677897ceeecc81b4`.
After extraction, all 250 manifest entries passed `sha256sum -c`. It
holds both indexes and release profiles, every gate log and timing, the query
outputs named in the report, the review brief and transcript, the round 12
indexes and statistics, the index-to-index diffs, the determinism record and
the additional fuzz seeds, but no commercial binaries. Input digests and the
release executable's digest are in `inputs.sha256` and `outputs.sha256`.

### Reproduction

From the repository root at the freeze, with `POKEEMERALD_DIR` naming a
directory that holds just the paired `pokeemerald.elf` and `pokeemerald.gba`,
and `ROM` the `.n64` image:

```sh
export D=$(mktemp -d)
tar -xzf ~/.cache/custom_ir-round13-95b4198855-evidence.tar.gz -C "$D"
(cd "$D"; sha256sum --quiet -c contents.sha256)
E=$D; export D=$(mktemp -d)
cp -r "$E"/{sm64-default,sm64-machine,first.json,second.json,second-open.json,frozen.sh,smoke.sh} "$D/"
export POKEEMERALD_DIR=/path/to/paired-images ROM='/path/to/Super Mario 64 (USA).n64'
for gate in clippy workspace external release live indexes determinism; do bash "$D/frozen.sh" "$gate" || exit; done
cmp "$E/sm64-default.index" "$D/sm64-default.index"
cmp "$E/emerald.index" "$D/emerald.index"
```

The `workspace` gate is `cargo test --locked --workspace` without a test-name
or target filter. The `external` gate is round 12's list; its
`IR_FUZZ_CASES=256 cargo test --locked -p ir-fuzz --test oracles interprocedural -- --nocapture`
now runs the extended interprocedural fuzz and five control tests. The
`determinism` gate builds each index a second time and compares the bytes.
The two measured release commands are unchanged:

```sh
"$D/custom-ir" n64 --rom "$ROM" --project "$D/sm64-default" --max-functions 4096 \
  --index-all --index-out "$D/sm64-default.index" --profile-out "$D/sm64-default.profile.json"
"$D/custom-ir" inspect --real --checkout "$POKEEMERALD_DIR" --index-private-stack-values \
  --index-all --index-out "$D/emerald.index" --profile-out "$D/emerald.profile.json"
```

The round's queries alone, with the frozen executable `B=$D/custom-ir`:

```sh
"$B" query "$D/emerald.index" --stats
for f in StringCopy StringLength RequestDma3Copy memcpy CopyPlayerPartyMonToBattleData \
    ScriptGetPartyMonSpecies VarGet FlagGet VarSet GetVarPointer GetMonData2 CalculateBoxMonChecksum; do
  "$B" query "$D/emerald.index" --function "$f"
done
"$B" query "$D/emerald.index" --transitive-effects ScriptGetPartyMonSpecies --all-witnesses
"$B" query "$D/emerald.index" --global-struct gTasks
"$B" diff "$E/r12-emerald.index" "$D/emerald.index"
for f in 0x80327d58 0x80327d10; do
  "$B" query "$D/sm64-default.index" --function "$f"
  "$B" n64 --rom "$ROM" --project "$D/sm64-default" --entry "$f" --max-functions 1 --format brief --summary-only
done
"$B" query "$D/sm64-default.index" --failures
```

Additional seeds for the interprocedural fuzzer, as run for this round
(`fuzz-seeds.log`):

```sh
for seed in 0x1234 0xfeedbeef 2 3; do
  IR_FUZZ_SEED=$seed IR_FUZZ_CASES=4096 cargo test --locked --release -p ir-fuzz --test oracles interprocedural -- --nocapture
done
```

## 16. Round 14: frozen whole-image measurements

Rust freeze `9ea1b052af7796b8184ff6c84bbf131844942419`. The default workloads
are §15's: the 2,301-root SM64 boot project and the Emerald ELF/GBA pair with
`--index-private-stack-values`. Each image was also indexed with a project
that adds the declared contracts REPORT round 14 describes (`contracts/` in
the archive; `contracts/make.py` writes them). One process per image, serial,
measured with `/usr/bin/time` after the other gates.

| Index | R13 wall s | R14 wall s | R13 peak KiB | R14 peak KiB | R13 index bytes | R14 index bytes | Records / failed |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 default | 30.21 | 30.26 | 380,392 | 387,720 | 485,735 | 491,269 | 2,356 / 55 |
| SM64 declared | – | 33.33 | – | 404,608 | – | 499,068 | 2,356 / 55 |
| Emerald default | 87.28 | 86.20 | 544,680 | 565,860 | 3,381,973 | 3,641,478 | 15,913 / 0 |
| Emerald declared | – | 87.04 | – | 576,120 | – | 3,848,630 | 15,913 / 0 |

These are individual measurements, not medians; the second builds took 28.87,
32.71, 85.35 and 88.15 s. Every second build was byte-identical to the first
(`determinism.log`). The indexes are schema V8. Emerald phases, default and
declared: discovery and lifting 11.10 / 10.84 s, abstract analysis
17.73 / 18.60 s, retypd 44.06 / 44.13 s, aggregation 8.96 / 9.16 s. The
abstract phase was 21.8 s in round 13. Skipping entry constants that decide
nothing brought it to 17.7 s, and the sets of places and two-load roots added
almost nothing after that. Both builds analyze about the same number of summaries per
entry constant (6,449 and 6,583). SM64's abstract phase is 3.00 s, and its
wall time is unchanged.

Stored counts:

| Emerald | R13 frozen | R14 default | R14 declared |
|---|---:|---:|---:|
| Functions with unknown reads / writes | 9,898 / 8,953 | 8,478 / 7,888 | 7,270 / 7,066 |
| Same, among functions with closed control | 5,048 / 4,103 of 11,047 | 3,628 / 3,038 of 11,047 | 2,422 / 2,218 of 11,064 |
| `via_call` reads / writes | 36,496 / 18,655 | 56,724 / 21,401 | 65,606 / 25,470 |
| Rows with truncated `via_call` witnesses | 0 | 6 | 10 |
| Observations: direct / pointer-cell / strided | 37,160 / 17,093 / 26,729 | 37,160 / 17,093 / 26,729 | 38,601 / 17,861 / 27,656 |
| Observed global layouts / pointer-cell layouts / strided tables | 3,811 / 153 / 3,962 | 3,799 / 153 / 4,043 | 4,353 / 161 / 4,966 |
| Indirect sites closed / partial / open | 707 / 315 / 848 | 707 / 315 / 848 | 707 / 316 / 843 |
| Functions with return values / register facts | 8,794 / 30,035 | 8,794 / 30,035 | 10,361 / 35,615 |
| Functions with return origins / registers / places | – | 1,573 / 1,638 / 2,294 | 1,707 / 1,772 / 2,471 |
| Functions with known-caller argument evidence / registers | 6,616 / 17,848 | 6,616 / 17,848 | 6,622 / 17,838 |
| Rows marked `unmodeled-instruction` / `guarded-effects` | 4,081 / 1,491 | 4,081 / 1,491 | 86 / 1,490 |
| Rows marked `declared-contract` / own declared body / declared callers | – | – | 5,600 / 16 / 5,692 |

| SM64 | R13 frozen | R14 default | R14 declared |
|---|---:|---:|---:|
| Functions with unknown reads / writes | 1,696 / 1,626 | 1,633 / 1,580 | 1,619 / 1,573 |
| Same, among analyzed functions with closed control | 375 / 305 of 1,018 | 312 / 259 of 1,018 | 298 / 252 of 1,030 |
| `via_call` reads / writes | 701 / 413 | 859 / 546 | 859 / 546 |
| Observations: direct / pointer-cell / strided | 9,796 / 5,769 / 828 | 9,796 / 5,769 / 828 | 9,795 / 5,769 / 828 |
| Observed global layouts / pointer-cell layouts / strided tables | 664 / 52 / 387 | 670 / 52 / 500 | 670 / 52 / 500 |
| Functions with return values / register facts | 876 / 6,458 | 876 / 6,458 | 891 / 6,583 |
| Functions with return origins / registers / places | – | 69 / 76 / 96 | 69 / 76 / 96 |
| Rows marked `unmodeled-instruction` | 475 | 475 | 430 |
| Rows marked `declared-contract` / own declared body / declared callers | – | – | 464 / 12 / 586 |
| Blocks / unresolved functions | 155,617 / 1,338 | 155,617 / 1,338 | 155,707 / 1,326 |

All 55 SM64 failures are still "no canonical function body"; none is a block
limit (`sm64-blocklimit.txt`). The archive holds both round 13 indexes, and
`diff` output from them to the defaults and from the defaults to the declared
indexes, as `--summary --top 20` (`diff-*.log`) and in full
(`diff-r13-r14-*.txt`). Round 13 to the default: 3,058 of 15,913 Emerald rows
and 112 of 2,356 SM64 rows changed. Default to declared: 8,749 and 797.

Fresh-process query times on the frozen Emerald default index, three runs each:

| Query | Wall s | Peak KiB |
|---|---:|---:|
| `--function Random` | 0.19 | 144,336 to 145,328 |
| `--transitive-effects CB2_InitBattle` | 0.18 to 0.19 | 144,484 to 144,892 |
| `--call-paths CB2_InitBattle Random` | 0.19 | 144,212 to 145,216 |
| `--stats` | 0.23 to 0.24 | 144,188 to 145,008 |

Each is 0.02 to 0.03 s slower and holds about 20 MB more than in round 13.
The index is 8% larger; the rest of the memory growth was not attributed.

Evidence archive: `~/.cache/custom_ir-round14-9ea1b052af-evidence.tar.gz`,
SHA-256 `acec9ba78859d40fe3dc2cf673a1e8a6d4dfc4bf0f77071b77068da05bb7f562`.
After extraction, all 309 manifest entries passed `sha256sum -c`. It
holds the four indexes and their release profiles, every gate log and timing,
the query outputs named in the report, the declared-contract projects and
their generator, the review record, the round 13 indexes, the index-to-index
diffs, the determinism record and the additional fuzz seeds. It holds no
commercial binaries. Input digests and the release executable's digest are
in `inputs.sha256` and `outputs.sha256`.

### Reproduction

From the repository root at the freeze, with `POKEEMERALD_DIR` naming a
directory that holds just the paired `pokeemerald.elf` and `pokeemerald.gba`,
and `ROM` the `.n64` image:

```sh
export D=$(mktemp -d)
tar -xzf ~/.cache/custom_ir-round14-9ea1b052af-evidence.tar.gz -C "$D"
(cd "$D"; sha256sum --quiet -c contents.sha256)
E=$D; export D=$(mktemp -d)
cp -r "$E"/{sm64-default,sm64-machine,contracts,first.json,second.json,second-open.json,census.py,frozen.sh,smoke.sh} "$E"/r13-*.index "$D/"
export POKEEMERALD_DIR=/path/to/paired-images ROM='/path/to/Super Mario 64 (USA).n64'
for gate in clippy workspace external seeds release live indexes contracts determinism; do bash "$D/frozen.sh" "$gate" || exit; done
for n in sm64-default emerald sm64-contract emerald-contract; do cmp "$E/$n.index" "$D/$n.index"; done
```

The `workspace` gate is `cargo test --locked --workspace` without a test-name
or target filter; it writes the two-build fixture evidence into `$D/two-build`,
which must not exist yet. The `seeds` gate runs the interprocedural fuzzer at
4,096 cases for each of four more seeds (`fuzz-seed-*.log`):

```sh
for seed in 0x1234 0xfeedbeef 2 3; do
  IR_FUZZ_SEED=$seed IR_FUZZ_CASES=4096 cargo test --locked --release -p ir-fuzz --test oracles interprocedural -- --nocapture
done
```

The `contracts` gate builds the declared indexes:

```sh
"$D/custom-ir" n64 --rom "$ROM" --project "$D/contracts/sm64" --max-functions 4096 \
  --index-all --index-out "$D/sm64-contract.index" --profile-out "$D/sm64-contract.profile.json"
"$D/custom-ir" inspect --real --checkout "$POKEEMERALD_DIR" --project "$D/contracts/emerald" \
  --index-private-stack-values --index-all --index-out "$D/emerald-contract.index" \
  --profile-out "$D/emerald-contract.profile.json"
```

The round's queries alone, with the frozen executable `B=$D/custom-ir`:

```sh
"$B" diff "$E/r13-emerald.index" "$D/emerald.index" --summary --top 20
"$B" diff "$D/emerald.index" "$D/emerald-contract.index" --summary --top 20
for f in GetSubstruct CalculateBoxMonChecksum SetSpriteSheetFrameTileNum FlagGet \
    GetFlagPointer Overworld_GetMapHeaderByGroupAndId; do
  "$B" query "$D/emerald.index" --function "$f"
done
for f in CalculateBoxMonChecksum __umodsi3 GetNatureFromPersonality CpuSet VBlankIntrWait; do
  "$B" query "$D/emerald-contract.index" --function "$f"
done
for f in 0x803274d0 0x80327c80 0x80246000; do
  "$B" query "$D/sm64-contract.index" --function "$f"
done
```

## 17. Round 15: frozen whole-image measurements

Rust freeze `960142c74f920dcab2a6d734fc1adf09415e4063`. The workloads are
§16's: the 2,301-root SM64 boot project and the Emerald ELF/GBA pair with
`--index-private-stack-values`, each also indexed with the declared-contract
project of REPORT rounds 14 and 15 (`contracts/` in the archive; Emerald now
also declares `SoftReset`, as a body that never returns). One process per
image, serial, measured with `/usr/bin/time` after the other gates.

| Index | R14 wall s | R15 wall s | R14 peak KiB | R15 peak KiB | R14 index bytes | R15 index bytes | Records / failed |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 default | 30.26 | 30.70 | 387,720 | 400,128 | 491,269 | 501,717 | 2,356 / 55 |
| SM64 declared | 33.33 | 37.50 | 404,608 | 412,404 | 499,068 | 509,636 | 2,356 / 55 |
| Emerald default | 86.20 | 96.32 | 565,860 | 591,320 | 3,641,478 | 3,706,783 | 15,913 / 0 |
| Emerald declared | 87.04 | 94.17 | 576,120 | 605,756 | 3,848,630 | 3,907,864 | 15,913 / 0 |

These are individual measurements, not medians; the second builds took 30.58,
33.74, 93.02 and 90.04 s. Every second build was byte-identical to the first
(`determinism.log`). The indexes are schema V9.

The Emerald wall times above were taken on a loaded machine (load average
2.5 to 5 from other work) and overstate the round's cost. In the same processes
the retypd phase, which this round did not change, took 49.9 s against 44.1 s
in round 14. To separate the two, the round 14 executable was rebuilt from
`9ea1b05` (its index is byte-identical to the archived round 14 index) and
run alternately with the frozen one on the Emerald default workload
(`ab-timing.txt`):

| Run | R14 wall s | R15 wall s | R14 peak KiB | R15 peak KiB |
|---|---:|---:|---:|---:|
| 1 | 87.47 | 98.45 | 567,124 | 594,120 |
| 2 | 82.94 | 84.30 | 566,908 | 595,620 |
| 3 | 82.59 | 83.30 | 566,908 | 595,344 |

The first pair ran while the load was still falling. The other two put the
round at 0.7 to 1.4 s (1 to 2%) slower and 28 MB (5%) larger at peak. The
indexer is single-threaded: user time is within a second of wall time in
every run.

Emerald phases in the gate's processes, default and declared: discovery and
lifting 11.36 / 11.44 s, abstract analysis 19.28 / 19.85 s, retypd
49.86 / 47.64 s, aggregation 10.73 / 10.41 s. Both builds analyze about the
same number of summaries per entry constant as in round 14 (6,450 and 6,585).
SM64's abstract phase is 3.03 s.

Stored counts:

| Emerald | R14 default | R15 default | R14 declared | R15 declared |
|---|---:|---:|---:|---:|
| Functions with unknown reads / writes | 8,478 / 7,888 | 7,742 / 7,576 | 7,270 / 7,066 | 6,390 / 6,739 |
| Same, among functions with closed control | 3,628 / 3,038 of 11,047 | 2,892 / 2,726 of 11,047 | 2,422 / 2,218 of 11,064 | 1,542 / 1,891 of 11,065 |
| `via_call` reads / writes | 56,724 / 21,401 | 57,621 / 21,858 | 65,606 / 25,470 | 66,517 / 25,931 |
| Rows with truncated `via_call` witnesses | 6 | 6 | 10 | 10 |
| Observations: direct / pointer-cell / strided | 37,160 / 17,093 / 26,729 | 37,160 / 17,093 / 26,729 | 38,601 / 17,861 / 27,656 | 39,114 / 17,861 / 27,656 |
| Observed global layouts / pointer-cell layouts / strided tables | 3,799 / 153 / 4,043 | 3,801 / 153 / 4,092 | 4,353 / 161 / 4,966 | 4,353 / 161 / 5,015 |
| Indirect sites closed / partial / open | 707 / 315 / 848 | 707 / 315 / 848 | 707 / 316 / 843 | 707 / 316 / 843 |
| Functions with return values / register facts | 8,794 / 30,035 | 8,794 / 30,035 | 10,361 / 35,615 | 10,362 / 35,619 |
| Functions with return origins / registers / places | 1,573 / 1,638 / 2,294 | 1,689 / 1,762 / 2,461 | 1,707 / 1,772 / 2,471 | 1,827 / 1,900 / 2,645 |
| Functions with known-caller argument evidence / registers | 6,616 / 17,848 | 6,616 / 17,848 | 6,622 / 17,838 | 6,622 / 17,838 |
| Rows marked `unmodeled-instruction` / `guarded-effects` | 4,081 / 1,491 | 4,081 / 1,491 | 86 / 1,490 | 73 / 1,490 |
| Rows marked `read-input` / `trap` | 0 / 4,044 | 0 / 4,044 | 5,392 / 14 | 0 / 0 |
| Rows marked `declared-contract` / own declared body / declared callers | – | – | 5,600 / 16 / 5,692 | 5,602 / 17 / 5,693 |

| SM64 | R14 default | R15 default | R14 declared | R15 declared |
|---|---:|---:|---:|---:|
| Functions with unknown reads / writes | 1,633 / 1,580 | 1,620 / 1,574 | 1,619 / 1,573 | 1,606 / 1,567 |
| Same, among analyzed functions with closed control | 312 / 259 of 1,018 | 299 / 253 of 1,018 | 298 / 252 of 1,030 | 285 / 246 of 1,030 |
| `via_call` reads / writes | 859 / 546 | 859 / 576 | 859 / 546 | 859 / 576 |
| Observations: direct / pointer-cell / strided | 9,796 / 5,769 / 828 | 9,796 / 5,769 / 828 | 9,795 / 5,769 / 828 | 9,795 / 5,769 / 828 |
| Observed global layouts / pointer-cell layouts / strided tables | 670 / 52 / 500 | 670 / 52 / 503 | 670 / 52 / 500 | 670 / 52 / 503 |
| Functions with return values / register facts | 876 / 6,458 | 876 / 6,458 | 891 / 6,583 | 891 / 6,583 |
| Functions with return origins / registers / places | 69 / 76 / 96 | 69 / 80 / 102 | 69 / 76 / 96 | 70 / 81 / 103 |
| Rows marked `unmodeled-instruction` / `read-input` | 475 / 500 | 475 / 500 | 430 / 544 | 430 / 500 |
| Rows marked `declared-contract` / own declared body / declared callers | – | – | 464 / 12 / 586 | 464 / 12 / 586 |
| Blocks / unresolved functions | 155,617 / 1,338 | 155,617 / 1,338 | 155,707 / 1,326 | 155,707 / 1,326 |

All 55 SM64 failures are still "no canonical function body"; none is a block
limit (`sm64-blocklimit.txt`). The archive holds the four round 14 indexes
and `diff` output from them to this round's, as `--summary --top 20`
(`diff-r14-r15-*.log`) and in full for the defaults (`diff-r14-r15-*.txt`).
Round 14 to round 15, default: 1,090 of 15,913 Emerald rows and 20 of 2,356
SM64 rows changed. Default to declared: 8,752 and 797. `stages/` holds the
two default indexes of an intermediate build with three-load chains alone,
and the summaries from round 14 to it and from it to the freeze; that build
is not a commit.

`query --unknown-causes` output for all four indexes is in
`*-unknown-causes.log`; REPORT round 15 has the default table. On the
Emerald default index it takes 0.20 s and 143,148 KiB.

Fresh-process query times on the frozen Emerald default index, three runs each:

| Query | Wall s | Peak KiB |
|---|---:|---:|
| `--function Random` | 0.20 to 0.21 | 142,136 to 143,740 |
| `--transitive-effects CB2_InitBattle` | 0.20 | 142,380 to 143,772 |
| `--call-paths CB2_InitBattle Random` | 0.21 | 142,604 to 143,632 |
| `--stats` | 0.25 | 143,504 to 144,304 |

Each is 0.01 to 0.02 s slower than in round 14 and holds 1 to 2 MB less;
the memory difference was not attributed.

Evidence archive: `~/.cache/custom_ir-round15-960142c74f-evidence.tar.gz`,
SHA-256 `6b20468aff38ec87113e44fbc3e780c45b273ddeb9c9b9531bc4fa1f310b8b33`.
After extraction, all 342 manifest entries passed `sha256sum -c`. It
holds the four indexes and their release profiles, every gate log and timing,
the query outputs named in the report, the declared-contract projects and
their generator, the review record, the round 14 indexes, the index-to-index
diffs, the determinism record, the alternating timing record, the
intermediate-stage indexes and the additional fuzz seeds. It holds no
commercial binaries. Input digests and the release executable's digest are
in `inputs.sha256` and `outputs.sha256`.

### Reproduction

From the repository root at the freeze, with `POKEEMERALD_DIR` naming a
directory that holds just the paired `pokeemerald.elf` and `pokeemerald.gba`,
and `ROM` the `.n64` image:

```sh
export D=$(mktemp -d)
tar -xzf ~/.cache/custom_ir-round15-960142c74f-evidence.tar.gz -C "$D"
(cd "$D"; sha256sum --quiet -c contents.sha256)
E=$D; export D=$(mktemp -d)
cp -r "$E"/{sm64-default,sm64-machine,contracts,first.json,second.json,second-open.json,census.py,frozen.sh,smoke.sh} "$E"/r14-*.index "$D/"
export POKEEMERALD_DIR=/path/to/paired-images ROM='/path/to/Super Mario 64 (USA).n64'
for gate in clippy workspace external seeds release live indexes contracts determinism; do bash "$D/frozen.sh" "$gate" || exit; done
for n in sm64-default emerald sm64-contract emerald-contract; do cmp "$E/$n.index" "$D/$n.index"; done
```

The gates are those of §16, against the round 14 indexes. The `workspace`
gate writes the two-build fixture evidence into `$D/two-build`, which must
not exist yet. `sweep.sh` in the archive is the driver the freeze used: it
runs the gates in that order from an empty target directory and removes the
debug artifacts before the release and index gates.

The round's queries alone, with the frozen executable `B=$D/custom-ir`:

```sh
"$B" diff "$E/r14-emerald.index" "$D/emerald.index" --summary --top 20
"$B" diff "$D/emerald.index" "$D/emerald-contract.index" --summary --top 20
for n in emerald sm64-default emerald-contract sm64-contract; do
  "$B" query "$D/$n.index" --unknown-causes
done
for f in FlagGet FlagSet FlagClear GetSetPokedexFlag GetFlagPointer \
    SetSpriteSheetFrameTileNum; do
  "$B" query "$D/emerald.index" --function "$f"
done
for f in SoftReset DoSoftReset; do
  "$B" query "$D/emerald-contract.index" --function "$f"
done
```

## 18. Round 16: frozen whole-image measurements

Rust freeze `23f3730055aae4023a4acb0afb3d4b704fbdc27f`. The workloads are
§17's, plus the `arm-none-eabi-gcc` 15.2 build of the same Emerald source
(`ir_benchmarks/gba/emerald_modern`, indexed like the agbcc pair) and twelve
x86-64 executables (`ir_benchmarks/bin/{rust,cpp}_{easy,medium,hard}`, each
also stripped). The Emerald declared-contract project now declares
`SoftReset`'s cleared bytes as one range (`contracts/` in the archive). One
process per image, serial, after the other gates.

| Index | R15 wall s | R16 wall s | R15 peak KiB | R16 peak KiB | R15 index bytes | R16 index bytes | Records / failed |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 default | 30.70 | 30.84 | 400,128 | 400,796 | 501,717 | 519,353 | 2,301 / 0 |
| SM64 declared | 37.50 | 31.82 | 412,404 | 416,220 | 509,636 | 527,345 | 2,301 / 0 |
| Emerald default | 96.32 | 83.84 | 591,320 | 595,116 | 3,706,783 | 3,801,242 | 15,913 / 0 |
| Emerald declared | 94.17 | 86.16 | 605,756 | 615,796 | 3,907,864 | 4,002,729 | 15,913 / 0 |
| Emerald, modern GCC | 66.30 | 66.94 | 408,692 | 407,636 | 3,238,550 | 3,315,790 | 16,258 / 2 |

Round 15's wall times were taken on a loaded machine (§17); the same-host
comparison is the alternating run below. The second builds took 28.27, 31.92,
81.83, 85.14 and 66.07 s, and every second build, x86 included, was
byte-identical to the first (`determinism.log`). The indexes are schema V11.
SM64's 55 removed records were the bodiless callees round 15 kept as failed
rows; they are now external targets of their callers' edges.

Round 15's frozen executable and this round's, alternating on one host
(`ab-timing.txt`):

| Run | R15 Emerald s | R16 Emerald s | R15 SM64 s | R16 SM64 s | R15 / R16 Emerald peak KiB |
|---|---:|---:|---:|---:|---:|
| 1 | 81.14 | 82.79 | 28.25 | 29.19 | 598,312 / 600,104 |
| 2 | 81.66 | 81.60 | 27.69 | 27.97 | 597,252 / 599,216 |

The round costs about 1% of Emerald wall time and 2 MB of peak memory, and
about 2% of SM64's.

The x86-64 executables (REPORT round 16 has the per-binary table) index in
0.03 to 0.20 s and 19 to 30 MiB each, except `rust_hard` (621 functions,
257,526 operations): 26.2 s and 289 MiB, 270 MiB stripped.

Fresh-process query times on the frozen Emerald default index, three runs each:

| Query | Wall s | Peak KiB |
|---|---:|---:|
| `--function Random` | 0.20 | 143,012 to 144,232 |
| `--transitive-effects CB2_InitBattle` | 0.20 | 142,956 to 144,272 |
| `--call-paths CB2_InitBattle Random` | 0.19 to 0.20 | 142,748 to 143,272 |
| `--stats` | 0.24 to 0.25 | 143,420 to 144,104 |

Evidence archive: `~/.cache/custom_ir-round16-23f3730055-evidence.tar.gz`,
SHA-256 `839d67d9d93b8a06228baced9084f4f3adbf385497f844025f96bbddb397e734`.
After extraction, all 487 manifest entries passed `sha256sum -c`. It holds the
seventeen indexes and the release profiles, every gate log and timing, the
query outputs named in the report, the declared-contract projects and their
generator, round 15's four indexes and its index of the modern-GCC build, the
index-to-index diffs, the determinism record, the alternating timing record
and the additional fuzz seeds. It holds no commercial binaries and none of
the benchmark executables.

### Reproduction

From the repository root at the freeze, with `POKEEMERALD_DIR` naming a
directory that holds just the paired `pokeemerald.elf` and `pokeemerald.gba`,
`ROM` the `.n64` image, and `IR_BENCHMARKS_DIR` the benchmark checkout:

```sh
export D=$(mktemp -d)
tar -xzf ~/.cache/custom_ir-round16-23f3730055-evidence.tar.gz -C "$D"
(cd "$D"; sha256sum --quiet -c contents.sha256)
E=$D; export D=$(mktemp -d); mkdir "$D/x86"
cp -r "$E"/{sm64-default,sm64-machine,contracts,first.json,second.json,second-open.json,census.py,frozen.sh,smoke.sh} "$E"/r15-*.index "$D/"
export POKEEMERALD_DIR=/path/to/paired-images ROM='/path/to/Super Mario 64 (USA).n64' IR_BENCHMARKS_DIR=/path/to/ir_benchmarks
for gate in clippy workspace external seeds release live indexes contracts determinism; do bash "$D/frozen.sh" "$gate" || exit; done
for n in sm64-default emerald sm64-contract emerald-contract modern; do cmp "$E/$n.index" "$D/$n.index"; done
```

The `workspace` gate writes the two-build fixture evidence into
`$D/two-build`, which must not exist yet. The `abtiming` gate needs round
15's executable as `$D/custom-ir-r15`.

## 19. Round 17: frozen whole-image measurements

Rust freeze `6f38b78345ad8dc4c4d8cc492615fb008bc40b89`. The workloads are
§18's, plus a third Emerald index under the proved `__umodsi3` receipt
(`contracts/emerald-proved` in the archive). One process per image, serial,
after the other gates. The index, determinism and timing gates ran on the
release executable built at `eab899f407`. The two later freeze commits touch
only `ir-lean`, which the CLI does not link, and an ignored test; the
release executable rebuilt at the freeze is byte-identical
(`binary.sha256`).

| Index | R16 wall s | R17 wall s | R16 peak KiB | R17 peak KiB | R16 index bytes | R17 index bytes | Records / failed |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 default | 30.84 | 30.26 | 400,796 | 365,160 | 519,353 | 521,280 | 2,301 / 0 |
| SM64 declared | 31.82 | 33.52 | 416,220 | 380,040 | 527,345 | 529,212 | 2,301 / 0 |
| Emerald default | 83.84 | 90.02 | 595,116 | 601,624 | 3,801,242 | 3,808,946 | 15,913 / 0 |
| Emerald declared | 86.16 | 92.28 | 615,796 | 625,704 | 4,002,729 | 4,010,169 | 15,913 / 0 |
| Emerald proved receipt | – | 90.47 | – | 605,424 | – | 3,844,021 | 15,913 / 0 |
| Emerald, modern GCC | 66.94 | 102.51 | 407,636 | 550,100 | 3,315,790 | 4,131,339 | 16,265 / 1 |

The second builds took 30.74, 34.06, 91.08, 92.87, 89.35 and 102.68 s, and
every second build, x86 included, was byte-identical to the first
(`determinism.log`, 18 lines). The indexes are schema V12. The modern-GCC
build has seven more records: unnamed ARM-mode targets that library helpers
such as `__aeabi_uidivmod` and `__divsf3` now reach as calls. Its wall time
and memory rose with what its rows now record: `via_call` witnesses grew
from 32,905 to 112,569 and proved return values from 7,421 to 8,897
functions.

Round 16's frozen executable and this round's, alternating on one host
(`ab-timing.txt`):

| Run | R16 Emerald s | R17 Emerald s | R16 SM64 s | R17 SM64 s | R16 / R17 Emerald peak KiB | R16 / R17 SM64 peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 86.62 | 91.20 | 29.78 | 30.81 | 598,416 / 598,852 | 399,220 / 363,616 |
| 2 | 85.30 | 96.33 | 29.53 | 31.06 | 593,404 / 601,448 | 400,940 / 363,584 |

The round costs about 9% of Emerald wall time (means 93.8 against 86.0 s)
and 4% of SM64's; SM64's peak memory fell by 9%.

The x86-64 executables (REPORT round 17 has the per-binary table) index in
0.04 to 0.23 s and 20 to 30 MiB each, except `rust_hard` (621 functions):
32.0 s and 293 MiB, 32.7 s and 290 MiB stripped (round 16: 26.2 s, 289 MiB),
now with no failed row.

Fresh-process query times on the frozen Emerald default index, three runs each:

| Query | Wall s | Peak KiB |
|---|---:|---:|
| `--function Random` | 0.20 | 143,112 to 143,572 |
| `--transitive-effects CB2_InitBattle` | 0.19 to 0.20 | 144,240 to 145,192 |
| `--call-paths CB2_InitBattle Random` | 0.19 to 0.20 | 144,408 to 145,856 |
| `--stats` | 0.25 | 143,988 to 144,780 |

Evidence archive: `~/.cache/custom_ir-round17-6f38b78345-evidence.tar.gz`,
SHA-256 `46058ddf1eb7b3061bc1dc8aa527109116b1ec83cc5580ca805c88e725bc02fc`.
After extraction, all 598 manifest entries passed `sha256sum -c`. It holds the
eighteen indexes and the release profiles, every gate log and timing, the
query outputs named in the report, the declared-contract and proved-receipt
projects (with the `__umodsi3` specification, contract and study queries),
round 16's five GBA/N64 indexes and twelve x86-64 indexes, the index-to-index
diffs, the determinism record, the alternating timing record and the
additional fuzz seeds. It also keeps the first sweep's log and its Lean
failure (`sweep-first.log`, `lean-first-failure.log`) and the gate reruns at
the freeze (`sweep-rerun.log`, `sweep-rerun2.log`). It holds no commercial
binaries and none of the benchmark executables; the `pokeemerald.*` files
under `two-build/` are the workspace gate's synthetic fixtures.

### Reproduction

From the repository root at the freeze, with `POKEEMERALD_DIR` naming a
directory that holds just the paired `pokeemerald.elf` and `pokeemerald.gba`,
`ROM` the `.n64` image, and `IR_BENCHMARKS_DIR` the benchmark checkout:

```sh
export D=$(mktemp -d)
tar -xzf ~/.cache/custom_ir-round17-6f38b78345-evidence.tar.gz -C "$D"
(cd "$D"; sha256sum --quiet -c contents.sha256)
E=$D; export D=$(mktemp -d); mkdir "$D/x86"
cp -r "$E"/{sm64-default,sm64-machine,contracts,first.json,second.json,second-open.json,census.py,frozen.sh,smoke.sh,baseline} "$D/"
export POKEEMERALD_DIR=/path/to/paired-images ROM='/path/to/Super Mario 64 (USA).n64' IR_BENCHMARKS_DIR=/path/to/ir_benchmarks
for gate in clippy workspace external seeds release live indexes contracts determinism; do bash "$D/frozen.sh" "$gate" || exit; done
for n in sm64-default emerald sm64-contract emerald-contract emerald-proved modern; do cmp "$E/$n.index" "$D/$n.index"; done
```

The `workspace` gate writes the two-build fixture evidence into
`$D/two-build`, which must not exist yet. The `abtiming` gate needs round
16's executable as `$D/custom-ir-r16`.

## 20. Round 18: frozen whole-image measurements

Rust freeze `56267ef578f1d0d027c67534634d08b17dc08633`. The workloads are
§19's. One process per image, serial, after the other gates, on the release
executable built at the freeze (`binary.sha256`).

| Index | R17 wall s | R18 wall s | R17 peak KiB | R18 peak KiB | R17 index bytes | R18 index bytes | Records / failed |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 default | 30.26 | 31.65 | 365,160 | 367,204 | 521,280 | 528,441 | 2,301 / 0 |
| SM64 declared | 33.52 | 34.30 | 380,040 | 383,316 | 529,212 | 536,654 | 2,301 / 0 |
| Emerald default | 90.02 | 94.99 | 601,624 | 614,104 | 3,808,946 | 3,951,987 | 15,913 / 0 |
| Emerald declared | 92.28 | 96.30 | 625,704 | 639,212 | 4,010,169 | 4,187,135 | 15,913 / 0 |
| Emerald proved receipt | 90.47 | 92.37 | 605,424 | 599,804 | 3,844,021 | 3,966,717 | 15,913 / 0 |
| Emerald, modern GCC | 102.51 | 105.98 | 550,100 | 532,852 | 4,131,339 | 4,290,189 | 16,265 / 1 |

The second builds took 30.53, 35.10, 91.49, 95.53, 91.54 and 103.61 s, and
every second build, x86 included, was byte-identical to the first
(`determinism.log`, 18 lines). The indexes are schema V13; they grew 1.4% to
4.4% with out-writes, regular-path accesses and the range flag.

The first sweep (`sweep-main.log`) stopped two cases on errors in the gate
script, not in the code: the `live` case lacked round 17's learn inputs, and
one new query named a mangled x86 symbol unmangled. The corrected cases ran
again at the same commit (`sweep-rerun.log`); the indexes they rebuilt match
the first builds' hashes in `determinism.log`. The script failures are kept
(`script-failure-*.log`, `NOTES.txt`).

Round 17's frozen executable and this round's, alternating on one host
(`ab-timing.txt`):

| Run | R17 Emerald s | R18 Emerald s | R17 SM64 s | R18 SM64 s | R17 / R18 Emerald peak KiB | R17 / R18 SM64 peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 90.62 | 94.42 | 30.94 | 31.25 | 602,792 / 603,028 | 364,284 / 366,464 |
| 2 | 91.03 | 92.68 | 29.43 | 30.08 | 600,560 / 615,380 | 362,996 / 367,476 |

The round costs about 3% of Emerald wall time (means 93.6 against 90.8 s)
and 2% of SM64's, with peak memory within 2.5%.

The x86-64 executables (REPORT round 18 has the per-binary table) index in
0.05 to 0.24 s and 20 to 31 MiB each, except `rust_hard` (621 functions):
33.5 s and 295 MiB, 33.9 s and 284 MiB stripped (round 17: 32.0 s and 293
MiB, 32.7 s and 290 MiB). Under `--assume-default-mxcsr` the times are the
same within 1%.

Fresh-process query times on the frozen Emerald default index, three runs each:

| Query | Wall s | Peak KiB |
|---|---:|---:|
| `--function Random` | 0.21 to 0.22 | 164,400 to 165,368 |
| `--transitive-effects CB2_InitBattle` | 0.21 to 0.22 | 163,812 to 165,820 |
| `--call-paths CB2_InitBattle Random` | 0.21 to 0.22 | 164,664 to 165,688 |
| `--stats` | 0.26 to 0.27 | 164,124 to 165,108 |
| `--explain-unknown AddTextPrinter` | 0.21 to 0.22 | 164,104 to 165,592 |

Loading the larger V13 rows costs 0.01 to 0.02 s and about 20 MiB per query
over round 17.

Evidence archive: `~/.cache/custom_ir-round18-56267ef578-evidence.tar.gz`,
SHA-256 `a76d1a76eb413c3a4c9873d8de99c6841eda82cd9788d2a322cf0967c81a215c`.
After extraction, all 679 manifest entries passed `sha256sum -c`. It holds the
eighteen indexes, the four `--assume-default-mxcsr` x86 indexes and the
release profiles, every gate log and timing, the query outputs named in the
report (including the `--explain-unknown` and `--selector-breakdown` cases),
the declared-contract and proved-receipt projects, round 17's six GBA/N64
indexes and twelve x86-64 indexes (`baseline/`), the index-to-index diffs,
the row counts behind the report's tables (`metrics.py`, `metrics-*.tsv`),
the determinism record, the alternating timing record and the additional
fuzz seeds. It holds no commercial binaries and none of the benchmark
executables; the `pokeemerald.*` files under `two-build.*/` are the workspace
gate's synthetic fixtures.

### Reproduction

From the repository root at the freeze, with `POKEEMERALD_DIR` naming a
directory that holds just the paired `pokeemerald.elf` and `pokeemerald.gba`,
`ROM` the `.n64` image, and `IR_BENCHMARKS_DIR` the benchmark checkout:

```sh
export D=$(mktemp -d)
tar -xzf ~/.cache/custom_ir-round18-56267ef578-evidence.tar.gz -C "$D"
(cd "$D"; sha256sum --quiet -c contents.sha256)
E=$D; export D=$(mktemp -d); mkdir "$D/x86"
cp -r "$E"/{sm64-default,sm64-machine,contracts,first.json,second.json,second-open.json,census.py,frozen.sh,smoke.sh,baseline} "$D/"
export POKEEMERALD_DIR=/path/to/paired-images ROM='/path/to/Super Mario 64 (USA).n64' IR_BENCHMARKS_DIR=/path/to/ir_benchmarks
for gate in preflight clippy workspace external seeds release live indexes contracts determinism; do bash "$D/frozen.sh" "$gate" || exit; done
for n in sm64-default emerald sm64-contract emerald-contract emerald-proved modern; do cmp "$E/$n.index" "$D/$n.index"; done
```

Each `frozen.sh` invocation writes the two-build fixture evidence into a
fresh `$D/two-build.*` directory. The `abtiming` gate needs round 17's
executable as `$D/custom-ir-r17`.

## 21. Round 19: frozen whole-image measurements

Rust freeze `6084c72c0774b4b76b8215b8fcef2c91f9eca405`. The GBA, N64 and x86-64 workloads are §20's. One
process per image, serial, after the other gates, on the release executable
built at the freeze (`binary.sha256`); the PE, reuse and determinism builds
ran concurrently (each build is one single-threaded process; the host has 32
cores and 91 GiB).

| Index | R18 wall s | R19 wall s | R18 peak KiB | R19 peak KiB | R18 index bytes | R19 index bytes | Records / failed |
|---|---:|---:|---:|---:|---:|---:|---:|
| SM64 default | 31.65 | 32.06 | 367,204 | 368,800 | 528,441 | 599,259 | 2,301 / 0 |
| SM64 declared | 34.30 | 35.83 | 383,316 | 386,600 | 536,654 | 606,955 | 2,301 / 0 |
| Emerald default | 94.99 | 97.48 | 614,104 | 626,848 | 3,951,987 | 4,162,173 | 15,913 / 0 |
| Emerald declared | 96.30 | 101.41 | 639,212 | 645,260 | 4,187,135 | 4,315,236 | 15,913 / 0 |
| Emerald proved receipt | 92.37 | 98.80 | 599,804 | 622,280 | 3,966,717 | 4,176,971 | 15,913 / 0 |
| Emerald, modern GCC | 105.98 | 107.61 | 532,852 | 547,220 | 4,290,189 | 4,526,745 | 16,265 / 1 |

The indexes are schema V14; they grew 3% to 13% with the cause sites (SM64
most: 8,999 sites in 2,301 rows).

Every second build, x86-64 and PE included, was byte-identical to the
first (`determinism.log`, 22 lines), and so was a second Emerald build with
reuse records. The 22 second builds ran at once: the six GBA/N64 ones took
46.51, 53.72, 133.21, 137.21, 132.87 and 143.02 s, 33% to 50% over their
serial first builds, so concurrent wall times here are not comparable with
serial ones.

Two earlier sweeps were stopped when review fixes changed the code; this one
ran every case at the freeze. It stopped two cases on errors in the gate
script, not in the code: the fuzz-seed summary's pattern missed lines that
begin with progress dots (all four seeds had passed), and the PE `check`
case named no query, which ended the `live` case before its last check. The
corrected cases ran again at the same commit (`sweep-rerun.log`).

Round 18's frozen executable and this round's, alternating on one host
(`ab-timing.txt`):

| Run | R18 Emerald s | R19 Emerald s | R18 SM64 s | R19 SM64 s | R18 / R19 Emerald peak KiB | R18 / R19 SM64 peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 106.86 | 109.09 | 35.41 | 36.54 | 620,164 / 612,180 | 366,120 / 367,748 |
| 2 | 103.43 | 96.43 | 31.40 | 32.88 | 607,964 / 627,160 | 368,388 / 367,792 |

A workload unrelated to this repository took about three cores of the host
from shortly before these runs, so the spread between runs (up to 13 s on
Emerald) exceeds the difference between the executables: Emerald means 105.1
s (R18) and 102.8 s (R19), SM64 33.4 s and 34.7 s. Against round 18's frozen
serial builds, this round's took 2.6% longer on Emerald (97.48 against 94.99
s) and 1.3% on SM64, with peak memory within 2.1%.

The x86-64 executables index in 0.05 to 0.14 s and 20 to 33 MiB each, except
`rust_hard`: 33.7 s and 300 MiB, 34.3 s and 282 MiB stripped (round 18: 33.5
s and 295 MiB, 33.9 s and 284 MiB); `--assume-default-mxcsr` is within 1%.

The PE32+ ladder (REPORT round 19 has rows and unknown counts), built
concurrently with up to seven other builds:

| Index | Wall s | Peak KiB | Retypd s | Aggregation s |
|---|---:|---:|---:|---:|
| `zlib1.dll` | 10.80 | 204,624 | | |
| `libcocos2d.dll` | 70.66 | 1,262,564 | | |
| `sqlite3.dll` | 328.35 | 647,828 | 247 | 54 |
| `libExtensions.dll` | 1.98 | 57,088 | | |
| `fmod.dll` | 960.84 | 2,046,336 | 615 | 299 |
| `GeometryDash.exe` | 347.37 | 974,496 | 169 | 75 |
| `libcocos2d.dll` + zlib1 | 71.84 | 1,267,852 | | |
| `libExtensions.dll` + libcocos2d, sqlite3 | 2.24 | 161,068 | | |
| `GeometryDash.exe` + libcocos2d, libExtensions, fmod | 343.34 | 1,120,968 | | |

`fmod.dll` and `sqlite3.dll` spend three quarters of their time in type
inference, and 39 and 30 of their failed rows exceed its inherited-layout
budget. Keeping export summaries to the end of the build holds about 0.8 GB
more for `fmod.dll` (1.26 GB without `--index-exports` during development).

Incremental builds (`reuse.log`), cold `--index-reusable` against
`--reuse-index`, all byte-identical:

| Case | Cold s | Warm s | Cold / warm peak KiB | Reused / analyzed |
|---|---:|---:|---:|---:|
| Emerald, unchanged | 118.56 | 16.77 | 733,672 / 641,244 | 15,903 / 0 |
| SM64, unchanged | 39.31 | 5.32 | 376,904 / 179,796 | 2,300 / 0 |
| Emerald declared, one contract edited (fallback) | 122.01 | 113.10 | 760,688 / 1,003,628 | 0 / 15,903 |
| GeometryDash, libcocos2d linked → alone | 391.37 | 374.00 | 1,246,876 / 1,396,804 | 7,408 / 8,284 |
| GeometryDash, libExtensions linked → alone | 391.74 | 302.98 | 1,204,696 / 1,365,732 | 10,379 / 5,313 |

These ran with up to nine builds at once: the cold Emerald build took 118.6
s here against 97.5 s alone. Run serially during development, on earlier
builds of this track, an unchanged Emerald took 95.9 s cold and 15.7 s warm,
SM64 33.0 s and 5.2 s, and the libExtensions swap 331 s and 272 s. Writing
the records cost nothing measurable there (Emerald 95.0 s cold reusable
against 96.7 s plain) and grows the Emerald index to 10.5 MB; a warm
build also holds the earlier records, which is why a fallback build peaks
about 240 MB above its cold build.

Fresh-process query times on the frozen Emerald default index, three runs each:

| Query | Wall s | Peak KiB |
|---|---:|---:|
| `--function Random` | 0.22 | 167,304 to 169,092 |
| `--transitive-effects CB2_InitBattle` | 0.22 to 0.23 | 167,988 to 168,628 |
| `--call-paths CB2_InitBattle Random` | 0.22 to 0.23 | 167,976 to 168,076 |
| `--stats` | 0.27 to 0.28 | 167,496 to 168,940 |
| `--explain-unknown AddTextPrinter` | 0.22 | 167,556 to 167,788 |

The V14 rows cost 0.01 s and about 3 MiB per query over round 18.

Evidence archive: `~/.cache/custom_ir-round19-6084c72c07-evidence.tar.gz`,
SHA-256 `fd553b36e1deb3111c7eb6c7ad332d3a530620d2b327bfa9d44fe2b35ca3a3ac`.
After extraction, all 846 manifest entries passed `sha256sum -c`. It holds
the six GBA/N64 indexes, the twelve x86-64 indexes and the four
`--assume-default-mxcsr` ones, the runtime-pack indexes and projects, the
reuse indexes of Emerald and SM64 with their records, the release profiles
(PE included), every gate log and timing, the query outputs named in the
report, round 18's GBA/N64 and x86-64 indexes (`baseline/`), the
index-to-index diffs, the row counts behind the report's tables
(`metrics.py`, `metrics-*.tsv`), the determinism and reuse records, the
alternating timing record, the additional fuzz seeds and `NOTES.txt`. It
holds no commercial binaries, none of the benchmark executables and no index
of a Geometry Dash binary (`pe-indexes.sha256` and `reuse-indexes.sha256`
hold their hashes); the `pokeemerald.*` files under `two-build.*/` are the
workspace gate's synthetic fixtures.

### Reproduction

From the repository root at the freeze, with `POKEEMERALD_DIR` naming a
directory that holds just the paired `pokeemerald.elf` and `pokeemerald.gba`,
`ROM` the `.n64` image, `IR_BENCHMARKS_DIR` the benchmark checkout, and the
Geometry Dash installation at the path `frozen.sh` names (`GD`):

```sh
export D=$(mktemp -d)
tar -xzf ~/.cache/custom_ir-round19-6084c72c07-evidence.tar.gz -C "$D"
(cd "$D"; sha256sum --quiet -c contents.sha256)
E=$D; export D=$(mktemp -d); mkdir "$D/x86"
cp -r "$E"/{sm64-default,sm64-machine,contracts,first.json,second.json,second-open.json,census.py,metrics.py,frozen.sh,smoke.sh,baseline} "$D/"
export POKEEMERALD_DIR=/path/to/paired-images ROM='/path/to/Super Mario 64 (USA).n64' IR_BENCHMARKS_DIR=/path/to/ir_benchmarks
for gate in preflight clippy workspace external seeds release live indexes contracts pe reuse determinism; do bash "$D/frozen.sh" "$gate" || exit; done
for n in sm64-default emerald sm64-contract emerald-contract emerald-proved modern; do cmp "$E/$n.index" "$D/$n.index"; done
```

Each `frozen.sh` invocation writes the two-build fixture evidence into a
fresh `$D/two-build.*` directory. The `abtiming` gate needs round 18's
executable as `$D/custom-ir-r18`. The PE indexes are not in the archive
(they derive from commercial binaries); `pe-indexes.sha256` holds their
hashes.

## 22. Round 20: bounded serial comparison

Code `110c638e14`, frozen R19 CLI `9223440a8611c95f…` versus R20
`4e37bc908a982bc8…`. One serial index build per executable with
`--max-functions 8`, then another R20 build and byte comparison. The cap
limits admitted bodies, not the number of roots the loader enumerates.
Modern Emerald uses the compiled modern ELF/GBA pair and private-stack
values; SM64 uses the archived R19 default project. `/usr/bin/time` wall
seconds (0.01 s resolution), peak RSS KiB. No CPU pinning or cache flush.

| Input | R19 s | R20 s | R19 KiB | R20 KiB |
|---|---:|---:|---:|---:|
| Modern Emerald | 0.15 | 0.15 | 125544 | 127312 |
| SM64 | 0.03 | 0.03 | 33168 | 33508 |
| ELF link host (unlinked) | <0.01 | <0.01 | 18284 | 18140 |
| zlib1.dll | 0.01 | 0.01 | 20876 | 21996 |
| libcocos2d.dll | 0.03 | 0.03 | 49296 | 51096 |
| sqlite3.dll | 0.03 | 0.03 | 29360 | 29528 |
| fmod.dll | 0.02 | 0.02 | 36356 | 37456 |
| GeometryDash.exe | 0.08 | 0.08 | 113292 | 114392 |

All eight pairs of R20 cold builds were byte-identical. Capped zlib cold
versus `--reuse-index` was also byte-identical: eight SCCs analyzed vs eight
replayed, eight vs zero exact region attempts. The linked ELF integration
test separately checks cold/warm bytes under changed and unchanged bindings.
These are reproducibility checks, not whole-image speedup estimates.

The signature-only layout path computes the region's partition, then
materializes only reachable shapes and skips witness maps not used by the
index. Equivalent omission sets no longer trigger another identical solve.
Profiles separate initial exact region attempts, widened retries, successful
omission recoveries and inherited widening without retry. A count of
widened rows alone cannot tell how often the solver ran out of budget.

The two named fmod reproducers remain negative results with the 64-function
cap: `0x180139098` failed the 16M field-work budget (0.26 s);
`0x1800b7df0` failed the affine state budget (0.33 s). No budgets were
raised to make those cases pass. No `--jobs` implementation or scaling curve:
the existing schedule shares variant eviction and trampoline credits. A cold
serial replay baseline must survive a different worker completion order
before parallel output could be compared meaningfully.

Evidence: `~/.cache/custom_ir-round20-110c638e14-evidence.tar.gz` contains
the measurement script, hashes, checks and selected review output, not the
input images, executables or indexes. Verify after extraction with
`sha256sum --quiet -c contents.sha256`. To reproduce the scaled comparison,
set `OLD`, `NEW` to both release CLIs, `D` to an empty scratch directory
containing the R19 `sm64-default` project, and `GD`, `MODERN`, `ROM` to
compiled image locations; run `bash serial.sh` from the repository root.

## 23. Round 21: parallel index builds

Frozen Rust commit `55576c0c18`; release CLI SHA-256 `a4dabaaca826585c…`.
One build per row and job count, run one after another on a shared Ryzen 9
9950X workstation (32 threads; other users' processes kept running), no
CPU pinning or cache control; `/usr/bin/time` wall seconds and peak RSS of the
jobs 1 and jobs 12 runs. PE libraries are built with `--index-exports`;
linked builds take the jobs 1 library indexes. Emerald is the classic
`pokeemerald` ELF/GBA pair (SHA-1 `f3ae0881…`) with `--index-private-stack-values`; SM64 the archived R19
`sm64-default` project; `cpp_hard` and `rust_hard` are the x86-64 benchmark
executables.

| Build | Records | Index bytes | jobs 1 s | jobs 4 s | jobs 8 s | jobs 12 s | ×12 | RSS 1 MiB | RSS 12 MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| SM64 (`sm64-default`) | 2,301 | 594,534 | 30.37 | 9.26 | 6.04 | 4.89 | 6.2 | 412 | 1,457 |
| Classic Emerald | 15,913 | 4,127,822 | 75.95 | 21.23 | 11.90 | 8.86 | 8.6 | 654 | 1,743 |
| `cpp_hard` | 102 | 18,667 | 0.16 | 0.08 | 0.07 | 0.07 | 2.3 | 35 | 55 |
| `rust_hard` | 621 | 214,690 | 31.87 | 12.86 | 10.55 | 9.97 | 3.2 | 340 | 1,292 |
| zlib1.dll | 185 | 230,351 | 7.63 | 2.19 | 1.86 | 1.89 | 4.0 | 242 | 602 |
| libExtensions.dll | 846 | 929,619 | 1.75 | 0.56 | 0.39 | 0.40 | 4.4 | 85 | 196 |
| libExtensions.dll, linked | 846 | 1,867,286 | 2.77 | 1.29 | 1.11 | 1.02 | 2.7 | 332 | 410 |
| libcocos2d.dll | 5,358 | 12,954,403 | 46.48 | 14.46 | 8.49 | 6.71 | 6.9 | 1,556 | 2,174 |
| libcocos2d.dll, linked | 5,358 | 12,950,630 | 46.39 | 14.63 | 8.70 | 6.76 | 6.9 | 1,576 | 2,247 |
| sqlite3.dll | 1,611 | 1,445,269 | 255.50 | 67.27 | 41.83 | 29.81 | 8.6 | 534 | 2,705 |
| fmod.dll | 3,857 | 5,950,629 | 197.77 | 52.90 | 29.12 | 21.07 | 9.4 | 1,266 | 2,653 |
| GeometryDash.exe | 15,713 | 5,609,172 | 278.95 | 78.79 | 46.28 | 34.27 | 8.1 | 1,090 | 3,267 |
| GeometryDash.exe, linked | 15,713 | 5,827,140 | 419.80 | 122.47 | 71.45 | 51.44 | 8.2 | 1,726 | 3,604 |

All 39 indexes built at 4, 8 and 12 jobs are byte-identical to the jobs 1
index of the same inputs. The same sweep on `b15c4898a1`, the commit before
the final review fixes, wrote the same 52 index files byte for byte.
Emerald, sqlite3, fmod and both GeometryDash builds reach 8.1 to 9.4 times at
12 jobs. libcocos2d reaches 6.9 times. `rust_hard` stops near 3 times (its
bottleneck was not investigated); libExtensions and zlib1 finish in seconds.
Peak RSS at 12 jobs is 1.2 to 5.1 times the serial peak (sqlite3: 534 to
2,705 MiB), though not monotonic in the job count. Workers hold their own
analyses. The merge
holds finished components' results until their turn in serial order, with
no cap of its own. Discovery holds encoded artifacts ahead of the in-order
catalog consumer, up to 256 MiB. That budget counts each running discovery
at the largest artifact it may encode (8 MiB), and only the entry the
catalog waits on may pass it.

Reuse of the records of an `--index-reusable` build, same CLI and inputs:

| Build | Cold s | Warm s | Replayed / analyzed components | Cold = warm bytes |
|---|---:|---:|---|---|
| SM64, jobs 1 | 31.13 | 4.98 | 2,300 / 0 | yes |
| SM64, jobs 12 | 4.93 | 1.04 | 2,300 / 0 | yes |
| GeometryDash.exe linked, jobs 1 | 416.74 | 56.57 | 15,692 / 0 | yes |
| GeometryDash.exe linked, jobs 12 | 54.53 | 13.84 | 15,692 / 0 | yes |
| Emerald with the R19 `__umodsi3` receipt over a default build, jobs 12 | 9.35 | 9.44 | 9,680 / 6,223 | yes |

The reusable indexes are also byte-identical between 1 and 12 jobs. Their
fingerprint covers the writing executable's path and file metadata, so
another build of the CLI writes other reusable bytes. In the Emerald receipt
row, 9,680 components replayed and 6,223 were reanalyzed. This pair showed
no wall-time gain: 9.35 s cold, 9.44 s warm.

sqlite3's critical path ran through 21-, 41- and 47-member cycles whose joint
analyses fail. Their members' alone-retries now run side by side, which took
the 12-job build from 48.1 to 28.1 s (29.81 s in the frozen sweep above). At
1 job, the frozen profile reports 134.9 s of affine projection over all
regions and 416 widened retries. No output-preserving way to skip an exact
attempt that will fail was found.

`shape::required` now takes the largest source map when it is not shared
(and clones it otherwise), then merges the smaller ones into it. Emerald's
`sketch_record` time is 2.31 s at the freeze. No before/after pair of that
change alone is retained. An R20 profile of the same build (10.14 s) was
taken alongside a `perf` recording and is not comparable. `custom-ir diff`
reported zero changed Emerald rows against R19 and a changed contract text;
in R21 it did not compare shapes or input/output types.

### Reproduction

Run each stage of `cert.sh` (in the evidence archive) separately from the
repository root. Start with `D=/tmp/scratch bash cert.sh release`, which
builds and installs the CLI the other stages run. The remaining stages are
`clippy`, `workspace`, `gates`, `alone`, `linked`, `determinism`, `reuse`
and `diffs`. The variables at the script's top name the inputs:
* the Geometry Dash directory;
* the SM64 ROM;
* the Emerald ELF/GBA pair (`POKEEMERALD_DIR`);
* the `ir_benchmarks` executables;
* the R19 `sm64-default` project and receipt.

`commands.txt` records each command a stage runs through its `run` helper.
The extended fuzz commands are in `logs/fuzz-extended/commands.txt`.

Evidence: `~/.cache/custom_ir-round21-55576c0c18-evidence.tar.gz` (SHA-256
`2ce973f5c093e86aee3d411f50fd4ea42ea14400f7333e2612b1817b9d96f3a6`) holds the
scripts, logs, tables, profiles, small indexes, diffs, query transcripts and
review records. It does not hold input images, executables or the PE
indexes. `built-indexes.sha256` lists the SHA-256 of every index built,
shipped or not. Verify after extraction with
`sha256sum --quiet -c contents.sha256`.

## 24. Round 22: Win64 frame recovery, projection speedups and bounded dispatch

Frozen Rust commit `638e3a5f80`; release CLI SHA-256 `43e0d8ca6a2d7b76…`.
Every build ran sequentially one after another under a `systemd-run --user
--scope -p MemoryMax=32G -p MemorySwapMax=0` cap on the same shared 32-thread
Ryzen 9 9950X workstation, with no CPU pinning or cache control; `/usr/bin/time`
records wall seconds and peak RSS. Inputs and flags match §23.

### Uncontended Round 21 (`55576c0c18`) vs Round 22 (`638e3a5f80`) A/B

Measured back to back on the same machine under the same 32 GiB cap (`ab-base`
followed by `alone`):

| Build | Jobs | R21 wall s | R22 wall s | Speedup | R21 RSS MiB | R22 RSS MiB | R21 `affine_projection` s | R22 `affine_projection` s | R21 `retypd` s | R22 `retypd` s | R21 `writer_limited` | R22 `writer_limited` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `sqlite3.dll` | 1 | 264.18 | **182.19** | **1.45×** | 561 | 555 | 140.72 | **73.52** | 229.46 | **147.61** | 0 | 0 |
| `sqlite3.dll` | 12 | 30.56 | **23.75** | **1.29×** | 2,736 | 3,127 | 148.33 | **78.65** | 233.53 | **154.07** | 0 | 0 |
| `libcocos2d.dll` | 1 | 47.61 | **26.40** | **1.80×** | 1,555 | **923** | 2.97 | **1.60** | 27.04 | **11.83** | 1,659 | 1,830 |
| `libcocos2d.dll` | 12 | 6.83 | **3.93** | **1.74×** | 2,214 | **1,405** | 3.46 | **1.82** | 35.49 | **14.34** | 1,659 | 1,830 |
| `GeometryDash.exe` | 12 | 35.16 | **30.89** | **1.14×** | 3,308 | **3,200** | 26.66 | **18.35** | 182.19 | **136.06** | 24,003 | **57** |

Three effects account for these gains:
1. **Output-isomorphic cyclic affine projection (`solve.rs`).** Inline `Blockers`
   bitsets (`u128` + overflow `Vec`), dense `Vec` hub lookup with a hub-free
   fast path in `AddressGraph::next_step`, and reusable `FxHashMap` row
   accumulators materialized into `BTreeMap`s only on `Ok` cut `sqlite3.dll`'s
   serial `affine_projection_us` from **140.72 s to 73.52 s** (**−47.8%**,
   `1.91×`, **−67.20 s**); together with smaller frame-recovered constraint
   graphs (`widened_region_retries: 416 → 389`), serial `retypd_us` dropped by
   **81.85 s** (`229.46 → 147.61 s`), accounting for **81.85 s** of the
   **81.99 s** serial wall-time reduction.
2. **Win64 callee home-space spills and `/GS` canary XOR cancellation (`frame.rs`).**
   Preserving callee-saved registers spilled into `[+8, +40)` and cancelling
   stack-cookie XORs shed bogus callee-saved register inputs on **1,962**
   functions in `libcocos2d.dll` (and **2,682** in `GeometryDash.exe`, **894**
   in `sqlite3.dll`), shrinking constraint graphs enough to cut `libcocos2d.dll`
   serial `retypd_us` from **27.04 s to 11.83 s** and serial peak RSS by
   **40.6%**.
3. **Memoized `SlotAnswer` queries and `max(128 * jobs, 1024)` topological
   dispatch window (`whole/codeptr.rs`, `whole/schedule.rs`).** Caching `(vptr, slot,
   format)` queries eliminated `GeometryDash.exe`'s premature `slot_reads`
   exhaustion (`writer_limited: 24,003 → 57`), while a 1,536-component window at
   12 jobs (`96` throttled `GeometryDash.exe` to 53.3 s in an experiment) kept
   workers fed without inflating peak RSS (`3,308 → 3,200 MiB`).

The independent Round 22 audit reported this `fmod.dll` slowdown, using
different runs from the A/B table above:

| Build | Jobs | R21 wall s | R22 wall s |
|---|---:|---:|---:|
| `fmod.dll`, standalone | 1 | 197.8 | 231.6 |
| `fmod.dll`, standalone | 12 | 20.90 | 27.79 |

Serial affine projection still fell from 32.46 to 19.82 s. Improved frame
recovery exposed more summary information: scheme projection rose from
16.47 to 41.84 s and aggregation from 19.48 to 33.26 s, despite fewer
widened-region retries (73 → 48). This was a precision-for-time trade-off,
not a slowdown in affine projection.

### 13-build parallel scaling & determinism (`638e3a5f80`)

| Build | Records | Index bytes | jobs 1 s | jobs 4 s | jobs 8 s | jobs 12 s | ×12 | RSS 1 MiB | RSS 12 MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| SM64 (`sm64-default`) | 2,301 | 594,540 | 26.26 | 7.89 | 5.20 | 4.16 | 6.3 | 385 | 1,231 |
| Classic Emerald | 15,913 | 4,127,822 | 73.77 | 21.32 | 14.52 | 11.79 | 6.3 | 669 | 1,625 |
| `cpp_hard` | 103 | 18,740 | 0.17 | 0.07 | 0.06 | 0.06 | 2.8 | 36 | 53 |
| `rust_hard` | 621 | 243,798 | 27.69 | 10.44 | 8.43 | 8.19 | 3.4 | 359 | 1,317 |
| zlib1.dll | 185 | 204,903 | 6.00 | 1.89 | 1.46 | 1.46 | 4.1 | 216 | 628 |
| libExtensions.dll | 846 | 774,621 | 1.67 | 0.52 | 0.37 | 0.32 | 5.2 | 77 | 176 |
| libExtensions.dll, linked | 846 | 1,737,404 | 2.52 | 1.13 | 0.97 | 0.90 | 2.8 | 291 | 376 |
| libcocos2d.dll | 5,359 | 10,863,063 | 26.40 | 7.88 | 5.06 | 3.93 | 6.7 | 923 | 1,405 |
| libcocos2d.dll, linked | 5,359 | 10,915,749 | 26.56 | 7.99 | 4.95 | 4.00 | 6.6 | 931 | 1,469 |
| sqlite3.dll | 1,611 | 1,421,715 | 182.19 | 49.93 | 32.86 | 23.75 | 7.7 | 555 | 3,127 |
| fmod.dll | 3,857 | 4,651,961 | 231.61 | 64.59 | 36.03 | 26.67 | 8.7 | 1,716 | 3,360 |
| GeometryDash.exe | 15,713 | 5,969,473 | 229.80 | 67.12 | 40.23 | 30.89 | 7.4 | 1,019 | 3,200 |
| GeometryDash.exe, linked | 15,713 | 6,203,214 | 316.22 | 89.72 | 51.52 | 39.41 | 8.0 | 1,346 | 3,317 |

All **39** multi-job indexes (`jobs 4`, `8`, `12` across all 13 builds) are
`cmp`-identical to the corresponding `jobs 1` index. Classic Emerald (`SHA-256
4832b97d68585451…`) is also byte-for-byte identical to Round 21's archived
index. Linked `GeometryDash.exe` dropped from **419.80 s → 316.22 s** at 1 job
and **51.44 s → 39.41 s** at 12 jobs.

### Incremental `--index-reusable` / `--reuse-index`

| Build | Cold s | Warm s | Replayed / analyzed components | Cold = warm bytes |
|---|---:|---:|---|---|
| SM64, jobs 1 | 25.99 | 4.78 | 2,300 / 0 | yes |
| SM64, jobs 12 | 4.22 | 0.99 | 2,300 / 0 | yes |
| GeometryDash.exe linked, jobs 1 | 300.74 | 55.10 | 15,690 / 0 | yes |
| GeometryDash.exe linked, jobs 12 | 42.10 | 12.80 | 15,690 / 0 | yes |
| Emerald with the R19 `__umodsi3` receipt over a default build, jobs 12 | 12.25 | 12.00 | 9,680 / 6,223 | yes |

All **7** reusable comparisons (4 cold-vs-warm pairs, 2 `jobs 1 == jobs 12`
reusable pairs, and the Emerald receipt replay over a default build) are
`cmp`-identical, with `reuse_fallback: false` on every run.

### Reproduction

Run each stage of `cert.sh` (in the evidence archive) from the repository root:
`release`, `clippy`, `workspace`, `gates`, `ab-base`, `alone`, `linked`,
`determinism`, `reuse`, `diffs`, followed by `python3 re_harvest.py`.

Evidence: `~/.cache/custom_ir-round22-638e3a5f80-evidence.tar.gz` (SHA-256
`92afecf3f9cf68e772feacb611f33da0b291d52dd044b27c38945a191ab12d27`, 287 files)
holds the scripts, logs, scaling and A/B tables, profiles, non-PE `jobs 1`
indexes, diffs and RE query transcripts, and omits all input images, executables
and PE indexes (`built-indexes.sha256` records every built index's SHA-256).
Verify after extraction with `sha256sum --quiet -c contents.sha256`.

## 25. Round 23: exact Retypd work and seekable queries

Frozen Rust commit `3742ce84dc58`; release CLI SHA-256
`9e63cb278e425f034999caacf4471d23391d6f5185f222563d31278a0b5ebcb8`.
Wall times are seconds and peak RSS is in KiB as recorded. Scaling records
are decoded record lines, not function counts.

### Uncontended baseline (`6cd9ea13cac6`) vs Round 23 (`3742ce84dc58`) A/B

Measured serially; arrows show baseline → freeze. Retypd phase counters are
accumulated microseconds, not elapsed wall time.

| Build | Jobs | Wall s | Speedup | Peak RSS KiB | `retypd_us` | `affine_projection_us` | `scheme_projection_us` | `widened_region_retries` |
|---|---:|---|---:|---|---|---|---|---|
| `sqlite3.alone` | 1 | 183.04 → 155.64 | 1.176× | 593276 → 474436 | 148899811 → 123756299 | 75003767 → 61664467 | 17374805 → 13347131 | 389 → 389 |
| `sqlite3.alone` | 12 | 23.87 → 21.55 | 1.108× | 3212848 → 2883756 | 154931582 → 131996395 | 79504314 → 66083174 | 18095095 → 14325337 | 389 → 389 |
| `fmod.alone` | 1 | 234.08 → 195.78 | 1.196× | 1758580 → 1302180 | 152969439 → 122173143 | 20184105 → 16641762 | 42180004 → 29914617 | 48 → 48 |
| `fmod.alone` | 12 | 25.91 → 22.28 | 1.163× | 3551200 → 3060000 | 177957475 → 147786620 | 22204776 → 19051812 | 49656583 → 35322556 | 48 → 48 |
| `GeometryDash.alone` | 1 | 233.0 → 209.66 | 1.111× | 1021128 → 882660 | 103427597 → 87280003 | 14393111 → 11855914 | 22030815 → 16487720 | 27 → 27 |
| `GeometryDash.alone` | 12 | 30.28 → 27.04 | 1.120× | 3158956 → 2874828 | 133591471 → 115571038 | 17965293 → 15405510 | 27560191 → 21464279 | 27 → 27 |
| `GeometryDash.linked` | 1 | 310.63 → 277.44 | 1.120× | 1398208 → 1182124 | 157258613 → 132199033 | 24719528 → 20490139 | 33717422 → 24549982 | 42 → 42 |
| `GeometryDash.linked` | 12 | 39.21 → 34.97 | 1.121× | 3251812 → 2945296 | 204412875 → 175915542 | 31136132 → 26779076 | 42820504 → 32520013 | 42 → 42 |
| `libcocos2d.alone` | 1 | 25.93 → 23.24 | 1.116× | 945980 → 794472 | 11552420 → 9536599 | 1562948 → 1191611 | 2961857 → 2068885 | 2 → 2 |
| `libcocos2d.alone` | 12 | 3.87 → 3.31 | 1.169× | 1451184 → 1262088 | 14418445 → 12244493 | 1830334 → 1491103 | 3441488 → 2512757 | 2 → 2 |
| Classic Emerald | 1 | 78.28 → 68.49 | 1.143× | 666604 → 615732 | 28435701 → 22886893 | 4304109 → 3606959 | 4042255 → 2806334 | 12 → 12 |
| Classic Emerald | 12 | 9.13 → 8.14 | 1.122× | 1822740 → 1644968 | 34408893 → 29847590 | 5154177 → 4585158 | 4988422 → 3635144 | 12 → 12 |

Both projection counters fell in each measured pair while widened retries
were unchanged. The pairs compare complete freeze builds to the audit
baseline, not Retypd in isolation.

### 13-build parallel scaling & determinism (`3742ce84dc58`)

| Build | Records | Index bytes | jobs 1 s | jobs 4 s | jobs 8 s | jobs 12 s | ×12 | RSS 1 KiB | RSS 12 KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| SM64 (`sm64-default`) | 2303 | 594540 | 22.71 | 7.00 | 4.35 | 3.56 | 6.38 | 370612 | 1301748 |
| Classic Emerald | 40551 | 4127822 | 68.49 | 19.17 | 10.61 | 8.14 | 8.41 | 615732 | 1644968 |
| `cpp_hard` | 165 | 18740 | 0.17 | 0.08 | 0.07 | 0.07 | 2.43 | 37696 | 54076 |
| `rust_hard` | 734 | 243800 | 26.18 | 10.12 | 8.25 | 7.91 | 3.31 | 309988 | 1281348 |
| `zlib1.alone` | 316 | 204995 | 5.27 | 1.79 | 1.40 | 1.37 | 3.85 | 194088 | 547284 |
| `libExtensions.alone` | 2322 | 783686 | 1.67 | 0.51 | 0.36 | 0.31 | 5.39 | 81672 | 188640 |
| `libExtensions.linked` | 2325 | 1744612 | 2.57 | 1.13 | 0.93 | 0.89 | 2.89 | 299572 | 375852 |
| `libcocos2d.alone` | 11823 | 10856068 | 23.24 | 7.14 | 4.29 | 3.31 | 7.02 | 794472 | 1262088 |
| `libcocos2d.linked` | 11824 | 10909943 | 23.47 | 7.13 | 4.20 | 3.31 | 7.09 | 800520 | 1301504 |
| `sqlite3.alone` | 2007 | 1421835 | 155.64 | 43.44 | 29.78 | 21.55 | 7.22 | 474436 | 2883756 |
| `fmod.alone` | 5119 | 4653713 | 195.78 | 53.73 | 29.52 | 22.28 | 8.79 | 1302180 | 3060000 |
| `GeometryDash.alone` | 17047 | 5983761 | 209.66 | 61.09 | 34.53 | 27.04 | 7.75 | 882660 | 2874828 |
| `GeometryDash.linked` | 17052 | 6216665 | 277.44 | 82.51 | 48.52 | 34.97 | 7.93 | 1182124 | 2945296 |

All **39 / 39** multi-job comparisons are byte-identical to their `jobs 1`
index (`jobs 4`, `8` and `12` for each build).

### Incremental `--index-reusable` / `--reuse-index`

| Build | Cold s | Warm s | Replayed / analyzed components | Cold = warm bytes |
|---|---:|---:|---|---|
| SM64, jobs 1 | 22.81 | 4.82 | 2300 / 0 | yes |
| SM64, jobs 12 | 3.59 | 0.92 | 2300 / 0 | yes |
| `GeometryDash.linked`, jobs 1 | 267.53 | 56.06 | 15690 / 185 | yes |
| `GeometryDash.linked`, jobs 12 | 37.67 | 12.15 | 15690 / 185 | yes |
| Proved Emerald over a default build, jobs 12 | 11.17 | 11.02 | 9680 / 6223 | yes |

All **7 / 7** comparisons are byte-identical, including the two cold
`jobs 1 == jobs 12` comparisons; all 11 profiles report `reuse_fallback: false`.
The Emerald comparison is against the proved cold index; its warm build
reuses the default index, which took 11.16 s to build.

### Track 4: `WorkspaceSession` / QIDX v2 query latency

Cold timings are medians of five fresh-process runs per path; the OS page
cache was not dropped. Warm timings are medians of 50 request/response round
trips after the first response in one cached `--batch` process.

| Standalone archive | Selector | Cold archive ms | Cold `.qidx` ms | Warm batch ms | Cache build ms | Cache bytes | Stdout byte-identical |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `libcocos2d.dll` | `CCNode::update` | 437.573 | 31.960 | 1.073 | 566.887 | 29693251 | yes |
| `GeometryDash.exe` | `0x140001040` | 217.247 | 22.604 | 0.053 | 568.014 | 80248406 | yes |
| `sqlite3.dll` | `sqlite3_open` | 71.757 | 5.698 | 0.151 | 118.548 | 11722644 | yes |

### Reproduction

Use the archived `cert.sh` from the repository root with its recorded input
paths and frozen CLI; see the archived `SUMMARY.md` for the gate matrix,
commands' results, index hashes and query-output digests. The scaling,
baseline A/B and reusable runs have separate stages; `re/` contains the
selected function-query transcripts.

Evidence: `~/.cache/custom_ir-round23-3742ce84dc-evidence.tar.gz` (SHA-256
`ecf002d8c9feca0f2557e1e4e645ed04da2ba75bf1e1b452ca2c991c156ca596`,
331 files verified). Verify after extraction with
`sha256sum --quiet -c contents.sha256`.

## 26. Round 24: callback evidence and retained sessions

Frozen Rust commit `167ec0e621b64ee28e7c82ef3f6da7c397f72d41`; release CLI SHA-256
`dc4a6d1f20bda6aac6907fba0b9eea5f340e7715caceaf9c8ad71437fba40a17`.
Wall seconds and peak RSS KiB are from serial subprocesses in user systemd memory
scopes (32 GiB RAM limit, zero swap); host scheduling was not reserved.

### Uncontended baseline (`3742ce84dc`) vs Round 24 (`167ec0e621`) A/B

Peak host PSI some avg10/avg60/avg300 before 14 A/B pairs: `0.00% / 0.00% / 0.00%`.
Pairs were fresh runs; every freeze A/B index matched its scaling counterpart.

| Build | Jobs | Wall s | Speedup | Peak RSS KiB |
| --- | --- | --- | --- | --- |
| sqlite3.alone | 1 | 151.18 → 156.16 | 0.968 | 466188 → 468996 |
| sqlite3.alone | 12 | 21.29 → 23.11 | 0.921 | 2939524 → 2866624 |
| fmod.alone | 1 | 181.64 → 180.25 | 1.008 | 1304120 → 1310700 |
| fmod.alone | 12 | 21.28 → 21.28 | 1.000 | 3032712 → 3040924 |
| GeometryDash.alone | 1 | 200.72 → 198.86 | 1.009 | 884620 → 883720 |
| GeometryDash.alone | 12 | 26.14 → 27.45 | 0.952 | 2989576 → 2952776 |
| GeometryDash.linked | 1 | 266.12 → 269.12 | 0.989 | 1126592 → 1243768 |
| GeometryDash.linked | 12 | 33.74 → 34.39 | 0.981 | 2970016 → 3055976 |
| libcocos2d.alone | 1 | 22.35 → 23.27 | 0.960 | 794508 → 829668 |
| libcocos2d.alone | 12 | 3.28 → 3.35 | 0.979 | 1247020 → 1357640 |
| rust_hard | 1 | 25.33 → 24.56 | 1.031 | 308960 → 311084 |
| rust_hard | 12 | 7.69 → 7.35 | 1.046 | 1267700 → 1110888 |
| emerald | 1 | 66.27 → 65.60 | 1.010 | 616172 → 623208 |
| emerald | 12 | 7.82 → 7.68 | 1.018 | 1661388 → 1574176 |

Retypd phase timings are accumulated microseconds, not elapsed wall time.
Each cell compares baseline → freeze. Projection counters are phase counters,
not separate wall-time measurements.

| build | jobs | retypd_us | kernel_solve_us | rule_setup_us | variance_closure_us | affine_projection_us | sketch_record_us | scalar_evidence_us | scheme_projection_us | exact_region_attempts | widened_region_retries | successful_omission_recoveries | inherited_widening_without_retry |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| sqlite3.alone | 1 | 120486039 → 124423785 | 92991006 → 95816627 | 2607234 → 2676809 | 15298080 → 15031817 | 60683073 → 63199068 | 2433295 → 2504924 | 5591925 → 5813924 | 12897132 → 13296477 | 2445 → 2532 | 389 → 389 | 100 → 100 | 58 → 58 |
| sqlite3.alone | 12 | 130114390 → 133610946 | 100687473 → 103094718 | 2543328 → 2575841 | 17733722 → 17250520 | 65424368 → 68008891 | 2601253 → 2601556 | 6130326 → 6286895 | 14087336 → 14439861 | 2445 → 2532 | 389 → 389 | 100 → 100 | 58 → 58 |
| fmod.alone | 1 | 112922140 → 112624102 | 72997831 → 73009434 | 5150137 → 5093054 | 17223900 → 17009971 | 15741815 → 15990002 | 9057506 → 9118906 | 15015397 → 14979913 | 27071659 → 26626577 | 5439 → 5476 | 48 → 49 | 49 → 50 | 1765 → 1768 |
| fmod.alone | 12 | 140900758 → 142094650 | 91774159 → 92918355 | 5654824 → 5691414 | 24724758 → 24799168 | 18225279 → 18633000 | 11186535 → 11373262 | 18299052 → 18465303 | 33593312 → 33315004 | 5439 → 5476 | 48 → 49 | 49 → 50 | 1765 → 1768 |
| GeometryDash.alone | 1 | 82765182 → 84440227 | 47678016 → 48574299 | 4244308 → 4268375 | 7152234 → 7161574 | 11333847 → 11831186 | 4737734 → 4823047 | 13789137 → 13981858 | 15496246 → 15769107 | 16372 → 16501 | 27 → 28 | 19 → 19 | 70 → 76 |
| GeometryDash.alone | 12 | 111294150 → 121713191 | 65369815 → 70941732 | 5753983 → 6243422 | 10309128 → 10968807 | 14784228 → 16144433 | 6750348 → 7400630 | 18298947 → 19871932 | 20762825 → 23139615 | 16372 → 16501 | 27 → 28 | 19 → 19 | 70 → 76 |
| GeometryDash.linked | 1 | 125484601 → 131955022 | 78480960 → 82978494 | 6393667 → 6562922 | 10120858 → 10530431 | 19644997 → 21692797 | 8572929 → 9001016 | 22440678 → 23266591 | 23114448 → 24476711 | 16491 → 16644 | 42 → 41 | 17 → 17 | 528 → 527 |
| GeometryDash.linked | 12 | 169129666 → 178873517 | 107335575 → 113852870 | 8977325 → 9320201 | 14365485 → 14895812 | 25794626 → 28876970 | 11798136 → 12339152 | 29892171 → 31013422 | 31165177 → 33154868 | 16491 → 16644 | 42 → 41 | 17 → 17 | 528 → 527 |
| libcocos2d.alone | 1 | 9076890 → 9773057 | 4910234 → 5329685 | 385401 → 414443 | 655871 → 729011 | 1129003 → 1219445 | 520531 → 564091 | 1622624 → 1748396 | 1981880 → 2197693 | 5534 → 5534 | 2 → 2 | 0 → 0 | 2 → 2 |
| libcocos2d.alone | 12 | 11924931 → 12858560 | 6755508 → 7298016 | 525442 → 559491 | 885167 → 968720 | 1455482 → 1564683 | 811568 → 878627 | 2155921 → 2307721 | 2456451 → 2757754 | 5534 → 5534 | 2 → 2 | 0 → 0 | 2 → 2 |
| rust_hard | 1 | 11372014 → 11359642 | 5430254 → 5432191 | 318625 → 317545 | 579087 → 585104 | 2867918 → 2856625 | 265231 → 270022 | 930609 → 930801 | 4542564 → 4529270 | 800 → 800 | 20 → 20 | 1 → 1 | 0 → 0 |
| rust_hard | 12 | 12361758 → 12308500 | 5994611 → 5971646 | 341726 → 340139 | 692760 → 683712 | 3052290 → 3047373 | 312675 → 312864 | 1057116 → 1048859 | 4839729 → 4827632 | 800 → 800 | 20 → 20 | 1 → 1 | 0 → 0 |
| emerald | 1 | 22036022 → 22095379 | 13875608 → 13954495 | 816418 → 818822 | 2603803 → 2602219 | 3505196 → 3543753 | 1812731 → 1820400 | 3573994 → 3601306 | 2712083 → 2702178 | 21840 → 21840 | 12 → 12 | 8 → 8 | 0 → 0 |
| emerald | 12 | 29148202 → 29205293 | 19117115 → 19137799 | 1103634 → 1096709 | 3800221 → 3792888 | 4521541 → 4548198 | 2661465 → 2667568 | 4621344 → 4636004 | 3577060 → 3598751 | 21840 → 21840 | 12 → 12 | 8 → 8 | 0 → 0 |

### 13-build parallel scaling and determinism

Records are decoded lines, not function counts. All **39/39** comparisons to
`jobs 1` were byte-identical across `jobs 4`, `8` and `12`.

| Build | Jobs | Wall s | Peak RSS KiB | Index bytes | Records | Speedup |
| --- | --- | --- | --- | --- | --- | --- |
| sm64-default | 1 | 21.63 | 376584 | 596405 | 2303 | 1.000 |
| sm64-default | 4 | 6.81 | 787504 | 596405 | 2303 | 3.176 |
| sm64-default | 8 | 4.24 | 1061232 | 596405 | 2303 | 5.101 |
| sm64-default | 12 | 3.49 | 1213756 | 596405 | 2303 | 6.198 |
| emerald | 1 | 65.90 | 627912 | 4129098 | 40551 | 1.000 |
| emerald | 4 | 18.42 | 919296 | 4129098 | 40551 | 3.578 |
| emerald | 8 | 10.35 | 1331636 | 4129098 | 40551 | 6.367 |
| emerald | 12 | 7.73 | 1674924 | 4129098 | 40551 | 8.525 |
| cpp_hard | 1 | 0.18 | 38424 | 18605 | 165 | 1.000 |
| cpp_hard | 4 | 0.07 | 42904 | 18605 | 165 | 2.571 |
| cpp_hard | 8 | 0.06 | 53620 | 18605 | 165 | 3.000 |
| cpp_hard | 12 | 0.06 | 59012 | 18605 | 165 | 3.000 |
| rust_hard | 1 | 24.62 | 306124 | 244756 | 734 | 1.000 |
| rust_hard | 4 | 9.54 | 595484 | 244756 | 734 | 2.581 |
| rust_hard | 8 | 7.72 | 882760 | 244756 | 734 | 3.189 |
| rust_hard | 12 | 7.36 | 1337208 | 244756 | 734 | 3.345 |
| zlib1.alone | 1 | 4.93 | 195884 | 205505 | 316 | 1.000 |
| zlib1.alone | 4 | 1.73 | 318756 | 205505 | 316 | 2.850 |
| zlib1.alone | 8 | 1.38 | 494564 | 205505 | 316 | 3.572 |
| zlib1.alone | 12 | 1.35 | 540972 | 205505 | 316 | 3.652 |
| libExtensions.alone | 1 | 1.65 | 82888 | 782869 | 2322 | 1.000 |
| libExtensions.alone | 4 | 0.50 | 126568 | 782869 | 2322 | 3.300 |
| libExtensions.alone | 8 | 0.36 | 155420 | 782869 | 2322 | 4.583 |
| libExtensions.alone | 12 | 0.32 | 187612 | 782869 | 2322 | 5.156 |
| libcocos2d.alone | 1 | 23.41 | 830396 | 10947324 | 11823 | 1.000 |
| libcocos2d.alone | 4 | 7.32 | 1012464 | 10947324 | 11823 | 3.198 |
| libcocos2d.alone | 8 | 4.40 | 1153176 | 10947324 | 11823 | 5.320 |
| libcocos2d.alone | 12 | 3.36 | 1322252 | 10947324 | 11823 | 6.967 |
| sqlite3.alone | 1 | 155.71 | 477968 | 1452703 | 2007 | 1.000 |
| sqlite3.alone | 4 | 44.72 | 1017708 | 1452703 | 2007 | 3.482 |
| sqlite3.alone | 8 | 30.47 | 1600244 | 1452703 | 2007 | 5.110 |
| sqlite3.alone | 12 | 22.77 | 2839828 | 1452703 | 2007 | 6.838 |
| fmod.alone | 1 | 183.16 | 1341436 | 4610974 | 5119 | 1.000 |
| fmod.alone | 4 | 52.64 | 1633004 | 4610974 | 5119 | 3.479 |
| fmod.alone | 8 | 28.28 | 2300696 | 4610974 | 5119 | 6.477 |
| fmod.alone | 12 | 21.31 | 3007704 | 4610974 | 5119 | 8.595 |
| GeometryDash.alone | 1 | 200.22 | 900568 | 5893543 | 17047 | 1.000 |
| GeometryDash.alone | 4 | 59.81 | 1506180 | 5893543 | 17047 | 3.348 |
| GeometryDash.alone | 8 | 33.94 | 2259920 | 5893543 | 17047 | 5.899 |
| GeometryDash.alone | 12 | 26.17 | 2886912 | 5893543 | 17047 | 7.651 |
| libcocos2d.linked | 1 | 23.67 | 835064 | 10998046 | 11824 | 1.000 |
| libcocos2d.linked | 4 | 7.37 | 1049528 | 10998046 | 11824 | 3.212 |
| libcocos2d.linked | 8 | 4.49 | 1226064 | 10998046 | 11824 | 5.272 |
| libcocos2d.linked | 12 | 3.42 | 1395060 | 10998046 | 11824 | 6.921 |
| libExtensions.linked | 1 | 2.52 | 306660 | 1786525 | 2325 | 1.000 |
| libExtensions.linked | 4 | 1.14 | 330980 | 1786525 | 2325 | 2.211 |
| libExtensions.linked | 8 | 0.93 | 337808 | 1786525 | 2325 | 2.710 |
| libExtensions.linked | 12 | 0.87 | 387512 | 1786525 | 2325 | 2.897 |
| GeometryDash.linked | 1 | 270.60 | 1209980 | 6130864 | 17052 | 1.000 |
| GeometryDash.linked | 4 | 82.39 | 1700812 | 6130864 | 17052 | 3.284 |
| GeometryDash.linked | 8 | 45.32 | 2383336 | 6130864 | 17052 | 5.971 |
| GeometryDash.linked | 12 | 34.37 | 3058592 | 6130864 | 17052 | 7.873 |

### Incremental reuse

All **7/7** comparisons were byte-identical; **11/11** profiles reported
`reuse_fallback: false`. Emerald warm reuses the default index and is compared
with the proved cold index.

| Run | Wall s | Peak RSS KiB | Reused SCCs | Reanalyzed SCCs | Reuse fallback |
| --- | --- | --- | --- | --- | --- |
| GeometryDash.linked-cold-j1 | 262.58 | 1350208 | 0 | 15875 | false |
| GeometryDash.linked-cold-j12 | 37.31 | 3220452 | 0 | 15875 | false |
| GeometryDash.linked-warm-j1 | 52.96 | 876764 | 15690 | 185 | false |
| GeometryDash.linked-warm-j12 | 11.52 | 1166516 | 15690 | 185 | false |
| emerald-default-cold | 10.91 | 1582696 | 0 | 15903 | false |
| emerald-proved-cold | 10.91 | 1688444 | 0 | 15903 | false |
| emerald-proved-warm | 10.76 | 1757888 | 9680 | 6223 | false |
| sm64-default-cold-j1 | 22.35 | 377552 | 0 | 2300 | false |
| sm64-default-cold-j12 | 3.53 | 1250740 | 0 | 2300 | false |
| sm64-default-warm-j1 | 4.75 | 183568 | 2300 | 0 | false |
| sm64-default-warm-j12 | 0.85 | 372520 | 2300 | 0 | false |

### QIDX v3 query latency

Cold means a fresh process, not dropped OS caches; warm is the median of 50
requests on a reused session after one warm-up.

| Build | Selector | Cold archive ms | Cold QIDX ms | Warm batch ms | Cache build ms | Cache bytes | Stdout SHA-256 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| libcocos2d.alone | CCNode::update | 466.914 | 32.382 | 1.075 | 577.224 | 29520132 | a4361a5577c893a17c6624777597608cf5aed807b7f4b668011580ad98591c07 |
| sqlite3.alone | sqlite3_open | 73.854 | 5.852 | 0.143 | 117.421 | 11968189 | 007c04bfbdf9947522dd38d32aba22ecc3ee1df285d0564fa0b280e0080fa198 |

### Opt-in runtime packs

Cells show default → pack (delta). Unknown counts are function rows; preserved
and return-register totals count register occurrences across rows. The packs
are declarations, not verification of the linked runtime bytes.

| Metric | GeometryDash.alone | GeometryDash.linked | libcocos2d.alone | rust_hard |
| --- | --- | --- | --- | --- |
| resolved_calls | 139137 → 138954 (-183) | 139137 → 138954 (-183) | 18362 → 18361 (-1) | 2295 → 2284 (-11) |
| closed_indirect | 60846 → 60614 (-232) | 60823 → 60591 (-232) | 2218 → 2201 (-17) | 1620 → 1604 (-16) |
| partial_indirect | 3737 → 3668 (-69) | 3735 → 3666 (-69) | 2150 → 2149 (-1) | 141 → 140 (-1) |
| open_indirect | 30934 → 31001 (67) | 30917 → 30984 (67) | 765 → 765 (0) | 199 → 196 (-3) |
| corroborated_slots | 3704 → 3635 (-69) | 3702 → 3633 (-69) | 2136 → 2135 (-1) | 72 → 72 (0) |
| unknown_call | 15626 → 8164 (-7462) | 15146 → 7669 (-7477) | 3464 → 2637 (-827) | 474 → 415 (-59) |
| unknown_read | 15668 → 8536 (-7132) | 15340 → 8208 (-7132) | 3964 → 3681 (-283) | 545 → 510 (-35) |
| unknown_write | 15673 → 8544 (-7129) | 15317 → 8188 (-7129) | 3722 → 3441 (-281) | 523 → 490 (-33) |
| unresolved_local | 5346 → 5346 (0) | 5346 → 5346 (0) | 1393 → 1393 (0) | 302 → 298 (-4) |
| out_writes | 107 → 207 (100) | 152 → 252 (100) | 2400 → 2441 (41) | 17 → 23 (6) |
| return_origins | 98 → 250 (152) | 124 → 284 (160) | 878 → 1040 (162) | 42 → 48 (6) |
| type_ports | 333481 → 586998 (253517) | 356249 → 607392 (251143) | 89265 → 152988 (63723) | 14373 → 24242 (9869) |
| failures | 7 → 9 (2) | 7 → 9 (2) | 0 → 0 (0) | 0 → 0 (0) |
| returns | 504 → 551 (47) | 1223 → 1280 (57) | 1391 → 1496 (105) | 203 → 230 (27) |
| preserved | 17013 → 17013 (0) | 14281 → 14281 (0) | 5710 → 5710 (0) | 798 → 790 (-8) |
| return_registers | 210077 → 312175 (102098) | 226206 → 329438 (103232) | 59462 → 79702 (20240) | 9136 → 13907 (4771) |
| preserved_functions | 10096 → 10096 (0) | 9045 → 9045 (0) | 2381 → 2381 (0) | 202 → 200 (-2) |

Evidence: `~/.cache/custom_ir-round24-167ec0e621-evidence.tar.gz`, 678 files,
SHA-256 `8266af85198b4af11e26f53fce45ee148ce4372fcff0c81a85df5f76de35e12a`.

## 27. Round 25 — V19, QIDX v4, and core-depth scaling/A-B

Freeze `6c17ae6cb5cb98cfeb5c82f004f47675d0caa9e1`; baseline
`167ec0e621b64ee28e7c82ef3f6da7c397f72d41`. Runs used serial user scopes
with `MemoryMax=28G` and `MemorySwapMax=0`; wall time and peak RSS are
from GNU time. See [REPORT](REPORT.md#round-25-autonomous-deobfuscation-p0-overlay-lossless-pseudocode-and-core-depth--freeze-6c17ae6cb5) for certification.

### 13-build parallel scaling and determinism

39/39 byte-identical comparisons. Records are decoded index lines, not function counts.

| build | jobs | wall_s | rss_kib | index_bytes | records | speedup | status |
| --- | --- | --- | --- | --- | --- | --- | --- |
| sm64-default | 1 | 24.19 | 378840 | 681917 | 2303 | 1.000 | 0 |
| sm64-default | 4 | 7.51 | 833568 | 681917 | 2303 | 3.221 | 0 |
| sm64-default | 8 | 4.74 | 1206876 | 681917 | 2303 | 5.103 | 0 |
| sm64-default | 12 | 3.65 | 1471264 | 681917 | 2303 | 6.627 | 0 |
| emerald | 1 | 66.77 | 640320 | 4256726 | 40551 | 1.000 | 0 |
| emerald | 4 | 19.20 | 942620 | 4256726 | 40551 | 3.478 | 0 |
| emerald | 8 | 10.99 | 1312620 | 4256726 | 40551 | 6.076 | 0 |
| emerald | 12 | 8.05 | 1671108 | 4256726 | 40551 | 8.294 | 0 |
| cpp_hard | 1 | 0.18 | 40280 | 18670 | 174 | 1.000 | 0 |
| cpp_hard | 4 | 0.06 | 46388 | 18670 | 174 | 3.000 | 0 |
| cpp_hard | 8 | 0.06 | 52896 | 18670 | 174 | 3.000 | 0 |
| cpp_hard | 12 | 0.06 | 60788 | 18670 | 174 | 3.000 | 0 |
| rust_hard | 1 | 24.71 | 310556 | 236697 | 734 | 1.000 | 0 |
| rust_hard | 4 | 9.66 | 556188 | 236697 | 734 | 2.558 | 0 |
| rust_hard | 8 | 7.82 | 802120 | 236697 | 734 | 3.160 | 0 |
| rust_hard | 12 | 7.47 | 1062072 | 236697 | 734 | 3.308 | 0 |
| zlib1.alone | 1 | 5.59 | 220760 | 228980 | 316 | 1.000 | 0 |
| zlib1.alone | 4 | 1.96 | 371688 | 228980 | 316 | 2.852 | 0 |
| zlib1.alone | 8 | 1.53 | 562020 | 228980 | 316 | 3.654 | 0 |
| zlib1.alone | 12 | 1.51 | 624896 | 228980 | 316 | 3.702 | 0 |
| libExtensions.alone | 1 | 1.71 | 88596 | 900583 | 2446 | 1.000 | 0 |
| libExtensions.alone | 4 | 0.51 | 135560 | 900583 | 2446 | 3.353 | 0 |
| libExtensions.alone | 8 | 0.36 | 169704 | 900583 | 2446 | 4.750 | 0 |
| libExtensions.alone | 12 | 0.32 | 198480 | 900583 | 2446 | 5.344 | 0 |
| libcocos2d.alone | 1 | 38.95 | 1189192 | 13508964 | 12248 | 1.000 | 0 |
| libcocos2d.alone | 4 | 12.26 | 1465284 | 13508964 | 12248 | 3.177 | 0 |
| libcocos2d.alone | 8 | 7.16 | 1742864 | 13508964 | 12248 | 5.440 | 0 |
| libcocos2d.alone | 12 | 5.43 | 1975788 | 13508964 | 12248 | 7.173 | 0 |
| sqlite3.alone | 1 | 59.62 | 432756 | 1618699 | 2007 | 1.000 | 0 |
| sqlite3.alone | 4 | 21.55 | 908400 | 1618699 | 2007 | 2.767 | 0 |
| sqlite3.alone | 8 | 15.29 | 1973364 | 1618699 | 2007 | 3.899 | 0 |
| sqlite3.alone | 12 | 14.63 | 2509396 | 1618699 | 2007 | 4.075 | 0 |
| fmod.alone | 1 | 206.60 | 1393376 | 4089399 | 5126 | 1.000 | 0 |
| fmod.alone | 4 | 59.56 | 1780184 | 4089399 | 5126 | 3.469 | 0 |
| fmod.alone | 8 | 32.92 | 2449204 | 4089399 | 5126 | 6.276 | 0 |
| fmod.alone | 12 | 24.63 | 3158260 | 4089399 | 5126 | 8.388 | 0 |
| GeometryDash.alone | 1 | 234.96 | 951692 | 5803955 | 21151 | 1.000 | 0 |
| GeometryDash.alone | 4 | 68.67 | 1525232 | 5803955 | 21151 | 3.422 | 0 |
| GeometryDash.alone | 8 | 38.90 | 2250072 | 5803955 | 21151 | 6.040 | 0 |
| GeometryDash.alone | 12 | 29.23 | 2904480 | 5803955 | 21151 | 8.038 | 0 |
| libcocos2d.linked | 1 | 41.93 | 1208936 | 13529930 | 12249 | 1.000 | 0 |
| libcocos2d.linked | 4 | 12.46 | 1431304 | 13529930 | 12249 | 3.365 | 0 |
| libcocos2d.linked | 8 | 7.18 | 1763280 | 13529930 | 12249 | 5.840 | 0 |
| libcocos2d.linked | 12 | 5.43 | 2039284 | 13529930 | 12249 | 7.722 | 0 |
| libExtensions.linked | 1 | 2.87 | 359824 | 1842408 | 2471 | 1.000 | 0 |
| libExtensions.linked | 4 | 1.37 | 360960 | 1842408 | 2471 | 2.095 | 0 |
| libExtensions.linked | 8 | 1.18 | 395028 | 1842408 | 2471 | 2.432 | 0 |
| libExtensions.linked | 12 | 1.10 | 450924 | 1842408 | 2471 | 2.609 | 0 |
| GeometryDash.linked | 1 | 350.91 | 1476244 | 6025370 | 21156 | 1.000 | 0 |
| GeometryDash.linked | 4 | 104.80 | 1958068 | 6025370 | 21156 | 3.348 | 0 |
| GeometryDash.linked | 8 | 58.74 | 2589184 | 6025370 | 21156 | 5.974 | 0 |
| GeometryDash.linked | 12 | 43.38 | 3251344 | 6025370 | 21156 | 8.089 | 0 |

### Incremental reuse

7/7 byte-identical comparisons. All 11 profiles reported `reuse_fallback: false`.

| Run | Wall s | Peak RSS KiB | Reused SCCs | Reanalyzed SCCs | Reuse fallback |
| --- | --- | --- | --- | --- | --- |
| GeometryDash.linked-cold-j1 | 337.58 | 1502656 | 0 | 15888 | false |
| GeometryDash.linked-cold-j12 | 47.27 | 3572440 | 0 | 15888 | false |
| GeometryDash.linked-warm-j1 | 54.7 | 953888 | 15690 | 198 | false |
| GeometryDash.linked-warm-j12 | 12.72 | 1272664 | 15690 | 198 | false |
| emerald-default-cold | 11.02 | 1687704 | 0 | 15903 | false |
| emerald-proved-cold | 10.92 | 1582920 | 0 | 15903 | false |
| emerald-proved-warm | 11.03 | 1757920 | 9680 | 6223 | false |
| sm64-default-cold-j1 | 24.56 | 384028 | 0 | 2300 | false |
| sm64-default-cold-j12 | 3.8 | 1390832 | 0 | 2300 | false |
| sm64-default-warm-j1 | 4.76 | 191196 | 2300 | 0 | false |
| sm64-default-warm-j12 | 0.87 | 362872 | 2300 | 0 | false |

### Paired A/B and index sizes

Peak host PSI some avg10/avg60/avg300 across 28 before/after snapshots: 0.22% / 0.06% / 0.01%. Host scheduling was not reserved.

| build | jobs | baseline_s | freeze_s | speedup | baseline_rss_kib | freeze_rss_kib | baseline_status | freeze_status | R24 index bytes | R25 index bytes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| sqlite3.alone | 1 | 156.20 | 59.40 | 2.630 | 478508 | 419380 | 0 | 0 | 1452703 | 1618699 |
| sqlite3.alone | 12 | 22.79 | 14.13 | 1.613 | 2798956 | 2437296 | 0 | 0 | 1452703 | 1618699 |
| fmod.alone | 1 | 181.48 | 204.92 | 0.886 | 1315700 | 1393348 | 0 | 0 | 4610974 | 4089399 |
| fmod.alone | 12 | 21.37 | 25.12 | 0.851 | 3016676 | 3325988 | 0 | 0 | 4610974 | 4089399 |
| GeometryDash.alone | 1 | 200.35 | 224.05 | 0.894 | 885348 | 953396 | 0 | 0 | 5893543 | 5803955 |
| GeometryDash.alone | 12 | 26.29 | 28.73 | 0.915 | 2944768 | 3017348 | 0 | 0 | 5893543 | 5803955 |
| GeometryDash.linked | 1 | 271.32 | 347.72 | 0.780 | 1204496 | 1477144 | 0 | 0 | 6130864 | 6025370 |
| GeometryDash.linked | 12 | 34.51 | 43.32 | 0.797 | 3050948 | 3335140 | 0 | 0 | 6130864 | 6025370 |
| libcocos2d.alone | 1 | 23.25 | 37.10 | 0.627 | 830360 | 1190612 | 0 | 0 | 10947324 | 13508964 |
| libcocos2d.alone | 12 | 3.35 | 5.33 | 0.629 | 1372808 | 2007588 | 0 | 0 | 10947324 | 13508964 |
| rust_hard | 1 | 24.67 | 24.05 | 1.026 | 312936 | 317076 | 0 | 0 | 244756 | 236697 |
| rust_hard | 12 | 7.33 | 7.33 | 1.000 | 1151532 | 1050432 | 0 | 0 | 244756 | 236697 |
| emerald | 1 | 65.48 | 65.60 | 0.998 | 633884 | 637140 | 0 | 0 | 4129098 | 4256726 |
| emerald | 12 | 7.74 | 7.78 | 0.995 | 1702236 | 1712960 | 0 | 0 | 4129098 | 4256726 |

14/14 Round 25 A/B indexes matched scaling.

| Build | Archived R24 bytes | Replayed R24 bytes | R25 bytes | Delta vs archived R24 |
| --- | --- | --- | --- | --- |
| sm64-default | 596405 | 596405 | 681917 | 85512 |
| emerald | 4129098 | 4129098 | 4256726 | 127628 |
| cpp_hard | 18605 | 18605 | 18670 | 65 |
| rust_hard | 244756 | 244756 | 236697 | -8059 |
| zlib1.alone | 205505 | 205505 | 228980 | 23475 |
| libExtensions.alone | 782869 | 782869 | 900583 | 117714 |
| libcocos2d.alone | 10947324 | 10947324 | 13508964 | 2561640 |
| sqlite3.alone | 1452703 | 1452703 | 1618699 | 165996 |
| fmod.alone | 4610974 | 4610974 | 4089399 | -521575 |
| GeometryDash.alone | 5893543 | 5893543 | 5803955 | -89588 |
| libcocos2d.linked | 10998046 | 10998046 | 13529930 | 2531884 |
| libExtensions.linked | 1786525 | 1786525 | 1842408 | 55883 |
| GeometryDash.linked | 6130864 | 6130864 | 6025370 | -105494 |

Retypd phase timings and counters (accumulated, not wall time):

| build | jobs | version | retypd_us | kernel_solve_us | rule_setup_us | variance_closure_us | affine_projection_us | sketch_record_us | scalar_evidence_us | scheme_projection_us | exact_region_attempts | widened_region_retries | successful_omission_recoveries | inherited_widening_without_retry |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| sqlite3.alone | 1 | old | 124423606 | 95746656 | 2691846 | 15051498 | 63127439 | 2474177 | 5756905 | 13294285 | 2532 | 389 | 100 | 58 |
| sqlite3.alone | 1 | new | 32898837 | 22245268 | 1371810 | 9850915 | 3951436 | 1440908 | 2973321 | 4589718 | 2403 | 23 | 92 | 3 |
| sqlite3.alone | 12 | old | 132661750 | 102404887 | 2611081 | 17347158 | 67251621 | 2584181 | 6175381 | 14224019 | 2532 | 389 | 100 | 58 |
| sqlite3.alone | 12 | new | 37395130 | 25484055 | 1449646 | 11452940 | 4454248 | 1694114 | 3442111 | 5517919 | 2403 | 23 | 92 | 3 |
| fmod.alone | 1 | old | 113519588 | 73502531 | 5154018 | 17121808 | 16077454 | 9157244 | 15091206 | 26956913 | 5476 | 49 | 50 | 1768 |
| fmod.alone | 1 | new | 128472664 | 73792579 | 6985063 | 12498273 | 13819422 | 9751099 | 18249441 | 40669838 | 5368 | 36 | 24 | 1716 |
| fmod.alone | 12 | old | 142802109 | 93134813 | 5779694 | 24790098 | 18662695 | 11336034 | 18469658 | 33846354 | 5476 | 49 | 50 | 1768 |
| fmod.alone | 12 | new | 165887667 | 95255627 | 7979837 | 18585733 | 16569726 | 13209950 | 22606064 | 52927160 | 5368 | 36 | 24 | 1716 |
| GeometryDash.alone | 1 | old | 85230086 | 48872719 | 4324649 | 7215339 | 11859271 | 4852845 | 14003914 | 16107779 | 16501 | 28 | 19 | 76 |
| GeometryDash.alone | 1 | new | 103148151 | 57268464 | 5035626 | 8576323 | 13444142 | 6016020 | 16322683 | 24782743 | 16514 | 34 | 12 | 74 |
| GeometryDash.alone | 12 | old | 114745915 | 67141308 | 5900615 | 10379416 | 15469251 | 6923409 | 18681076 | 21516783 | 16501 | 28 | 19 | 76 |
| GeometryDash.alone | 12 | new | 139884403 | 78787338 | 7198540 | 12088073 | 17400816 | 8530263 | 21900259 | 33554712 | 16514 | 34 | 12 | 74 |
| GeometryDash.linked | 1 | old | 133145501 | 83762221 | 6643919 | 10560837 | 21843380 | 9093411 | 23469208 | 24638625 | 16644 | 41 | 17 | 527 |
| GeometryDash.linked | 1 | new | 186155806 | 112835590 | 9845483 | 14324082 | 25864428 | 13553645 | 31823804 | 44217125 | 16657 | 45 | 18 | 483 |
| GeometryDash.linked | 12 | old | 179379396 | 113947061 | 9279931 | 14877989 | 28843314 | 12306155 | 31102035 | 33409030 | 16644 | 41 | 17 | 527 |
| GeometryDash.linked | 12 | new | 251069384 | 152376141 | 13973801 | 20693401 | 33221099 | 17899105 | 41897071 | 60716028 | 16657 | 45 | 18 | 483 |
| libcocos2d.alone | 1 | old | 9768002 | 5316665 | 414451 | 724622 | 1219500 | 561031 | 1738741 | 2206903 | 5534 | 2 | 0 | 2 |
| libcocos2d.alone | 1 | new | 19415490 | 10299646 | 939890 | 1401864 | 1874866 | 1244573 | 3318951 | 6073516 | 5534 | 2 | 0 | 2 |
| libcocos2d.alone | 12 | old | 12943567 | 7338129 | 570391 | 957924 | 1578691 | 881762 | 2316234 | 2801867 | 5534 | 2 | 0 | 2 |
| libcocos2d.alone | 12 | new | 27204760 | 15064132 | 1384229 | 2020471 | 2461271 | 2116853 | 4551045 | 8148885 | 5534 | 2 | 0 | 2 |
| rust_hard | 1 | old | 11428744 | 5471694 | 319788 | 581863 | 2890601 | 267830 | 934235 | 4558070 | 800 | 20 | 1 | 0 |
| rust_hard | 1 | new | 10988840 | 5202965 | 296087 | 552587 | 2800146 | 245280 | 861708 | 4398614 | 782 | 20 | 1 | 0 |
| rust_hard | 12 | old | 12436588 | 6049771 | 354919 | 690189 | 3073497 | 318207 | 1057987 | 4852229 | 800 | 20 | 1 | 0 |
| rust_hard | 12 | new | 11913060 | 5746937 | 319556 | 650211 | 3005591 | 285807 | 977332 | 4657610 | 782 | 20 | 1 | 0 |
| emerald | 1 | old | 21931524 | 13814427 | 816904 | 2582303 | 3509990 | 1802549 | 3549352 | 2692272 | 21840 | 12 | 8 | 0 |
| emerald | 1 | new | 21991289 | 13739484 | 806969 | 2571601 | 3475605 | 1805052 | 3529664 | 2712492 | 21840 | 12 | 8 | 0 |
| emerald | 12 | old | 29229608 | 19195050 | 1115419 | 3785800 | 4585560 | 2654325 | 4639655 | 3516801 | 21840 | 12 | 8 | 0 |
| emerald | 12 | new | 29498651 | 19249688 | 1111110 | 3872836 | 4506193 | 2682854 | 4625038 | 3619049 | 21840 | 12 | 8 | 0 |

### QIDX v4 query latency

Cold = fresh process (OS caches not dropped), median of five runs. Warm = median of 50 requests after one warm-up; CLI output compared byte-for-byte.

| build | selector | cold_archive_ms | cold_qidx_ms | warm_batch_ms | qidx_build_ms | qidx_bytes | stdout_sha256 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| libcocos2d.alone | CCNode::update | 622.712 | 39.404 | 1.092 | 731.371 | 25185623 | fd6c432724957e0e5673b68a0dbcc561da348761496f718188fff4dd7b5e4ea7 |
| sqlite3.alone | sqlite3_open | 83.436 | 6.229 | 0.152 | 130.358 | 12522058 | 9c8928d950bb062e41c28181ed0290bed93ea3012dbb72874aca60c47868f1b5 |
| GeometryDash.linked | 0x140046310 | 240.153 | 24.638 | 0.091 | 575.376 | 73730976 | bb7d9065e72e04eaddf1551c54e25767f629b1c1ddae0927302fd2f98f0bd14b |

## 28. Round 26 live index and pseudocode measurements

Freeze `3c8635b355821d5b482fae4c7eb54234eb6f568a`; release SHA-256
`848a8764f0dc3eb5656985c55fcd6026e5e1d78aa17ab67e7cc5843df89bf6ec`.
Serial runs used a user scope with `MemoryMax=24G`, `MemorySwapMax=0`.
Index wall time and peak RSS are from GNU `time`; cold means a fresh build
without reuse, not a drop of the OS file cache.

| Index build | Wall s | Peak RSS KiB | Bytes |
|---|---:|---:|---:|
| `libcocos2d.dll` j12 cold | 2.84 | 861,312 | 1,906,195 |
| `sqlite3.dll` j12 cold, reusable | 15.60 | 2,376,932 | 2,776,296 |
| `sqlite3.dll` j1 cold, reusable | 58.58 | 458,552 | 2,776,296 |
| `sqlite3.dll` j12 warm from j12 cold | 1.10 | 442,488 | 2,776,296 |

SQLite archive SHA-256 (all three):
`28826152b0bdf62fbe5be601663d7cc18e06ed11bd588d3ed4632505df30eeb6`.
The warm build had `reuse_fallback: false`, 1,466 reused SCCs and zero
reanalyzed. SQLite scored 91 closed / 886 partial / 1,599 open indirect
sites. `libcocos2d.dll` scored 2,401 out-writes (Round 25: 1,735), and
`CCNode::setPosition` kept three targets at its one computed site.
The [certification report](REPORT.md#round-26-freeze-and-live-certification)
records the SQLite `xSleep` miss, writable-slot probe, Emerald returns,
and xref checks.

### Single-function CLI vs Kuna `gd-01eb2056`

Cells are stdout lines / bytes / wall seconds. One fresh process per cell.
The CLI uses `--root-only --index … --format pseudo`, adding `--pseudo-strict`
for the strict column; the timing includes opening the matched snapshot.
Kuna runs `decompile` by address on the same DLL. These are output sizes
and end-to-end times, not an equivalence or output-quality judgment.

| Target | CLI pseudo | CLI strict | Kuna |
|---|---:|---:|---:|
| `CCNode::update` `0x1800055d0` | 105 / 5,637 / 0.089894 | 253 / 12,179 / 0.088406 | 16 / 513 / 0.841563 |
| `sqlite3_bind_double` `0x18001d0b0` | 109 / 5,671 / 0.127899 | 256 / 10,934 / 0.126827 | 17 / 421 / 0.488753 |
| `sqlite3_sleep` `0x1800026e0` | 161 / 8,105 / 0.129542 | 377 / 17,446 / 0.127309 | 32 / 609 / 0.488084 |

MCP `decompile_pseudo` matched the CLI byte-for-byte for `CCNode::update`:
105 lines / 5,637 bytes in default mode; 253 lines / 12,179 bytes in strict
mode. `PushConstOp::exec` was skipped because no prebuilt `rust_hard` was
available in the checked paths.

## 29. Round 27 — scaling, determinism, reuse, paired A/B, and Kuna re-benchmark

Final Rust freeze `980ea1cfdd92221491618e2228c511c891ab752f` (release SHA-256
`70324e78e80b934c769d61066d22374382784994e62ebe132cfaa5d2ed76777f`); 52-build
scaling, incremental reuse, and paired A/B sweeps ran on
`aba5da63786ec523eee309ada148f52fee6364ac` (baseline R26 `3c8635b355`, SHA-256
`848a8764f0dc3eb5656985c55fcd6026e5e1d78aa17ab67e7cc5843df89bf6ec`), and
`980ea1cfdd` touched only `crates/ir-report/` (verified byte-identical on a
fresh `cpp_hard` j1 spot-check). Serial processes under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`, GNU `time -v`.
Archive: `~/.cache/custom_ir-round27-980ea1cfdd-evidence.tar.gz` (28,387,888 B,
SHA-256 `262cf71395006d5361351f687152fc4e6b2898c528772a57ce491efc21d7b4b3`,
931/931 manifest payloads verified, 4 approved non-PE `j1` indexes).

### Scaling and archive determinism (52 builds, 39/39 `cmp` byte-identical)

| Build | Jobs | Wall s | Peak RSS KiB | Index bytes | Functions | Speedup vs j1 |
|---|---:|---:|---:|---:|---:|---:|
| `sm64-default` | 1 | 23.66 | 378,432 | 681,972 | 2,301 | 1.000× |
| `sm64-default` | 4 | 7.34 | 857,576 | 681,972 | 2,301 | 3.223× |
| `sm64-default` | 8 | 4.74 | 1,247,488 | 681,972 | 2,301 | 4.992× |
| `sm64-default` | 12 | 3.62 | 1,438,584 | 681,972 | 2,301 | 6.536× |
| `emerald` | 1 | 65.24 | 641,944 | 4,256,980 | 15,913 | 1.000× |
| `emerald` | 4 | 18.46 | 908,476 | 4,256,980 | 15,913 | 3.534× |
| `emerald` | 8 | 10.48 | 1,326,132 | 4,256,980 | 15,913 | 6.225× |
| `emerald` | 12 | 7.68 | 1,602,248 | 4,256,980 | 15,913 | 8.495× |
| `cpp_hard` | 1 | 0.17 | 40,868 | 18,699 | 103 | 1.000× |
| `cpp_hard` | 4 | 0.06 | 46,204 | 18,699 | 103 | 2.833× |
| `cpp_hard` | 8 | 0.05 | 53,276 | 18,699 | 103 | 3.400× |
| `cpp_hard` | 12 | 0.06 | 59,984 | 18,699 | 103 | 2.833× |
| `rust_hard` | 1 | 24.07 | 307,280 | 236,838 | 621 | 1.000× |
| `rust_hard` | 4 | 9.53 | 607,900 | 236,838 | 621 | 2.526× |
| `rust_hard` | 8 | 7.66 | 719,336 | 236,838 | 621 | 3.142× |
| `rust_hard` | 12 | 7.33 | 1,234,908 | 236,838 | 621 | 3.284× |
| `zlib1.alone` | 1 | 5.05 | 201,212 | 205,272 | 185 | 1.000× |
| `zlib1.alone` | 4 | 1.76 | 321,452 | 205,272 | 185 | 2.869× |
| `zlib1.alone` | 8 | 1.40 | 498,428 | 205,272 | 185 | 3.607× |
| `zlib1.alone` | 12 | 1.36 | 596,796 | 205,272 | 185 | 3.713× |
| `libExtensions.alone` | 1 | 1.67 | 85,100 | 790,858 | 976 | 1.000× |
| `libExtensions.alone` | 4 | 0.51 | 127,548 | 790,858 | 976 | 3.275× |
| `libExtensions.alone` | 8 | 0.37 | 164,948 | 790,858 | 976 | 4.514× |
| `libExtensions.alone` | 12 | 0.31 | 196,148 | 790,858 | 976 | 5.387× |
| `libcocos2d.alone` | 1 | 24.29 | 851,224 | 10,779,923 | 5,360 | 1.000× |
| `libcocos2d.alone` | 4 | 7.61 | 1,053,900 | 10,779,923 | 5,360 | 3.192× |
| `libcocos2d.alone` | 8 | 4.66 | 1,257,660 | 10,779,923 | 5,360 | 5.212× |
| `libcocos2d.alone` | 12 | 3.55 | 1,388,092 | 10,779,923 | 5,360 | 6.842× |
| `sqlite3.alone` | 1 | 55.68 | 423,340 | 1,730,906 | 1,611 | 1.000× |
| `sqlite3.alone` | 4 | 19.95 | 940,336 | 1,730,906 | 1,611 | 2.791× |
| `sqlite3.alone` | 8 | 14.74 | 1,956,352 | 1,730,906 | 1,611 | 3.777× |
| `sqlite3.alone` | 12 | 13.59 | 2,481,060 | 1,730,906 | 1,611 | 4.097× |
| `fmod.alone` | 1 | 182.81 | 1,323,952 | 4,650,190 | 3,873 | 1.000× |
| `fmod.alone` | 4 | 52.50 | 1,672,952 | 4,650,190 | 3,873 | 3.482× |
| `fmod.alone` | 8 | 29.44 | 2,370,564 | 4,650,190 | 3,873 | 6.210× |
| `fmod.alone` | 12 | 21.56 | 2,960,344 | 4,650,190 | 3,873 | 8.479× |
| `GeometryDash.alone` | 1 | 205.16 | 941,284 | 5,773,742 | 15,911 | 1.000× |
| `GeometryDash.alone` | 4 | 61.58 | 1,503,052 | 5,773,742 | 15,911 | 3.332× |
| `GeometryDash.alone` | 8 | 35.95 | 2,387,364 | 5,773,742 | 15,911 | 5.707× |
| `GeometryDash.alone` | 12 | 26.98 | 2,952,108 | 5,773,742 | 15,911 | 7.604× |
| `libcocos2d.linked` | 1 | 24.55 | 858,104 | 10,843,642 | 5,360 | 1.000× |
| `libcocos2d.linked` | 4 | 7.67 | 1,058,216 | 10,843,642 | 5,360 | 3.201× |
| `libcocos2d.linked` | 8 | 4.70 | 1,308,876 | 10,843,642 | 5,360 | 5.223× |
| `libcocos2d.linked` | 12 | 3.56 | 1,443,844 | 10,843,642 | 5,360 | 6.896× |
| `libExtensions.linked` | 1 | 2.63 | 316,824 | 1,801,072 | 998 | 1.000× |
| `libExtensions.linked` | 4 | 1.18 | 326,296 | 1,801,072 | 998 | 2.229× |
| `libExtensions.linked` | 8 | 0.99 | 355,976 | 1,801,072 | 998 | 2.657× |
| `libExtensions.linked` | 12 | 0.93 | 400,076 | 1,801,072 | 998 | 2.828× |
| `GeometryDash.linked` | 1 | 277.29 | 1,146,648 | 5,983,255 | 15,911 | 1.000× |
| `GeometryDash.linked` | 4 | 85.19 | 1,787,892 | 5,983,255 | 15,911 | 3.255× |
| `GeometryDash.linked` | 8 | 47.77 | 2,447,268 | 5,983,255 | 15,911 | 5.805× |
| `GeometryDash.linked` | 12 | 35.53 | 3,054,204 | 5,983,255 | 15,911 | 7.804× |

### Incremental reuse (9/9 `cmp` byte-identical, 15/15 `reuse_fallback: false`)

| Run | Wall s | Peak RSS KiB | Reused SCCs | Reanalyzed SCCs | Reuse fallback |
|---|---:|---:|---:|---:|---|
| `GeometryDash.linked-cold-j1` | 268.51 | 1,270,328 | 0 | 15,888 | false |
| `GeometryDash.linked-cold-j12` | 38.77 | 3,206,928 | 0 | 15,888 | false |
| `GeometryDash.linked-warm-j1` | 52.87 | 976,372 | 15,690 | 198 | false |
| `GeometryDash.linked-warm-j12` | 12.95 | 1,233,000 | 15,690 | 198 | false |
| `emerald-default-cold` | 11.63 | 1,724,604 | 0 | 15,903 | false |
| `emerald-proved-cold` | 11.13 | 1,561,524 | 0 | 15,903 | false |
| `emerald-proved-warm` | 11.05 | 1,822,508 | 9,680 | 6,223 | false |
| `emerald-guarded-cold` | 10.91 | 1,584,536 | 0 | 15,903 | false |
| `emerald-guarded-warm` | 11.35 | 1,828,356 | 0 | 15,903 | false |
| `sm64-default-cold-j1` | 23.79 | 381,464 | 0 | 2,300 | false |
| `sm64-default-cold-j12` | 3.78 | 1,398,060 | 0 | 2,300 | false |
| `sm64-default-warm-j1` | 4.69 | 192,152 | 2,300 | 0 | false |
| `sm64-default-warm-j12` | 0.86 | 393,168 | 2,300 | 0 | false |
| `sqlite3.alone-cold-j12` | 13.68 | 2,648,008 | 0 | 1,466 | false |
| `sqlite3.alone-warm-j12` | 1.23 | 465,900 | 1,466 | 0 | false |

### Paired uncontended A/B vs Round 26 (`3c8635b` vs `aba5da6378`)

14/14 freeze indexes matched scaling. Peak CPU PSI some (10/60/300 s) across 42 snapshots: `0.00% / 0.03% / 0.01%`.

| Build | Jobs | R26 s | R27 s | R26/R27 | R26 RSS KiB | R27 RSS KiB | R26 bytes | R27 bytes | Scorecard indirect delta |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `sqlite3.alone` | 1 | 55.78 | 55.74 | 1.001× | 445,180 | 433,064 | 1,731,092 | 1,730,906 | +1 partial, -1 open (+1 corroborated slot) |
| `sqlite3.alone` | 12 | 13.31 | 13.42 | 0.992× | 2,388,172 | 2,556,708 | 1,731,092 | 1,730,906 | +1 partial, -1 open (+1 corroborated slot) |
| `fmod.alone` | 1 | 179.32 | 180.19 | 0.995× | 1,330,484 | 1,326,512 | 4,649,976 | 4,650,190 | +1 partial, -1 open (+2 corroborated slots) |
| `fmod.alone` | 12 | 21.43 | 21.41 | 1.001× | 3,068,972 | 3,127,348 | 4,649,976 | 4,650,190 | +1 partial, -1 open (+2 corroborated slots) |
| `GeometryDash.alone` | 1 | 199.55 | 207.81 | 0.960× | 895,432 | 939,624 | 5,772,005 | 5,773,742 | +12 partial, -12 open (+12 corroborated slots) |
| `GeometryDash.alone` | 12 | 26.25 | 26.90 | 0.976× | 2,961,428 | 2,997,164 | 5,772,005 | 5,773,742 | +12 partial, -12 open (+12 corroborated slots) |
| `GeometryDash.linked` | 1 | 271.17 | 277.94 | 0.976× | 1,198,628 | 1,138,364 | 5,982,127 | 5,983,255 | +12 partial, -12 open (+12 corroborated slots) |
| `GeometryDash.linked` | 12 | 34.81 | 35.64 | 0.977× | 3,212,536 | 3,162,384 | 5,982,127 | 5,983,255 | +12 partial, -12 open (+12 corroborated slots) |
| `libcocos2d.alone` | 1 | 24.03 | 24.26 | 0.991× | 850,672 | 851,808 | 10,778,377 | 10,779,923 | 0 delta |
| `libcocos2d.alone` | 12 | 3.52 | 3.60 | 0.978× | 1,418,056 | 1,392,048 | 10,778,377 | 10,779,923 | 0 delta |
| `rust_hard` | 1 | 24.13 | 24.64 | 0.979× | 307,960 | 310,404 | 236,886 | 236,838 | 0 delta |
| `rust_hard` | 12 | 7.72 | 7.57 | 1.020× | 1,056,532 | 1,028,472 | 236,886 | 236,838 | 0 delta |
| `emerald` | 1 | 66.12 | 65.37 | 1.011× | 643,276 | 637,696 | 4,257,132 | 4,256,980 | 0 delta |
| `emerald` | 12 | 7.84 | 7.72 | 1.016× | 1,603,936 | 1,611,448 | 4,257,132 | 4,256,980 | 0 delta |

### Single-function CLI/MCP vs Kuna `gd-01eb2056` (`980ea1cfdd`)

Cells are `lines / bytes / wall s`. MCP `decompile_pseudo` matched CLI byte-for-byte on `CCNode::update` in all three modes (`3,719 B` default/SMT, `12,179 B` strict).

| Target | R26 pseudo | **R27 pseudo** | R27 `--smt-prune` | R27 `--pseudo-strict` | Kuna `gd-01eb2056` |
|---|---:|---:|---:|---:|---:|
| `CCNode::update` (`0x1800055d0`) | 105 / 5,637 / 0.48 | **41 / 3,719 / 0.47** | 41 / 3,719 / 0.45 | 253 / 12,179 / 0.46 | 16 / 513 / 0.85 |
| `sqlite3_bind_double` (`0x18001d0b0`) | 109 / 5,671 / 0.11 | **43 / 3,289 / 0.11** | 43 / 3,289 / 0.12 | 256 / 10,934 / 0.12 | 17 / 421 / 0.47 |
| `sqlite3_sleep` (`0x1800026e0`) | 161 / 8,105 / 0.11 | **76 / 5,124 / 0.12** | 76 / 5,124 / 0.12 | 377 / 17,598 / 0.11 | 32 / 609 / 0.49 |
| `PushConstOp::exec` (`rust_hard.elf`) | 104 / 5,625 / 0.03 | **62 / 4,232 / 0.02** | 62 / 4,232 / 0.02 | 201 / 9,481 / 0.02 | 38 / 1,451 / 0.14 |

## 30. Round 28 — scaling, determinism, reuse, paired A/B, and Kuna re-benchmark

Freeze `b9ba70c513ba9c612d592c2de0eb78ae6b6379a2` (release SHA-256
`28df65081128530a4672d2bbe94409e779ad0aec918895239a78983731555741`);
the scaling, reuse, and paired A/B sweeps ran on
`2bf4359dda4abe322318f696aa99c3996dd519c5` against R27 baseline
`980ea1cfdd`. The R28 evidence archive and certification are recorded in
[REPORT](REPORT.md#round-28-freeze-and-live-certification).

### Scaling and archive determinism (39/39 `cmp` byte-identical)

13 targets × j1/j4/j8/j12 = 52 builds; 39 comparisons passed. Peak startup
CPU PSI was 0.00%.

| Target | Jobs | Wall s | Peak RSS KiB | Index bytes | Speedup |
|---|---:|---:|---:|---:|---:|
| `GeometryDash.alone` | 1 | 212.75 | 942,540 | 5,765,640 | 1.000× |
|  | 4 | 62.85 | 1,558,148 | 5,765,640 | 3.385× |
|  | 8 | 36.50 | 2,406,584 | 5,765,640 | 5.829× |
|  | 12 | 28.17 | 3,051,092 | 5,765,640 | 7.552× |
| `GeometryDash.linked` | 1 | 291.06 | 1,137,036 | 5,974,924 | 1.000× |
|  | 4 | 85.74 | 1,785,672 | 5,974,924 | 3.395× |
|  | 8 | 48.89 | 2,501,024 | 5,974,924 | 5.953× |
|  | 12 | 36.14 | 3,166,476 | 5,974,924 | 8.054× |
| `cpp_hard` | 1 | 0.17 | 40,880 | 18,705 | 1.000× |
|  | 4 | 0.07 | 45,128 | 18,705 | 2.429× |
|  | 8 | 0.07 | 54,480 | 18,705 | 2.429× |
|  | 12 | 0.07 | 61,212 | 18,705 | 2.429× |
| `emerald` | 1 | 66.03 | 638,544 | 4,245,685 | 1.000× |
|  | 4 | 18.59 | 903,372 | 4,245,685 | 3.552× |
|  | 8 | 10.50 | 1,316,948 | 4,245,685 | 6.289× |
|  | 12 | 7.80 | 1,635,496 | 4,245,685 | 8.465× |
| `fmod.alone` | 1 | 187.22 | 1,328,708 | 4,649,163 | 1.000× |
|  | 4 | 52.97 | 1,588,112 | 4,649,163 | 3.534× |
|  | 8 | 29.34 | 2,322,480 | 4,649,163 | 6.381× |
|  | 12 | 21.59 | 3,141,504 | 4,649,163 | 8.672× |
| `libExtensions.alone` | 1 | 1.71 | 84,920 | 790,887 | 1.000× |
|  | 4 | 0.52 | 132,752 | 790,887 | 3.288× |
|  | 8 | 0.37 | 163,068 | 790,887 | 4.622× |
|  | 12 | 0.31 | 194,708 | 790,887 | 5.516× |
| `libExtensions.linked` | 1 | 2.68 | 322,304 | 1,800,994 | 1.000× |
|  | 4 | 1.20 | 330,512 | 1,800,994 | 2.233× |
|  | 8 | 1.01 | 353,040 | 1,800,994 | 2.653× |
|  | 12 | 0.94 | 413,796 | 1,800,994 | 2.851× |
| `libcocos2d.alone` | 1 | 24.78 | 851,820 | 10,780,536 | 1.000× |
|  | 4 | 7.67 | 1,042,040 | 10,780,536 | 3.231× |
|  | 8 | 4.72 | 1,247,692 | 10,780,536 | 5.250× |
|  | 12 | 3.63 | 1,423,924 | 10,780,536 | 6.826× |
| `libcocos2d.linked` | 1 | 26.22 | 857,244 | 10,843,829 | 1.000× |
|  | 4 | 7.93 | 1,100,836 | 10,843,829 | 3.306× |
|  | 8 | 4.79 | 1,304,452 | 10,843,829 | 5.474× |
|  | 12 | 3.73 | 1,441,348 | 10,843,829 | 7.029× |
| `rust_hard` | 1 | 24.17 | 309,000 | 239,897 | 1.000× |
|  | 4 | 9.58 | 582,464 | 239,897 | 2.523× |
|  | 8 | 7.87 | 777,484 | 239,897 | 3.071× |
|  | 12 | 7.41 | 995,524 | 239,897 | 3.262× |
| `sm64-default` | 1 | 23.86 | 378,188 | 682,112 | 1.000× |
|  | 4 | 7.42 | 836,788 | 682,112 | 3.216× |
|  | 8 | 4.71 | 1,128,548 | 682,112 | 5.066× |
|  | 12 | 3.65 | 1,405,844 | 682,112 | 6.537× |
| `sqlite3.alone` | 1 | 56.29 | 423,668 | 1,728,960 | 1.000× |
|  | 4 | 20.33 | 927,300 | 1,728,960 | 2.769× |
|  | 8 | 14.93 | 1,933,192 | 1,728,960 | 3.770× |
|  | 12 | 13.69 | 2,457,796 | 1,728,960 | 4.112× |
| `zlib1.alone` | 1 | 5.07 | 201,524 | 205,229 | 1.000× |
|  | 4 | 1.77 | 315,840 | 205,229 | 2.864× |
|  | 8 | 1.43 | 503,512 | 205,229 | 3.545× |
|  | 12 | 1.37 | 618,104 | 205,229 | 3.701× |

### Incremental reuse (8 targets; byte-identical; no fallback)

Every listed run reported `reuse_fallback: false`.

| Target | Run | Wall s | Peak RSS KiB | Reused SCCs | Reanalyzed SCCs |
|---|---|---:|---:|---:|---:|
| `GeometryDash.linked` | cold | 39.64 | 3,273,200 | 0 | 15,888 |
|  | warm | 11.97 | 1,163,932 | 15,690 | 198 |
| `cpp_hard` | cold | 0.08 | 59,320 | 0 | 103 |
|  | warm | 0.04 | 43,740 | 103 | 0 |
| `emerald` | cold | 11.11 | 1,617,524 | 0 | 15,903 |
|  | warm | 2.88 | 690,736 | 15,903 | 0 |
| `libcocos2d.alone` | cold | 4.23 | 1,547,696 | 0 | 5,352 |
|  | warm | 2.66 | 878,152 | 5,351 | 1 |
| `rust_hard` | cold | 7.45 | 1,002,972 | 0 | 577 |
|  | cross-job | 7.52 | 1,343,768 | 0 | 577 |
|  | R27 cold | 7.47 | 1,018,292 | 0 | 577 |
|  | warm | 0.85 | 342,960 | 577 | 0 |
| `sm64-default` | cold | 3.77 | 1,431,232 | 0 | 2,300 |
|  | warm | 0.87 | 399,896 | 2,300 | 0 |
| `sqlite3.alone` | cold | 14.08 | 2,684,432 | 0 | 1,466 |
|  | warm | 1.27 | 633,264 | 1,466 | 0 |

### Paired A/B vs R27 (12 jobs)

| Target | R27 s | R28 s | R27/R28 | R27 RSS KiB | R28 RSS KiB | Functions | R27→R28 scorecard delta | Peak CPU PSI |
|---|---:|---:|---:|---:|---:|---:|---|---:|
| `GeometryDash.linked` | 36.39 | 36.74 | 0.990× | 3,112,016 | 3,101,948 | 15,911 | partial indirect −5, open indirect +5, corroborated slots −5 | 0.00% |
| `cpp_hard` | 0.08 | 0.07 | 1.143× | 59,296 | 61,488 | 103 | unchanged | 0.00% |
| `emerald` | 7.98 | 7.92 | 1.008× | 1,683,196 | 1,699,364 | 15,913 | partial indirect +1, open indirect −1 | 0.00% |
| `libcocos2d.alone` | 3.65 | 3.63 | 1.006× | 1,403,768 | 1,354,412 | 5,360 | partial indirect +3, open indirect −3, corroborated slots +3 | 0.11% |
| `rust_hard` | 7.49 | 7.46 | 1.004× | 1,022,360 | 971,096 | 621 | partial indirect +14, open indirect −14, corroborated slots +14 | 0.00% |
| `sm64-default` | — | 3.76 | — | — | 1,435,712 | 2,301 | R28 only | 0.00% |
| `sqlite3.alone` | 13.96 | 13.86 | 1.007× | 2,468,716 | 2,501,540 | 1,611 | partial indirect +3, open indirect −3, corroborated slots +1 | 0.04% |

Maximum startup CPU PSI across paired runs: 0.11%.

## 31. Round 29 Certification, Scaling, Reuse, A/B, and Kuna Comparison

Freeze `7562e4753b26233f866ba8d30eaf57e50ea16d10` on `master`.
Release SHA-256: `3f4c9b8914db49bd2149aa8714196212353c787f73a460a3b588c334b83eae51`. See [REPORT](REPORT.md#round-29-freeze-and-live-certification) for the implementation and strict comparison limits.

### Certification gates (18/18 core commands passed)

| Gate | Exit | Passed | Failed | Ignored | Wall s | RSS KiB |
| --- | --- | --- | --- | --- | --- | --- |
| build | 0 | — | — | — | 88.75 | 2341152 |
| clippy | 0 | — | — | — | 3.57 | 721188 |
| workspace | 0 | 2067 | 0 | 34 | 154.70 | 2547872 |
| lean | 0 | 17 | 0 | 0 | 25.38 | 8248416 |
| native | 0 | 1 | 0 | 0 | 9.29 | 242964 |
| fuzz | 0 | 44 | 0 | 2 | 75.49 | 983188 |
| 08-codeptr-0x1 | 0 | 75 | 0 | 0 | 11.29 | 1457868 |
| 08-codeptr-0x5eed2121 | 0 | 75 | 0 | 0 | 0.89 | 48520 |
| 08-codeptr-0xdee95eed | 0 | 75 | 0 | 0 | 0.30 | 47888 |
| 08-slot-join-0x1 | 0 | 1 | 0 | 0 | 0.86 | 48548 |
| 08-slot-join-0x5eed2121 | 0 | 1 | 0 | 0 | 0.84 | 46872 |
| 08-slot-join-0xdee95eed | 0 | 1 | 0 | 0 | 0.27 | 48684 |
| 09-contracts-runtime | 0 | 3 | 0 | 0 | 0.10 | 22744 |
| 09-emerald-receipt | 0 | 3 | 0 | 0 | 20.29 | 603224 |
| 09-link | 0 | 11 | 0 | 0 | 0.24 | 68280 |
| 09-mcp | 0 | 37 | 0 | 0 | 0.65 | 71092 |
| 09-trace-adapters | 0 | 5 | 0 | 0 | 0.28 | 65016 |
| 09-x86-benchmarks | 0 | 3 | 0 | 0 | 2.93 | 134756 |

Clippy: 4 Cargo dependency-manifest warnings; no Rust/Clippy diagnostics (see gate log).
- `native`: `native x86 seed=0xa6c8d331921e6f05, stubs=3742, native cases=248200, matched model runs=239344, subnormal inputs compared=33714, FpSubnormal=0, legacy subnormal guard=0, FpRoundingMode=0, unsupported=11376, mismatches=0`
- `fuzz`: `killed 13/13`

Hygiene: 0 added `unsafe` tokens outside `crates/ir-cranelift/`; 0 tracked Lean proof escape tokens; reviewed target literal matches confined to integration tests. Schema V19 and QIDX v4 magic unchanged; no Cargo manifest/lock diff and clean `../sat_solver`.

Extended slot-join cases: `0xdee95eed` × 4,096; `0x1` and `0x5eed2121` × 16,384 each. The slot-join test asserts all four planted mutants are killed for each seed.

The codeptr Cargo filters were run under all three environments; the deterministic codeptr tests do not consume those variables, apart from the slot-join oracle when included by the filter.

### 13-target scaling (j1/j4/j8/j12)

39/39 index comparisons byte-identical. Peak startup CPU PSI `some avg10`: 0.23%.

| Target | Jobs | Exit | Wall s | RSS KiB | Index bytes | Speedup | CPU PSI % |
| --- | --- | --- | --- | --- | --- | --- | --- |
| zlib1.alone | 1 | 0 | 5.20 | 201568 | 205239 | 1.000× | 0.23 |
| sqlite3.alone | 1 | 0 | 58.05 | 424332 | 1731447 | 1.000× | 0.12 |
| fmod.alone | 1 | 0 | 190.52 | 1328688 | 4652788 | 1.000× | 0.00 |
| libcocos2d.alone | 1 | 0 | 25.41 | 850900 | 10789325 | 1.000× | 0.00 |
| libcocos2d.linked | 1 | 0 | 25.37 | 856732 | 10850116 | 1.000× | 0.00 |
| libExtensions.alone | 1 | 0 | 1.72 | 84932 | 791905 | 1.000× | 0.00 |
| libExtensions.linked | 1 | 0 | 2.66 | 321552 | 1801826 | 1.000× | 0.00 |
| GeometryDash.alone | 1 | 0 | 212.75 | 944044 | 5858931 | 1.000× | 0.00 |
| GeometryDash.linked | 1 | 0 | 289.06 | 1159032 | 6067347 | 1.000× | 0.00 |
| cpp_hard | 1 | 0 | 0.16 | 41092 | 18858 | 1.000× | 0.00 |
| rust_hard | 1 | 0 | 24.68 | 317828 | 241232 | 1.000× | 0.00 |
| emerald | 1 | 0 | 67.77 | 641104 | 4243875 | 1.000× | 0.00 |
| sm64-default | 1 | 0 | 24.33 | 377364 | 684454 | 1.000× | 0.00 |
| zlib1.alone | 4 | 0 | 1.80 | 321564 | 205239 | 2.889× | 0.00 |
| sqlite3.alone | 4 | 0 | 20.62 | 884416 | 1731447 | 2.815× | 0.00 |
| fmod.alone | 4 | 0 | 54.22 | 1693424 | 4652788 | 3.514× | 0.00 |
| libcocos2d.alone | 4 | 0 | 7.85 | 1049472 | 10789325 | 3.237× | 0.00 |
| libcocos2d.linked | 4 | 0 | 7.91 | 1077472 | 10850116 | 3.207× | 0.00 |
| libExtensions.alone | 4 | 0 | 0.52 | 127880 | 791905 | 3.308× | 0.00 |
| libExtensions.linked | 4 | 0 | 1.22 | 327952 | 1801826 | 2.180× | 0.00 |
| GeometryDash.alone | 4 | 0 | 62.80 | 1551796 | 5858931 | 3.388× | 0.00 |
| GeometryDash.linked | 4 | 0 | 86.18 | 1721380 | 6067347 | 3.354× | 0.00 |
| cpp_hard | 4 | 0 | 0.06 | 44764 | 18858 | 2.667× | 0.00 |
| rust_hard | 4 | 0 | 9.52 | 581168 | 241232 | 2.592× | 0.00 |
| emerald | 4 | 0 | 18.96 | 911028 | 4243875 | 3.574× | 0.00 |
| sm64-default | 4 | 0 | 7.54 | 942436 | 684454 | 3.227× | 0.00 |
| zlib1.alone | 8 | 0 | 1.42 | 482808 | 205239 | 3.662× | 0.00 |
| sqlite3.alone | 8 | 0 | 15.00 | 2047368 | 1731447 | 3.870× | 0.00 |
| fmod.alone | 8 | 0 | 29.42 | 2405716 | 4652788 | 6.476× | 0.00 |
| libcocos2d.alone | 8 | 0 | 4.66 | 1236600 | 10789325 | 5.453× | 0.00 |
| libcocos2d.linked | 8 | 0 | 4.64 | 1301816 | 10850116 | 5.468× | 0.00 |
| libExtensions.alone | 8 | 0 | 0.36 | 158212 | 791905 | 4.778× | 0.00 |
| libExtensions.linked | 8 | 0 | 1.00 | 369280 | 1801826 | 2.660× | 0.00 |
| GeometryDash.alone | 8 | 0 | 36.04 | 2329160 | 5858931 | 5.903× | 0.00 |
| GeometryDash.linked | 8 | 0 | 46.62 | 2436832 | 6067347 | 6.200× | 0.00 |
| cpp_hard | 8 | 0 | 0.06 | 52656 | 18858 | 2.667× | 0.00 |
| rust_hard | 8 | 0 | 7.64 | 823596 | 241232 | 3.230× | 0.00 |
| emerald | 8 | 0 | 10.47 | 1302336 | 4243875 | 6.473× | 0.00 |
| sm64-default | 8 | 0 | 4.58 | 1242704 | 684454 | 5.312× | 0.00 |
| zlib1.alone | 12 | 0 | 1.37 | 592392 | 205239 | 3.796× | 0.00 |
| sqlite3.alone | 12 | 0 | 13.96 | 2486904 | 1731447 | 4.158× | 0.00 |
| fmod.alone | 12 | 0 | 22.19 | 3067124 | 4652788 | 8.586× | 0.00 |
| libcocos2d.alone | 12 | 0 | 3.70 | 1339160 | 10789325 | 6.868× | 0.00 |
| libcocos2d.linked | 12 | 0 | 3.72 | 1382056 | 10850116 | 6.820× | 0.00 |
| libExtensions.alone | 12 | 0 | 0.31 | 197472 | 791905 | 5.548× | 0.00 |
| libExtensions.linked | 12 | 0 | 0.95 | 419292 | 1801826 | 2.800× | 0.00 |
| GeometryDash.alone | 12 | 0 | 29.81 | 3129144 | 5858931 | 7.137× | 0.00 |
| GeometryDash.linked | 12 | 0 | 37.09 | 3120492 | 6067347 | 7.793× | 0.07 |
| cpp_hard | 12 | 0 | 0.06 | 59220 | 18858 | 2.667× | 0.00 |
| rust_hard | 12 | 0 | 7.41 | 1010132 | 241232 | 3.331× | 0.00 |
| emerald | 12 | 0 | 8.02 | 1680444 | 4243875 | 8.450× | 0.00 |
| sm64-default | 12 | 0 | 3.69 | 1423220 | 684454 | 6.593× | 0.00 |

Scorecards (all builds in the evidence directory; one representative per target below).

| Index | functions | failures | resolved_calls | closed_indirect | partial_indirect | open_indirect | corroborated_slots | unknown_call | unknown_read | unknown_write | unresolved_local | out_writes | return_origins | type_ports | partial_types |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| zlib1.alone.j12 | 185 | 0 | 459 | 94 | 1 | 63 | 0 | 108 | 125 | 119 | 30 | 16 | 5 | 3003 | 25 |
| sqlite3.alone.j12 | 1611 | 0 | 9358 | 91 | 890 | 1595 | 19 | 1338 | 1459 | 1409 | 606 | 15 | 34 | 50559 | 1008 |
| fmod.alone.j12 | 3873 | 2 | 12857 | 442 | 435 | 1540 | 418 | 2898 | 3294 | 3165 | 1149 | 364 | 66 | 101494 | 1828 |
| libcocos2d.alone.j12 | 5360 | 0 | 18362 | 2218 | 2153 | 762 | 2139 | 3464 | 3964 | 3721 | 1393 | 2401 | 878 | 89271 | 11 |
| libcocos2d.linked.j12 | 5360 | 0 | 18362 | 2218 | 2153 | 762 | 2139 | 3464 | 3964 | 3721 | 1393 | 2401 | 878 | 89305 | 82 |
| libExtensions.alone.j12 | 976 | 0 | 2698 | 1559 | 360 | 524 | 360 | 762 | 804 | 796 | 290 | 46 | 59 | 12131 | 0 |
| libExtensions.linked.j12 | 998 | 0 | 2720 | 1581 | 362 | 522 | 362 | 735 | 799 | 786 | 290 | 84 | 91 | 14754 | 131 |
| GeometryDash.alone.j12 | 15911 | 2 | 139150 | 61131 | 3719 | 30958 | 3686 | 15639 | 15681 | 15686 | 5345 | 107 | 98 | 333731 | 749 |
| GeometryDash.linked.j12 | 15911 | 2 | 139150 | 61108 | 3719 | 30939 | 3686 | 15159 | 15353 | 15330 | 5345 | 152 | 124 | 356512 | 4582 |
| cpp_hard.j12 | 103 | 0 | 218 | 25 | 14 | 9 | 14 | 87 | 92 | 96 | 22 | 3 | 13 | 1322 | 0 |
| rust_hard.j12 | 621 | 0 | 2313 | 1635 | 162 | 179 | 87 | 476 | 545 | 523 | 302 | 17 | 42 | 13696 | 54 |
| emerald.j12 | 15913 | 0 | 53228 | 708 | 317 | 845 | 0 | 4 | 7660 | 7449 | 727 | 1098 | 1769 | 184370 | 75 |
| sm64-default.j12 | 2301 | 0 | 7090 | 0 | 0 | 328 | 0 | 1007 | 1558 | 1512 | 304 | 76 | 81 | 55657 | 50 |

### Seven new synthetic benchmarks

All 14 unstripped/stripped scorecards recorded zero failures.

7/7 index comparisons byte-identical. Peak startup CPU PSI `some avg10`: 0.00%.

| Target | Jobs | Exit | Wall s | RSS KiB | Index bytes | Speedup | CPU PSI % |
| --- | --- | --- | --- | --- | --- | --- | --- |
| obf_easy | 1 | 0 | 0.02 | 25812 | 5121 | 1.000× | 0.00 |
| obf_easy | 12 | 0 | 0.01 | 29208 | 5121 | 2.000× | 0.00 |
| obf_easy.stripped | 12 | 0 | 0.01 | 28060 | 4665 | — | 0.00 |
| obf_medium | 1 | 0 | 0.03 | 26660 | 5018 | 1.000× | 0.00 |
| obf_medium | 12 | 0 | 0.02 | 28184 | 5018 | 1.500× | 0.00 |
| obf_medium.stripped | 12 | 0 | 0.02 | 28304 | 4575 | — | 0.00 |
| obf_hard | 1 | 0 | 0.02 | 27300 | 4717 | 1.000× | 0.00 |
| obf_hard | 12 | 0 | 0.01 | 28104 | 4717 | 2.000× | 0.00 |
| obf_hard.stripped | 12 | 0 | 0.01 | 28708 | 4318 | — | 0.00 |
| c_sys_easy | 1 | 0 | 0.01 | 24804 | 4185 | 1.000× | 0.00 |
| c_sys_easy | 12 | 0 | 0.00 | 26108 | 4185 | — | 0.00 |
| c_sys_easy.stripped | 12 | 0 | 0.00 | 24240 | 3740 | — | 0.00 |
| c_sys_medium | 1 | 0 | 0.02 | 27184 | 6118 | 1.000× | 0.00 |
| c_sys_medium | 12 | 0 | 0.01 | 30956 | 6118 | 2.000× | 0.00 |
| c_sys_medium.stripped | 12 | 0 | 0.01 | 30292 | 5690 | — | 0.00 |
| c_sys_hard | 1 | 0 | 0.01 | 26572 | 4788 | 1.000× | 0.00 |
| c_sys_hard | 12 | 0 | 0.00 | 28736 | 4788 | — | 0.00 |
| c_sys_hard.stripped | 12 | 0 | 0.01 | 27200 | 4393 | — | 0.00 |
| abi_hard | 1 | 0 | 0.02 | 26284 | 5128 | 1.000× | 0.00 |
| abi_hard | 12 | 0 | 0.01 | 28748 | 5128 | 2.000× | 0.00 |
| abi_hard.stripped | 12 | 0 | 0.01 | 26564 | 4704 | — | 0.00 |

Scorecards (all builds in the evidence directory; one representative per target below).

| Index | functions | failures | resolved_calls | closed_indirect | partial_indirect | open_indirect | corroborated_slots | unknown_call | unknown_read | unknown_write | unresolved_local | out_writes | return_origins | type_ports | partial_types |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| obf_easy.j12 | 22 | 0 | 42 | 2 | 0 | 3 | 0 | 4 | 7 | 8 | 3 | 0 | 2 | 180 | 0 |
| obf_easy.stripped.j12 | 19 | 0 | 41 | 2 | 0 | 2 | 0 | 3 | 6 | 7 | 2 | 0 | 2 | 152 | 0 |
| obf_medium.j12 | 23 | 0 | 18 | 3 | 0 | 4 | 0 | 4 | 7 | 8 | 4 | 0 | 2 | 189 | 0 |
| obf_medium.stripped.j12 | 20 | 0 | 17 | 3 | 0 | 3 | 0 | 3 | 6 | 7 | 3 | 0 | 2 | 161 | 0 |
| obf_hard.j12 | 21 | 0 | 11 | 2 | 0 | 3 | 0 | 6 | 9 | 9 | 4 | 0 | 0 | 247 | 0 |
| obf_hard.stripped.j12 | 18 | 0 | 10 | 2 | 0 | 2 | 0 | 5 | 8 | 8 | 3 | 0 | 0 | 218 | 0 |
| c_sys_easy.j12 | 22 | 0 | 5 | 1 | 0 | 4 | 0 | 2 | 5 | 5 | 4 | 4 | 0 | 175 | 0 |
| c_sys_easy.stripped.j12 | 19 | 0 | 4 | 1 | 0 | 3 | 0 | 1 | 4 | 4 | 3 | 4 | 0 | 147 | 0 |
| c_sys_medium.j12 | 29 | 0 | 28 | 5 | 4 | 5 | 3 | 13 | 15 | 14 | 5 | 3 | 2 | 271 | 0 |
| c_sys_medium.stripped.j12 | 26 | 0 | 27 | 5 | 4 | 4 | 3 | 12 | 14 | 13 | 4 | 3 | 2 | 243 | 0 |
| c_sys_hard.j12 | 18 | 0 | 12 | 1 | 1 | 5 | 0 | 4 | 8 | 8 | 6 | 0 | 1 | 159 | 0 |
| c_sys_hard.stripped.j12 | 15 | 0 | 11 | 1 | 1 | 4 | 0 | 3 | 7 | 7 | 5 | 0 | 1 | 130 | 0 |
| abi_hard.j12 | 25 | 0 | 22 | 1 | 0 | 3 | 0 | 2 | 9 | 6 | 3 | 0 | 3 | 262 | 0 |
| abi_hard.stripped.j12 | 22 | 0 | 21 | 1 | 0 | 2 | 0 | 1 | 8 | 5 | 2 | 0 | 3 | 233 | 0 |

### Incremental reuse

10/10 cold/warm or cross-round comparisons byte-identical. Peak startup CPU PSI: 0.00%. The R28→R29 V19 runs for `rust_hard` and `c_sys_hard` reanalyzed all SCCs without fallback; each matched its R29 cold index.

| Target | Run | Exit | Wall s | RSS KiB | CPU PSI % | Reuse fallback | Reused SCCs | Reanalyzed SCCs | Cold cmp |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| rust_hard | rust_hard.cold | 0 | 7.40 | 1011520 | 0.00 | False | 0 | 577 | — |
| rust_hard | rust_hard.warm | 0 | 0.87 | 344240 | 0.00 | False | 577 | 0 | True |
| cpp_hard | cpp_hard.cold | 0 | 0.06 | 60328 | 0.00 | False | 0 | 103 | — |
| cpp_hard | cpp_hard.warm | 0 | 0.03 | 46928 | 0.00 | False | 103 | 0 | True |
| sqlite3.alone | sqlite3.alone.cold | 0 | 14.25 | 2576116 | 0.00 | False | 0 | 1466 | — |
| sqlite3.alone | sqlite3.alone.warm | 0 | 1.28 | 482732 | 0.00 | False | 1466 | 0 | True |
| libcocos2d.alone | libcocos2d.alone.cold | 0 | 4.31 | 1591060 | 0.00 | False | 0 | 5352 | — |
| libcocos2d.alone | libcocos2d.alone.warm | 0 | 2.69 | 888416 | 0.00 | False | 5351 | 1 | True |
| c_sys_hard | c_sys_hard.cold | 0 | 0.01 | 28768 | 0.00 | False | 0 | 18 | — |
| c_sys_hard | c_sys_hard.warm | 0 | 0.00 | 24464 | 0.00 | False | 18 | 0 | True |
| emerald | emerald.cold | 0 | 11.07 | 1621420 | 0.00 | False | 0 | 15903 | — |
| emerald | emerald.warm | 0 | 2.90 | 697772 | 0.00 | False | 15903 | 0 | True |
| sm64-default | sm64-default.cold | 0 | 3.86 | 1450668 | 0.00 | False | 0 | 2300 | — |
| sm64-default | sm64-default.warm | 0 | 0.86 | 351160 | 0.00 | False | 2300 | 0 | True |
| GeometryDash.linked | GeometryDash.linked.cold | 0 | 39.79 | 3218728 | 0.00 | False | 0 | 15888 | — |
| GeometryDash.linked | GeometryDash.linked.warm | 0 | 12.04 | 1194996 | 0.00 | False | 15690 | 198 | True |
| rust_hard | r28-rust_hard.cold | 0 | 7.64 | 1146152 | 0.00 | False | 0 | 577 | — |
| rust_hard | rust_hard.cross | 0 | 7.43 | 1166932 | 0.00 | False | 0 | 577 | True |
| c_sys_hard | r28-c_sys_hard.cold | 0 | 0.01 | 30016 | 0.00 | False | 0 | 18 | — |
| c_sys_hard | c_sys_hard.cross | 0 | 0.01 | 31420 | 0.00 | False | 0 | 18 | True |

### Paired A/B vs R28 `b9ba70c513` (12 jobs)

| Target | R28 s | R29 s | R28/R29 | R28 RSS KiB | R29 RSS KiB | Functions | Peak CPU PSI | Scorecard delta |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| libcocos2d.alone | 3.67 | 3.68 | 0.997× | 1396224 | 1382912 | 5360 → 5360 | 0.00% | unchanged |
| sqlite3.alone | 14.18 | 14.04 | 1.010× | 2524032 | 2463916 | 1611 → 1611 | 0.00% | failures=-1, partial_types=+1, type_ports=+38, unresolved_local=-1 |
| rust_hard | 7.56 | 7.43 | 1.017× | 1029712 | 1048024 | 621 → 621 | 0.00% | closed_indirect=+15, open_indirect=-5, partial_indirect=+6, resolved_calls=+18, type_ports=+33, unknown_call=+2 |
| cpp_hard | 0.06 | 0.06 | 1.000× | 58316 | 61352 | 103 → 103 | 0.00% | unchanged |
| GeometryDash.linked | 36.55 | 36.70 | 0.996× | 3134644 | 3177380 | 15911 → 15911 | 0.00% | closed_indirect=+24, failures=-1, open_indirect=+4, partial_types=+1, type_ports=+42 |
| emerald | 7.97 | 7.99 | 0.997× | 1667952 | 1626316 | 15913 → 15913 | 0.00% | unchanged |

A/B scorecards (absolute values):

| Index | functions | failures | resolved_calls | closed_indirect | partial_indirect | open_indirect | corroborated_slots | unknown_call | unknown_read | unknown_write | unresolved_local | out_writes | return_origins | type_ports | partial_types |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| r28ab-libcocos2d.alone | 5360 | 0 | 18362 | 2218 | 2153 | 762 | 2139 | 3464 | 3964 | 3721 | 1393 | 2401 | 878 | 89271 | 11 |
| r29ab-libcocos2d.alone | 5360 | 0 | 18362 | 2218 | 2153 | 762 | 2139 | 3464 | 3964 | 3721 | 1393 | 2401 | 878 | 89271 | 11 |
| r28ab-sqlite3.alone | 1611 | 1 | 9358 | 91 | 890 | 1595 | 19 | 1338 | 1459 | 1409 | 607 | 15 | 34 | 50521 | 1007 |
| r29ab-sqlite3.alone | 1611 | 0 | 9358 | 91 | 890 | 1595 | 19 | 1338 | 1459 | 1409 | 606 | 15 | 34 | 50559 | 1008 |
| r28ab-rust_hard | 621 | 0 | 2295 | 1620 | 156 | 184 | 87 | 474 | 545 | 523 | 302 | 17 | 42 | 13663 | 54 |
| r29ab-rust_hard | 621 | 0 | 2313 | 1635 | 162 | 179 | 87 | 476 | 545 | 523 | 302 | 17 | 42 | 13696 | 54 |
| r28ab-cpp_hard | 103 | 0 | 218 | 25 | 14 | 9 | 14 | 87 | 92 | 96 | 22 | 3 | 13 | 1322 | 0 |
| r29ab-cpp_hard | 103 | 0 | 218 | 25 | 14 | 9 | 14 | 87 | 92 | 96 | 22 | 3 | 13 | 1322 | 0 |
| r28ab-GeometryDash.linked | 15911 | 3 | 139150 | 61084 | 3719 | 30935 | 3686 | 15159 | 15353 | 15330 | 5345 | 152 | 124 | 356470 | 4581 |
| r29ab-GeometryDash.linked | 15911 | 2 | 139150 | 61108 | 3719 | 30939 | 3686 | 15159 | 15353 | 15330 | 5345 | 152 | 124 | 356512 | 4582 |
| r28ab-emerald | 15913 | 0 | 53228 | 708 | 317 | 845 | 0 | 4 | 7660 | 7449 | 727 | 1098 | 1769 | 184370 | 75 |
| r29ab-emerald | 15913 | 0 | 53228 | 708 | 317 | 845 | 0 | 4 | 7660 | 7449 | 727 | 1098 | 1769 | 184370 | 75 |

A/B index bytes (compares independently generated indexes):

| Target | cmp exit |
| --- | --- |
| libcocos2d.alone | 1 |
| sqlite3.alone | 1 |
| rust_hard | 1 |
| cpp_hard | 1 |
| GeometryDash.linked | 1 |
| emerald | 1 |

### Live evidence

- `rust_hard` failure query: `Failed functions: 0 of 621 in 0 reasons`

- `step_global_fsm`: 5 reachable states, 12 transition rows, `unsat-lifted-ir` under declared reset-memory contract.
- `tlv_feed_byte`: 5 reachable states, 7 transition rows, `unsat-lifted-ir` under declared reset-memory contract.
- `obf_easy::xor_decode_const`: 12 returned, 0 failed, 0 skipped. 12 overlay sites; 6 distinct strings: `alpha_token`, `beta_secret`, `delta_gate`, `epsilon_key`, `gamma_pass`, `zeta_valid`.
- `obf_medium::decode_rolling_string`: 5 returned, 0 failed, 0 skipped. 5 overlay sites; 5 distinct strings: `cfg_flat_ok`, `dispatch_v2`, `masked_ptr`, `roll_key_1`, `state_done`.
- Native `dispatch_masked_table` trace audit: 0 discrepancies, 6 new open edges, 0 unmatched sites.
- `demos/strict-ipa_caller_keeps_scratch.r29.txt` exited 1; see its stderr.
- `demos/strict-caller_mixed_abis.r29.txt` exited 1; see its stderr.
- `demos/strict-opaque_parity_branch.r28.txt` exited 1; see its stderr.
- `demos/strict-opaque_square_mod4_branch.r28.txt` exited 1; see its stderr.
- Strict R28/R29 stdout comparisons: 2/3 comparable pairs identical; 4 not comparable. Both commands used the same index in each pair.
- CLI/MCP byte comparisons: 13/13 identical.

| Strict sample | cmp exit / availability |
| --- | --- |
| ipa_caller_keeps_scratch | not-comparable |
| caller_mixed_abis | not-comparable |
| opaque_parity_branch | not-comparable |
| opaque_square_mod4_branch | not-comparable |
| CCNode::update | 0 |
| emerald | 1 |
| sm64-default | 0 |

| CLI/MCP check | CLI bytes | MCP bytes | Identical |
| --- | --- | --- | --- |
| xor_decode_const | 12053 | 12053 | 1 |
| decode_stack_tag | 3047 | 3047 | 1 |
| slice-backward-text | 2007 | 2007 | 1 |
| slice-backward-json | 2885 | 2885 | 1 |
| slice-forward-text | 3526 | 3526 | 1 |
| slice-forward-json | 6779 | 6779 | 1 |
| specialize-ir | 4136 | 4136 | 1 |
| specialize-pseudo | 3437 | 3437 | 1 |
| specialize-ir-json | 23444 | 23444 | 1 |
| learn | 8927 | 8927 | 1 |
| abi-pseudo | 8991 | 8991 | 1 |
| abi-strict | 16997 | 16997 | 1 |
| abi-mxcsr | 5732 | 5732 | 1 |

#### Indirect-site corroboration

- `c_sys_hard-eval_variant_unchecked.sites`: eval_variant_unchecked@0x555555555320/ctx0 bb0 0x555555555331/ctx0 IndirectJump Unclassified Corroborated targets=6 reason=residual_indirect_jump 0x555555555338/ctx0 0x555555555350/ctx0 0x555555555368/ctx0.
- `c_sys_hard.stripped-eval_variant_unchecked.sites`: 0x555555555320@0x555555555320/ctx0 bb0 0x555555555331/ctx0 IndirectJump Unclassified Corroborated targets=6 reason=residual_indirect_jump 0x555555555338/ctx0 0x555555555350/ctx0 0x555555555368/ctx0.
- `rust_hard-summarize_value.sites`: _RNvCslLo6bhQmdae_9rust_hard15summarize_value@0x55555556c480/ctx0 bb0 0x55555556c496/ctx0 IndirectJump Unclassified Corroborated targets=5 reason=residual_indirect_jump 0x55555556c498/ctx0 0x55555556c4a1/ctx0 0x55555556c4c9/ctx0.

#### Kuna `gd-01eb2056`

Binary SHA-256: `19bc8c17e4c6ef172cebe565509773bb839d94e3681eae1c1625f5e20d220164`.

| Function | R29 lines / bytes | R29 default MXCSR lines / bytes | Kuna lines / bytes |
| --- | --- | --- | --- |
| ipa_caller_keeps_scratch | 23 / 2322 | 23 / 2431 | 10 / 268 |
| caller_mixed_abis | 126 / 8991 | 62 / 5732 | 14 / 453 |


Kuna's shorter C-style output loses ABI-preset dataflow: in `ipa_caller_keeps_scratch` it passes `ipa_leaf_mix`'s result as a third argument to `ipa_leaf_shift` and reads unassigned `v2`/`v3`. R29 tracks the copied result in `rdx` across the shift call and the shift result in `rax`. In `caller_mixed_abis` Kuna prints `helper_ms_abi()` without arguments and reduces the FP pair return to one scalar, using the original input for the other addend. R29 records the mixed-ABI register assignments and both live lanes of each pair (`rax`/`rdx` and `xmm0`/`xmm1`). Line/byte counts are not semantic equivalence.

### Verification results

Standalone `opt` + `eval --ir`: both original/optimized pairs returned with the same registers (`rax=0xef`, `rdi=0xbeef`); `0x123 + 0x52` returned `0x175` and `0xffffffff + 1` wrapped to `0x0`. Both went from 15 to 6 steps.

| Check | Result |
| --- | --- |
| All 18 core commands exit successfully | PASS |
| Native differential mismatches: 0 | PASS |
| Fuzz: 13/13 mutants killed | PASS |
| Lean ignored: 17 passed, 0 failed | PASS |
| No Lean proof escapes in checked Lean run | PASS |
| Clippy: no Rust/Clippy diagnostics | PASS |
| scaling: 39/39 matching bytes and all commands pass | PASS |
| new: 7/7 matching bytes and all commands pass | PASS |
| reuse: 10/10 matching bytes and all commands pass | PASS |
| All 14 synthetic unstripped/stripped scorecards have zero failures | PASS |
| All warm/cross profiles report reuse_fallback=false | PASS |
| Six A/B pairs completed | PASS |
| rust_hard A/B: zero R29 failures and no coverage regression | PASS |
| Strict parity on all tested shared indexes | FAIL |
| CLI/MCP parity 13/13 | PASS |
| All recorded demonstration commands passed | FAIL |
| Kuna provenance SHA-256 verified | PASS |
| Hygiene gates passed | PASS |
| Both FSMs: lifted-IR equivalence and five reachable states | PASS |
| Call-site evaluation: all 11 distinct plaintexts, zero failures or skips | PASS |
| Trace audit: zero discrepancies and zero unmatched sites | PASS |
| Standalone original/optimized returns and RAX match on both inputs | PASS |

Certification: **NOT PASSED**. See failed checks above.

#### Input digests

- `28df65081128530a4672d2bbe94409e779ad0aec918895239a78983731555741  /tmp/r29-baseline/custom-ir-b9ba70c`
- `19bc8c17e4c6ef172cebe565509773bb839d94e3681eae1c1625f5e20d220164  /home/dennis/Desktop/Coding/Github/kuna-worktrees/entry-lookup-cache/decompiler/target/release/kuna`
- `bd238ab39a780f421abebcc92e7b22988db8ef5f6ca6c688d7f7d2ed590939a6  /tmp/r29-cert-final/projects/sm64-default/manifest.json`
- `bf5fc94b887a81bb651466bc19f3bc85276915965279c868b4a87f570f96d264  /tmp/r29-cert-final/projects/sm64-default/facts/entries.jsonl`

Generated index SHA-256 values: `bench/new/all-indexes.sha256`.

### Verified archive

- Path: `/home/dennis/.cache/custom_ir-round29-7562e4753b-evidence.tar.gz`
- Bytes: 21151554
- Tar entries: 1086
- SHA-256: `39a817abce9b5eaed1f64667502f01e114022d8b54ce28d3b0bae74b0fb80612`
- Checksums: 1071/1071 passed. Forbidden members: 0. Approved non-PE indexes: 11.
- 1072 regular files scanned; 0 guest image signatures.

## 32 — Round 30

Certification used the frozen `da2ae524c4` release and the Round 29
`7562e47` baseline. Commands ran serially; CPU PSI is startup `some avg10`
(percent). The high-water mark was 0.15% across 164 timed commands.

### Scaling and determinism

All three unordered job-count pairs matched byte for byte for each of the
13 targets: 39/39 comparisons.

| target | key | jobs | index_exit | scorecard_exit | wall_s | peak_RSS_KiB | index_bytes | cpu_psi_some_avg10_pct | j1 speedup | functions | scorecard failures |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| zlib1.alone | zlib1.alone.j1 | 1 | 0 | 0 | 5.14 | 202984 | 207685 | 0.00 | 1.000× | 185 | 0 |
| sqlite3.alone | sqlite3.alone.j1 | 1 | 0 | 0 | 56.77 | 457144 | 1747565 | 0.00 | 1.000× | 1611 | 0 |
| fmod.alone | fmod.alone.j1 | 1 | 0 | 0 | 182.15 | 1330444 | 4692166 | 0.00 | 1.000× | 3873 | 2 |
| libcocos2d.alone | libcocos2d.alone.j1 | 1 | 0 | 0 | 25.24 | 854592 | 10867132 | 0.00 | 1.000× | 5360 | 0 |
| libcocos2d.linked | libcocos2d.linked.j1 | 1 | 0 | 0 | 25.47 | 861464 | 10934518 | 0.00 | 1.000× | 5360 | 0 |
| libExtensions.alone | libExtensions.alone.j1 | 1 | 0 | 0 | 1.70 | 88016 | 801135 | 0.00 | 1.000× | 976 | 0 |
| libExtensions.linked | libExtensions.linked.j1 | 1 | 0 | 0 | 3.40 | 320992 | 1814612 | 0.00 | 1.000× | 998 | 0 |
| GeometryDash.alone | GeometryDash.alone.j1 | 1 | 0 | 0 | 211.73 | 948656 | 5925365 | 0.00 | 1.000× | 15911 | 2 |
| GeometryDash.linked | GeometryDash.linked.j1 | 1 | 0 | 0 | 286.11 | 1192544 | 6135425 | 0.00 | 1.000× | 15911 | 2 |
| cpp_hard | cpp_hard.j1 | 1 | 0 | 0 | 0.17 | 42344 | 19675 | 0.00 | 1.000× | 103 | 0 |
| rust_hard | rust_hard.j1 | 1 | 0 | 0 | 24.60 | 327700 | 245429 | 0.00 | 1.000× | 621 | 0 |
| emerald | emerald.j1 | 1 | 0 | 0 | 66.58 | 647216 | 4291219 | 0.00 | 1.000× | 15913 | 0 |
| sm64-default | sm64-default.j1 | 1 | 0 | 0 | 23.86 | 375176 | 699183 | 0.00 | 1.000× | 2301 | 0 |
| zlib1.alone | zlib1.alone.j4 | 4 | 0 | 0 | 1.78 | 319976 | 207685 | 0.00 | 2.888× | 185 | 0 |
| sqlite3.alone | sqlite3.alone.j4 | 4 | 0 | 0 | 20.36 | 821840 | 1747565 | 0.00 | 2.788× | 1611 | 0 |
| fmod.alone | fmod.alone.j4 | 4 | 0 | 0 | 52.92 | 1652404 | 4692166 | 0.00 | 3.442× | 3873 | 2 |
| libcocos2d.alone | libcocos2d.alone.j4 | 4 | 0 | 0 | 7.69 | 1055440 | 10867132 | 0.00 | 3.282× | 5360 | 0 |
| libcocos2d.linked | libcocos2d.linked.j4 | 4 | 0 | 0 | 7.70 | 1050660 | 10934518 | 0.00 | 3.308× | 5360 | 0 |
| libExtensions.alone | libExtensions.alone.j4 | 4 | 0 | 0 | 0.51 | 131584 | 801135 | 0.00 | 3.333× | 976 | 0 |
| libExtensions.linked | libExtensions.linked.j4 | 4 | 0 | 0 | 1.90 | 332664 | 1814612 | 0.00 | 1.789× | 998 | 0 |
| GeometryDash.alone | GeometryDash.alone.j4 | 4 | 0 | 0 | 63.86 | 1532376 | 5925365 | 0.00 | 3.316× | 15911 | 2 |
| GeometryDash.linked | GeometryDash.linked.j4 | 4 | 0 | 0 | 86.77 | 1841236 | 6135425 | 0.00 | 3.297× | 15911 | 2 |
| cpp_hard | cpp_hard.j4 | 4 | 0 | 0 | 0.06 | 48404 | 19675 | 0.00 | 2.833× | 103 | 0 |
| rust_hard | rust_hard.j4 | 4 | 0 | 0 | 9.46 | 594760 | 245429 | 0.00 | 2.600× | 621 | 0 |
| emerald | emerald.j4 | 4 | 0 | 0 | 18.72 | 944036 | 4291219 | 0.00 | 3.557× | 15913 | 0 |
| sm64-default | sm64-default.j4 | 4 | 0 | 0 | 7.48 | 959788 | 699183 | 0.00 | 3.190× | 2301 | 0 |
| zlib1.alone | zlib1.alone.j12 | 12 | 0 | 0 | 1.36 | 582264 | 207685 | 0.00 | 3.779× | 185 | 0 |
| sqlite3.alone | sqlite3.alone.j12 | 12 | 0 | 0 | 14.03 | 2573860 | 1747565 | 0.00 | 4.046× | 1611 | 0 |
| fmod.alone | fmod.alone.j12 | 12 | 0 | 0 | 21.78 | 3083384 | 4692166 | 0.00 | 8.363× | 3873 | 2 |
| libcocos2d.alone | libcocos2d.alone.j12 | 12 | 0 | 0 | 3.63 | 1371772 | 10867132 | 0.00 | 6.953× | 5360 | 0 |
| libcocos2d.linked | libcocos2d.linked.j12 | 12 | 0 | 0 | 3.64 | 1406732 | 10934518 | 0.00 | 6.997× | 5360 | 0 |
| libExtensions.alone | libExtensions.alone.j12 | 12 | 0 | 0 | 0.30 | 196024 | 801135 | 0.00 | 5.667× | 976 | 0 |
| libExtensions.linked | libExtensions.linked.j12 | 12 | 0 | 0 | 1.66 | 428464 | 1814612 | 0.00 | 2.048× | 998 | 0 |
| GeometryDash.alone | GeometryDash.alone.j12 | 12 | 0 | 0 | 27.82 | 3107624 | 5925365 | 0.00 | 7.611× | 15911 | 2 |
| GeometryDash.linked | GeometryDash.linked.j12 | 12 | 0 | 0 | 37.46 | 3186204 | 6135425 | 0.00 | 7.638× | 15911 | 2 |
| cpp_hard | cpp_hard.j12 | 12 | 0 | 0 | 0.06 | 60984 | 19675 | 0.00 | 2.833× | 103 | 0 |
| rust_hard | rust_hard.j12 | 12 | 0 | 0 | 7.39 | 933636 | 245429 | 0.00 | 3.329× | 621 | 0 |
| emerald | emerald.j12 | 12 | 0 | 0 | 8.02 | 1696732 | 4291219 | 0.00 | 8.302× | 15913 | 0 |
| sm64-default | sm64-default.j12 | 12 | 0 | 0 | 3.63 | 1352816 | 699183 | 0.00 | 6.573× | 2301 | 0 |

### Synthetic determinism

All 7 comparisons matched byte for byte; all 14 scorecards had zero failures.

| target | key | jobs | index_exit | scorecard_exit | wall_s | peak_RSS_KiB | index_bytes | cpu_psi_some_avg10_pct | j1 speedup | functions | scorecard failures |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| obf_easy | obf_easy.j1 | 1 | 0 | 0 | 0.02 | 28136 | 5596 | 0.00 | 1.000× | 22 | 0 |
| obf_easy | obf_easy.j12 | 12 | 0 | 0 | 0.01 | 29504 | 5596 | 0.00 | 2.000× | 22 | 0 |
| obf_medium | obf_medium.j1 | 1 | 0 | 0 | 0.03 | 29208 | 5505 | 0.00 | 1.000× | 23 | 0 |
| obf_medium | obf_medium.j12 | 12 | 0 | 0 | 0.02 | 29756 | 5505 | 0.00 | 1.500× | 23 | 0 |
| obf_hard | obf_hard.j1 | 1 | 0 | 0 | 0.01 | 28216 | 5191 | 0.00 | 1.000× | 21 | 0 |
| obf_hard | obf_hard.j12 | 12 | 0 | 0 | 0.01 | 28364 | 5191 | 0.00 | 1.000× | 21 | 0 |
| c_sys_easy | c_sys_easy.j1 | 1 | 0 | 0 | 0.01 | 26524 | 4653 | 0.00 | 1.000× | 22 | 0 |
| c_sys_easy | c_sys_easy.j12 | 12 | 0 | 0 | 0.00 | 26436 | 4653 | 0.00 | — | 22 | 0 |
| c_sys_medium | c_sys_medium.j1 | 1 | 0 | 0 | 0.02 | 27764 | 6623 | 0.00 | 1.000× | 29 | 0 |
| c_sys_medium | c_sys_medium.j12 | 12 | 0 | 0 | 0.01 | 31316 | 6623 | 0.00 | 2.000× | 29 | 0 |
| c_sys_hard | c_sys_hard.j1 | 1 | 0 | 0 | 0.01 | 28068 | 5267 | 0.00 | 1.000× | 18 | 0 |
| c_sys_hard | c_sys_hard.j12 | 12 | 0 | 0 | 0.00 | 31136 | 5267 | 0.00 | — | 18 | 0 |
| abi_hard | abi_hard.j1 | 1 | 0 | 0 | 0.02 | 27100 | 5608 | 0.00 | 1.000× | 25 | 0 |
| abi_hard | abi_hard.j12 | 12 | 0 | 0 | 0.01 | 28928 | 5608 | 0.00 | 2.000× | 25 | 0 |

### Cold and warm SCC reuse

All 8 cold/warm pairs matched byte for byte. The frozen CLI writes the
profile with `--profile-out FILE`.

| target | key | jobs | index_exit | scorecard_exit | wall_s | peak_RSS_KiB | index_bytes | cpu_psi_some_avg10_pct | fallback | reused SCCs | reanalyzed SCCs | body_changed | contract_changed | declaration_changed | callee_summary_changed | specialization_demand_changed | global_evidence_changed | unavailable |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| rust_hard | rust_hard.cold | 12 | 0 | 0 | 7.45 | 1018612 | 730205 | 0.00 | False | 0 | 577 | 0 | 0 | 0 | 0 | 0 | 0 | 577 |
| rust_hard | rust_hard.warm | 12 | 0 | 0 | 0.93 | 354540 | 730205 | 0.00 | False | 577 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| cpp_hard | cpp_hard.cold | 12 | 0 | 0 | 0.06 | 62132 | 62463 | 0.00 | False | 0 | 103 | 0 | 0 | 0 | 0 | 0 | 0 | 103 |
| cpp_hard | cpp_hard.warm | 12 | 0 | 0 | 0.03 | 46168 | 62463 | 0.00 | False | 103 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| sqlite3.alone | sqlite3.alone.cold | 12 | 0 | 0 | 14.29 | 2580908 | 4652685 | 0.00 | False | 0 | 1466 | 0 | 0 | 0 | 0 | 0 | 0 | 1466 |
| sqlite3.alone | sqlite3.alone.warm | 12 | 0 | 0 | 1.28 | 498160 | 4652685 | 0.00 | False | 1466 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| libcocos2d.alone | libcocos2d.alone.cold | 12 | 0 | 0 | 4.21 | 1619216 | 22769418 | 0.00 | False | 0 | 5352 | 0 | 0 | 0 | 0 | 0 | 0 | 5352 |
| libcocos2d.alone | libcocos2d.alone.warm | 12 | 0 | 0 | 2.68 | 875224 | 22769418 | 0.00 | False | 5352 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| c_sys_hard | c_sys_hard.cold | 12 | 0 | 0 | 0.00 | 30352 | 10415 | 0.00 | False | 0 | 18 | 0 | 0 | 0 | 0 | 0 | 0 | 18 |
| c_sys_hard | c_sys_hard.warm | 12 | 0 | 0 | 0.00 | 26408 | 10415 | 0.00 | False | 18 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| emerald | emerald.cold | 12 | 0 | 0 | 11.17 | 1567508 | 12861187 | 0.00 | False | 0 | 15903 | 0 | 0 | 0 | 0 | 0 | 0 | 15903 |
| emerald | emerald.warm | 12 | 0 | 0 | 3.05 | 723280 | 12861187 | 0.00 | False | 15903 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| sm64-default | sm64-default.cold | 12 | 0 | 0 | 3.78 | 1468968 | 2064657 | 0.00 | False | 0 | 2300 | 0 | 0 | 0 | 0 | 0 | 0 | 2300 |
| sm64-default | sm64-default.warm | 12 | 0 | 0 | 0.91 | 630900 | 2064657 | 0.00 | False | 2300 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| GeometryDash.linked | GeometryDash.linked.cold | 12 | 0 | 0 | 40.69 | 3245600 | 17398752 | 0.00 | False | 0 | 15888 | 0 | 0 | 0 | 0 | 0 | 0 | 15888 |
| GeometryDash.linked | GeometryDash.linked.warm | 12 | 0 | 0 | 13.29 | 1303728 | 17398752 | 0.00 | False | 15888 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

### Paired A/B vs Round 29 `7562e47` (`--jobs 12`)

Wall times are seconds; peak RSS is in KiB. No adverse functional counter
deltas were recorded. `partial_indirect` and `partial_types` are
classification shifts, not assigned a direction.

| Target | R29 exit | R30 exit | R29 s | R30 s | R29/R30 | R29 RSS | R30 RSS | R29 PSI | R30 PSI | scorecard totals Δ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| libcocos2d.alone | 0 | 0 | 3.60 | 3.62 | 0.994× | 1384468 | 1363264 | 0.00 | 0.00 | unchanged |
| sqlite3.alone | 0 | 0 | 14.01 | 14.08 | 0.995× | 2605180 | 2432624 | 0.00 | 0.00 | unchanged |
| rust_hard | 0 | 0 | 7.19 | 7.36 | 0.977× | 948368 | 996552 | 0.00 | 0.00 | unchanged |
| cpp_hard | 0 | 0 | 0.05 | 0.06 | 0.833× | 59996 | 58784 | 0.00 | 0.00 | unchanged |
| GeometryDash.linked | 0 | 0 | 35.92 | 37.59 | 0.956× | 3078916 | 3125452 | 0.00 | 0.00 | unchanged |
| emerald | 0 | 0 | 7.80 | 8.01 | 0.974× | 1751932 | 1628732 | 0.00 | 0.00 | unchanged |

### Track 2: compact and strict pseudocode vs R29 and Kuna

Cells are lines / bytes. Counts do not establish equivalence. Kuna SHA-256:
`19bc8c17e4c6ef172cebe565509773bb839d94e3681eae1c1625f5e20d220164`.

| Function | R29 lines / bytes | R30 | R30 strict | R30 default MXCSR | Kuna |
| --- | --- | --- | --- | --- | --- |
| cocos | 97 / 6165 | 48 / 4683 | 253 / 12182 | — | 16 / 513 |
| sqlite-bind-double | 90 / 5542 | 44 / 4147 | 256 / 10937 | — | 17 / 421 |
| gd-046310 | 28 / 3377 | 24 / 3446 | 82 / 4989 | — | 7 / 170 |
| vm | 243 / 13438 | 158 / 10413 | 438 / 19604 | — | 88 / 2678 |
| cpp-eval-all | 277 / 16803 | 259 / 16187 | 577 / 23635 | 170 / 12391 | 39 / 1516 |
| ipa_caller_keeps_scratch | 23 / 2322 | 20 / 2417 | 94 / 5281 | — | 10 / 268 |
| caller_mixed_abis | 126 / 8991 | 121 / 8595 | 359 / 17012 | 56 / 5565 | 14 / 453 |

| Function, assumed MXCSR | R29 lines / bytes | R30 | R30 strict |
| --- | --- | --- | --- |
| cpp-eval-all | 175 / 12709 | 170 / 12391 | 500 / 21261 |
| caller_mixed_abis | 62 / 5732 | 56 / 5565 | 316 / 15750 |

## 33 — Round 31

Frozen Rust commit on `master`: `c27275ac9fa8dbebee248ca76209c4b20308f7f4`.
Release `custom-ir` SHA-256:
`ab84b0ed089976ef2a63652feccadd4667f2676ad14ce00e5fe6655671cfce54`.
Round 30 baseline `custom-ir` SHA-256:
`030d9a35117b5f7806c5756475d803bb9361209fe53f3926508a882497b9a180`.
Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round31-c27275ac9f-evidence.tar.gz`
(5,283,816 bytes; SHA-256
`c2b700baa5021bf9baad705e79386cdaa148ca4033b6e1ab05426466a2550a44`; 14 regular
files, 11 approved non-PE indexes + `round32_feasibility_dossier.md` +
`cert_summary.md` + `contents.sha256`; fresh extraction checksum check exit 0).
All measured heavyweight commands ran serially under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0` on a quiet host
(startup CPU PSI `some avg10=0.00%`, max pre-build PSI `0.24%`).

### Scaling (`j1` / `j4` / `j12`)

All 39/39 pairwise comparisons matched byte for byte. `sm64-default` used the
unified `--n64` syntax.

| Target | j1 s / KiB | j4 s / KiB (speedup) | j12 s / KiB (speedup) | Bytes | Functions | Failures |
| --- | --- | --- | --- | --- | --- | --- |
| zlib1.alone | 5.56 / 200548 | 1.99 / 352724 (2.794×) | 1.42 / 596864 (3.915×) | 207685 | 185 | 0 |
| sqlite3.alone | 60.38 / 433764 | 21.50 / 887432 (2.808×) | 14.52 / 2441332 (4.158×) | 1747565 | 1611 | 0 |
| fmod.alone | 195.25 / 1329076 | 56.30 / 1658284 (3.468×) | 22.64 / 3141900 (8.624×) | 4692166 | 3873 | 2 |
| libcocos2d.alone | 25.65 / 853436 | 8.02 / 1057488 (3.198×) | 3.81 / 1396376 (6.732×) | 10867314 | 5360 | 0 |
| libcocos2d.linked | 26.35 / 859884 | 8.01 / 1079448 (3.290×) | 3.83 / 1469104 (6.880×) | 10934331 | 5360 | 0 |
| libExtensions.alone | 1.78 / 86912 | 0.53 / 132688 (3.358×) | 0.33 / 197316 (5.394×) | 801275 | 976 | 0 |
| libExtensions.linked | 3.42 / 318416 | 2.00 / 335392 (1.710×) | 1.69 / 422432 (2.024×) | 1814803 | 998 | 0 |
| GeometryDash.alone | 225.59 / 948328 | 64.62 / 1606012 (3.491×) | 28.95 / 2917536 (7.792×) | 5925345 | 15914 | 2 |
| GeometryDash.linked | 305.97 / 1143976 | 88.85 / 1731212 (3.444×) | 39.16 / 3108540 (7.813×) | 6135670 | 15914 | 2 |
| cpp_hard | 0.18 / 41664 | 0.09 / 46916 (2.000×) | 0.07 / 59944 (2.571×) | 19675 | 103 | 0 |
| rust_hard | 25.80 / 315688 | 9.91 / 543476 (2.603×) | 7.79 / 1004288 (3.312×) | 245429 | 621 | 0 |
| emerald | 69.83 / 636600 | 19.30 / 916172 (3.618×) | 8.30 / 1598732 (8.413×) | 4291221 | 15913 | 0 |
| sm64-default | 25.91 / 372980 | 7.58 / 754804 (3.418×) | 3.88 / 1334492 (6.678×) | 699183 | 2301 | 0 |

### Synthetic determinism (`j1` vs `j12`)

All 7/7 pairs matched byte for byte; 14/14 scorecards had zero failures (`obf_easy/medium/hard`, `c_sys_easy/medium/hard`, `abi_hard`: 0.00–0.04 s, 25–31 MiB RSS).

### Cold and warm SCC reuse (`--jobs 12`)

All 8/8 cold/warm pairs matched byte for byte with `reuse_fallback: false` and **0 warm misses**.

| Target | Cold s / KiB | Warm s / KiB | Bytes | Warm reused / reanalyzed SCCs |
| --- | --- | --- | --- | --- |
| rust_hard | 7.70 / 947776 | 0.99 / 351700 | 730232 | 577 / 0 |
| cpp_hard | 0.08 / 61636 | 0.03 / 46660 | 62469 | 103 / 0 |
| sqlite3.alone | 14.75 / 2545876 | 1.37 / 518984 | 4652870 | 1466 / 0 |
| libcocos2d.alone | 4.38 / 1619072 | 2.83 / 883324 | 22772431 | 5352 / 0 |
| c_sys_hard | 0.03 / 29144 | 0.00 / 25212 | 10411 | 18 / 0 |
| emerald | 11.54 / 1671252 | 3.19 / 722460 | 12860763 | 15903 / 0 |
| sm64-default | 3.93 / 1429668 | 0.94 / 612220 | 2064684 | 2300 / 0 |
| GeometryDash.linked | 42.95 / 3238312 | 15.68 / 1376664 | 17401185 | 15891 / 0 |

### Paired A/B vs Round 30 `da2ae524c4` (`--jobs 12`)

| Target | R30 s / KiB | R31 s / KiB | R30/R31 | Scorecard totals Δ (R31 − R30) |
| --- | --- | --- | --- | --- |
| libcocos2d.alone | 3.82 / 1381884 | 3.81 / 1400348 | 1.003× | unchanged |
| sqlite3.alone | 14.71 / 2472200 | 14.68 / 2438636 | 1.002× | unchanged |
| rust_hard | 7.69 / 1131920 | 7.80 / 1128244 | 0.986× | unchanged |
| cpp_hard | 0.08 / 61072 | 0.06 / 59776 | 1.333× | unchanged |
| GeometryDash.linked | 40.10 / 3036716 | 39.96 / 3230788 | 1.004× | `partial_indirect` +2 (`3,719→3,721`), `open_indirect` +1 (`30,939→30,940`), `corroborated_slots` +2 (`3,686→3,688`), `unknown_read/write/unresolved_local` +3 each (from 3 newly inventoried leaf rows `0x140046350/60/70`), `type_ports` +7; `0` retained row regressions |
| emerald | 8.45 / 1600288 | 8.53 / 1686224 | 0.991× | unchanged |

### Track 2 pseudocode, Track 1B MCP wire sizes, and Track 3B frozen census

| Function | R30 compact (lines/B) | R31 compact (lines/B) | Strict (lines/B, `cmp`) | Kuna (lines/B) |
| --- | --- | --- | --- | --- |
| `CCNode::update` | 48 / 4683 | 48 / 4683 | 253 / 12182 (identical) | 16 / 513 |
| `Vm::run` | 158 / 10413 | 157 / 10462 | 438 / 19604 (identical) | 88 / 2678 |
| `SceneRegistry::eval_all` (`--assume-default-mxcsr`) | 170 / 12391 | 135 / 10657 | 500 / 21261 (identical) | 39 / 1516 |
| `caller_mixed_abis` (`--assume-default-mxcsr`) | 56 / 5565 | 54 / 5592 | 316 / 15750 (identical) | 14 / 453 |
| `ipa_caller_keeps_scratch` | 20 / 2417 | 20 / 2417 | 94 / 5281 (identical) | 10 / 268 |
| `opt --format pseudo` (`bounded.ir`) | 15 / 507 | 15 / 529 (infix) | n/a | — |

MCP wire sizes (full JSON-RPC line / metadata object): `find_symbols` hit **2,896 → 592 B** (metadata **2,497 → 201 B**); missing-function error **2,775 → 471 B** (metadata **2,497 → 201 B**); CLI == MCP byte parity **41/41** across 24 tools; inline-IR `check_*` `metadata: null` **4/4**.

Frozen 7-binary `--open-breakdown` census (`35,030` open sites; `A` = `caller_known_entry_param`, `P` = `parent_field_stamped`, `C` = `container_or_strided_path`, `X` = `cross_dll_boundary`, `M` = `mutable_global_or_heap_callback`, `L` = `local_blocker`, `O` = `opaque_external_or_non_vtable`):

| Binary | Open | A | P | C | X | M | L | O |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `GeometryDash.linked` | 30,940 | 0 | 0 | 0 | 0 | 3 | 1,407 | 29,530 |
| `sqlite3.alone` | 1,595 | 0 | 0 | 0 | 0 | 111 | 48 | 1,436 |
| `fmod.alone` | 1,540 | 0 | 0 | 1 | 0 | 63 | 143 | 1,333 |
| `libcocos2d.alone` | 762 | 1 | 0 | 0 | 0 | 176 | 1 | 584 |
| `rust_hard` | 179 | 0 | 0 | 1 | 0 | 8 | 0 | 170 |
| `c_sys_medium` | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| `cpp_hard` | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |

## 34 — Round 32

Frozen Rust commit on `master`: `99f271b39a82cbb9353b3ffcfce8da40cc4aa183`.
Release `custom-ir` SHA-256:
`2506811d1663da8d637bad6c6d7a041e1a4e13b3eaa6df7b58a7b544ace6f62a`.
Round 31 baseline `custom-ir` SHA-256 (`c27275ac9f`):
`ab84b0ed089976ef2a63652feccadd4667f2676ad14ce00e5fe6655671cfce54`.
Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round32-99f271b39a-evidence.tar.gz`
(5,264,572 bytes; SHA-256
`cfcd3bc4d177f11fb37121721ef22e3284416650c510b1638f6b92d58f8531a0`; 14 regular
files, 11 approved non-PE indexes + `cert_summary.md` +
`r32_evaluation_summary.md` + `contents.sha256`; fresh extraction checksum check
exit 0).
All certification workloads ran under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0` (total sweep
`1,226.57 s`, exit `0`). Quiet-host `j12` builds, all 8 cold/warm reuse pairs,
and all 6 paired A/B comparisons ran serially; `j4` (3-way) and `j1` (6-way)
scaling determinism passes ran concurrently across independent targets.

### Scaling (`j1` / `j4` / `j12`)

All 39/39 pairwise comparisons matched byte for byte (`j1 == j4 == j12`).

| Target | j1 s / KiB (6-way) | j4 s / KiB (3-way) | j12 s / KiB (serial) | Bytes | Functions | Failures |
| --- | --- | --- | --- | --- | --- | --- |
| zlib1.alone | 6.49 / 202596 | 2.14 / 363068 | 1.40 / 609208 | 207685 | 185 | 0 |
| sqlite3.alone | 76.25 / 457192 | 26.62 / 959100 | 14.54 / 2487216 | 1747605 | 1611 | 0 |
| fmod.alone | 244.45 / 1367108 | 72.49 / 1720380 | 22.89 / 3163012 | 4693491 | 3873 | 2 |
| libcocos2d.alone | 34.39 / 854716 | 9.32 / 1098656 | 3.76 / 1443112 | 10867314 | 5360 | 0 |
| libcocos2d.linked | 33.85 / 860892 | 10.09 / 1109260 | 3.74 / 1469588 | 10934331 | 5360 | 0 |
| libExtensions.alone | 1.89 / 87548 | 0.57 / 135284 | 0.32 / 195064 | 806039 | 978 | 0 |
| libExtensions.linked | 3.81 / 326856 | 2.16 / 336348 | 1.69 / 413432 | 1820792 | 1000 | 0 |
| GeometryDash.alone | 268.79 / 1179620 | 85.70 / 1805028 | 29.97 / 3225596 | 6205167 | 15918 | 2 |
| GeometryDash.linked | 350.40 / 1447040 | 116.54 / 2003284 | 39.89 / 3406784 | 6426471 | 15918 | 2 |
| cpp_hard | 0.16 / 43288 | 0.07 / 47092 | 0.06 / 61356 | 19675 | 103 | 0 |
| rust_hard | 30.12 / 315188 | 10.31 / 535224 | 7.36 / 974508 | 245429 | 621 | 0 |
| emerald | 82.24 / 718156 | 22.12 / 1000664 | 8.32 / 1719716 | 4291221 | 15913 | 0 |
| sm64-default | 32.09 / 375384 | 8.42 / 842984 | 3.72 / 1414604 | 699183 | 2301 | 0 |

### Synthetic determinism (`j1` vs `j12`)

All 7/7 pairs matched byte for byte; 14/14 scorecards had zero failures (`obf_easy/medium/hard`, `c_sys_easy/medium/hard`, `abi_hard`: 0.00–0.04 s, 25–31 MiB RSS).

### Cold and warm SCC reuse (`--jobs 12`, serial)

All 8/8 cold/warm pairs matched byte for byte with `reuse_fallback: false` and **0 warm misses**.

| Target | Cold s / KiB | Warm s / KiB | Bytes | Warm reused / reanalyzed SCCs |
| --- | --- | --- | --- | --- |
| rust_hard | 7.59 / 1227832 | 0.97 / 364144 | 730264 | 577 / 0 |
| cpp_hard | 0.06 / 63536 | 0.03 / 47376 | 62463 | 103 / 0 |
| sqlite3.alone | 14.73 / 2672124 | 1.34 / 527156 | 4652618 | 1466 / 0 |
| libcocos2d.alone | 4.41 / 1600172 | 2.82 / 915268 | 22772963 | 5352 / 0 |
| c_sys_hard | 0.01 / 30752 | 0.00 / 26912 | 10416 | 18 / 0 |
| emerald | 11.53 / 1698924 | 3.21 / 778552 | 12861093 | 15903 / 0 |
| sm64-default | 4.02 / 1470336 | 0.91 / 626440 | 2064739 | 2300 / 0 |
| GeometryDash.linked | 42.78 / 3489184 | 14.26 / 1346088 | 17691613 | 15895 / 0 |

### Paired A/B vs Round 31 `c27275ac9f` (`--jobs 12`, serial)

| Target | R31 s / KiB | R32 s / KiB | Wall Δ | Scorecard totals Δ (R32 − R31) |
| --- | --- | --- | --- | --- |
| libcocos2d.alone | 3.70 / 1400068 | 3.74 / 1410504 | +1.1% | unchanged |
| sqlite3.alone | 14.74 / 2552388 | 14.64 / 2610348 | -0.7% | unchanged |
| rust_hard | 7.63 / 928560 | 7.38 / 1039644 | -3.3% | unchanged |
| cpp_hard | 0.06 / 59088 | 0.06 / 62072 | +0.0% | unchanged |
| GeometryDash.linked | 39.28 / 3104148 | 41.21 / 3375532 | +4.9% | `open_indirect` -3,723 (`30,940→27,217`), `partial_indirect` +3,723 (`3,721→7,444`), `corroborated_slots` +3,723 (`3,688→7,411`), `resolved_calls` +3, `out_writes` +5, `type_ports` +22, +4 discovered functions (2 constant IAT `closed_indirect` thunks; 0 existing `Open→Exhaustive` transitions) |
| emerald | 8.59 / 1674960 | 8.68 / 1728992 | +1.0% | unchanged |

### Round 32 7-binary `--open-breakdown` census (`31,305` open sites; −3,725 vs R31)

| Binary | Open | A | P | C | X | M | L | O |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `GeometryDash.linked` | 27,217 | 0 | 0 | 0 | 0 | 2 | 1,311 | 25,904 |
| `sqlite3.alone` | 1,595 | 0 | 0 | 0 | 0 | 111 | 48 | 1,436 |
| `fmod.alone` | 1,538 | 0 | 0 | 1 | 0 | 63 | 143 | 1,331 |
| `libcocos2d.alone` | 762 | 1 | 0 | 0 | 0 | 176 | 1 | 584 |
| `rust_hard` | 179 | 0 | 0 | 1 | 0 | 8 | 0 | 170 |
| `c_sys_medium` | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| `cpp_hard` | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |

## 35 — Round 33

Frozen Rust commit on `master`: `0f5e5b29d327c10cdc104e78773c6a12118e6d58`.
Release `custom-ir` SHA-256:
`d859eae00fa321133e09ef6d049b76c66269a7014de06a4d97796f305689080c`.
Round 32 baseline `custom-ir` SHA-256 (`99f271b39a`):
`2506811d1663da8d637bad6c6d7a041e1a4e13b3eaa6df7b58a7b544ace6f62a`.
Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round33-0f5e5b29d3-evidence.tar.gz`
(5,905,962 bytes; SHA-256
`a7e34b0c8016f34965274d7ac2b39e0fd79491c321633a4e61ace425e24091a5`; 14 regular
files, 11 approved non-PE indexes + `cert_summary.md` +
`r33_evaluation_summary.md` + `contents.sha256`; fresh extraction checksum check
exit 0).
All certification workloads ran under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0` (total sweep
`1,998.03 s`, exit `0`, including full paired cold and warm reusable A/B).
Quiet-host `j12` builds, all 8 cold/warm reuse pairs, and all 6 paired A/B
comparisons ran serially; `j4` (3-way) and `j1` (6-way) scaling determinism
passes ran concurrently across independent targets.

### Scaling (`j1` / `j4` / `j12`)

All 39/39 pairwise comparisons matched byte for byte (`j1 == j4 == j12`).

| Target | j1 s / KiB (6-way) | j4 s / KiB (3-way) | j12 s / KiB (serial) | Bytes | Functions | Failures |
| --- | --- | --- | --- | ---: | ---: | ---: |
| zlib1.alone | 6.26 / 205,716 | 2.14 / 327,812 | 1.38 / 559,244 | 210,072 | 185 | 0 |
| sqlite3.alone | 73.22 / 450,948 | 25.72 / 948,692 | 14.05 / 2,577,924 | 1,802,566 | 1,611 | 0 |
| fmod.alone | 224.32 / 1,374,860 | 68.33 / 1,652,228 | 22.06 / 3,116,348 | 4,742,108 | 3,880 | 2 |
| libcocos2d.alone | 33.02 / 859,200 | 8.81 / 1,119,656 | 3.73 / 1,427,892 | 10,896,668 | 5,360 | 0 |
| libcocos2d.linked | 25.80 / 866,320 | 7.87 / 1,110,908 | 3.68 / 1,481,196 | 10,963,402 | 5,360 | 0 |
| libExtensions.alone | 1.91 / 89,536 | 0.56 / 139,636 | 0.31 / 196,876 | 829,536 | 1,024 | 0 |
| libExtensions.linked | 3.23 / 309,196 | 1.79 / 340,768 | 1.51 / 407,336 | 1,813,583 | 1,024 | 0 |
| GeometryDash.alone | 245.40 / 1,149,588 | 76.70 / 1,753,880 | 29.42 / 3,240,048 | 6,990,997 | 15,983 | 2 |
| GeometryDash.linked | 289.28 / 1,567,268 | 90.88 / 2,040,836 | 39.44 / 3,347,292 | 7,230,902 | 15,983 | 2 |
| cpp_hard | 0.17 / 43,680 | 0.06 / 48,508 | 0.06 / 64,612 | 20,306 | 103 | 0 |
| rust_hard | 29.98 / 327,136 | 12.04 / 606,380 | 7.39 / 1,141,372 | 252,486 | 621 | 0 |
| emerald | 89.80 / 813,748 | 24.56 / 1,126,296 | 9.46 / 1,947,980 | 4,975,075 | 15,913 | 0 |
| sm64-default | 31.10 / 382,668 | 8.21 / 841,460 | 3.63 / 1,319,992 | 699,183 | 2,301 | 0 |

### Synthetic determinism (`j1` vs `j12`)

All 7/7 pairs matched byte for byte; 14/14 scorecards had zero failures (`obf_easy/medium/hard`, `c_sys_easy/medium/hard`, `abi_hard`: 0.00–0.03 s, 27–32 MiB RSS).

### Cold and warm SCC reuse (`--jobs 12`, serial)

All 8/8 cold/warm pairs matched byte for byte with `reuse_fallback: false` and **0 warm misses**.

| Target | Cold s / KiB | Warm s / KiB | Bytes | Warm reused / reanalyzed SCCs |
| --- | --- | --- | ---: | ---: |
| rust_hard | 7.33 / 1,058,144 | 0.92 / 364,180 | 736,305 | 577 / 0 |
| cpp_hard | 0.06 / 63,928 | 0.03 / 48,260 | 63,078 | 103 / 0 |
| sqlite3.alone | 14.24 / 2,564,052 | 1.32 / 524,396 | 4,708,191 | 1,466 / 0 |
| libcocos2d.alone | 4.26 / 1,640,068 | 2.71 / 912,220 | 22,802,197 | 5,352 / 0 |
| c_sys_hard | 0.00 / 31,336 | 0.00 / 27,808 | 10,655 | 18 / 0 |
| emerald | 12.80 / 1,965,144 | 3.29 / 844,080 | 14,274,190 | 15,903 / 0 |
| sm64-default | 3.76 / 1,410,796 | 0.88 / 600,760 | 2,064,795 | 2,300 / 0 |
| GeometryDash.linked | 41.86 / 3,502,292 | 14.20 / 1,583,852 | 18,510,895 | 15,960 / 0 |

### Paired A/B vs Round 32 `99f271b39a` (`--jobs 12`, serial)

| Target | R32 Cold s / KiB | R33 Cold s / KiB | Cold Wall Δ / RSS Δ | R32 Warm s / KiB | R33 Warm s / KiB | Warm Wall Δ / RSS Δ | Scorecard totals Δ (R33 − R32) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| libcocos2d.alone | 3.63 / 1,411,436 | 3.65 / 1,391,168 | +0.6% / -1.4% | 2.72 / 918,116 | 2.71 / 913,308 | -0.4% / -0.5% | unchanged |
| sqlite3.alone | 13.94 / 2,546,152 | 14.08 / 2,582,840 | +1.0% / +1.4% | 1.33 / 547,248 | 1.37 / 541,308 | +3.0% / -1.1% | unchanged |
| rust_hard | 7.17 / 1,091,892 | 7.35 / 1,257,420 | +2.5% / +15.2% | 0.85 / 362,060 | 0.90 / 371,336 | +5.9% / +2.6% | unchanged |
| cpp_hard | 0.06 / 60,900 | 0.05 / 64,308 | -16.7% / +5.6% | 0.02 / 47,292 | 0.02 / 49,520 | +0.0% / +4.7% | unchanged |
| GeometryDash.linked | 39.17 / 3,328,012 | 39.45 / 3,399,836 | +0.7% / +2.2% | 13.83 / 1,457,588 | 14.29 / 1,471,708 | +3.3% / +1.0% | `open_indirect` -1,474 (`27,217→25,743`), `partial_indirect` +1,474 (`7,444→8,918`), `corroborated_slots` +1,472 (`7,411→8,883`), `resolved_calls` +62, `closed_indirect` +39 (new constant leaves; 0 existing `Open→Exhaustive`), `out_writes` +1, `type_ports` +307, +65 discovered functions |
| emerald | 9.31 / 1,878,076 | 9.43 / 1,920,712 | +1.3% / +2.3% | 3.29 / 834,160 | 3.33 / 840,332 | +1.2% / +0.7% | unchanged |

### Round 33 7-binary `--open-breakdown` census (`29,830` open sites; −1,475 vs R32)

| Binary | Open | A | P | C | X | M | L | O |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `GeometryDash.linked` | 25,743 | 0 | 0 | 0 | 0 | 2 | 1,284 | 24,457 |
| `sqlite3.alone` | 1,595 | 0 | 0 | 0 | 0 | 111 | 48 | 1,436 |
| `fmod.alone` | 1,537 | 0 | 0 | 1 | 0 | 63 | 142 | 1,331 |
| `libcocos2d.alone` | 762 | 1 | 0 | 0 | 0 | 176 | 1 | 584 |
| `rust_hard` | 179 | 0 | 0 | 1 | 0 | 8 | 0 | 170 |
| `c_sys_medium` | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| `cpp_hard` | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |

## 36 — Round 34

Frozen Rust commit on `master`: `b4a48761ef7334c942d5d760afb19f70818ffdec`.
Frozen sibling `../sat_solver` commit on `main`: `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`).
Schema / QIDX: V21 / v6 (strict single-version cutover; zero V20 legacy shims).
Release `custom-ir` SHA-256:
`4e9dea58a7ee7dcfdda5e83299b6c39904dc3069a8cdeb5b11d8f10d481af74b`.
Round 33 baseline `custom-ir` SHA-256 (`0f5e5b29d3`):
`d859eae00fa321133e09ef6d049b76c66269a7014de06a4d97796f305689080c`.
Verified non-PE evidence archive:
`/home/dennis/.cache/custom_ir-round34-b4a48761ef-evidence.tar.gz`
(5,332,078 bytes; SHA-256
`b824c6590662518309f5827d562ba36fdb5c7ab95724b07abf666d2294034b5c`; 14 regular
files, 11 approved non-PE indexes + `cert_summary.md` +
`r34_evaluation_summary.md` + `contents.sha256`; fresh extraction checksum check
exit 0).
All certification workloads ran under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0` (total sweep
`1,435.39 s`, exit `0`, including full paired cold and warm reusable A/B).
Quiet-host `j12` builds, all 8 cold/warm reuse pairs, and all 6 paired A/B
comparisons ran serially; `j4` (3-way) and `j1` (6-way) scaling determinism
passes ran concurrently across independent targets.

### Scaling (`j1` / `j4` / `j12`)

All 39/39 pairwise comparisons matched byte for byte (`j1 == j4 == j12`).

| Target | j1 s / KiB (6-way) | j4 s / KiB (3-way) | j12 s / KiB (serial) | Bytes | Functions | Failures |
| --- | --- | --- | --- | ---: | ---: | ---: |
| zlib1.alone | 6.58 / 204,996 | 2.68 / 298,764 | 1.45 / 609,096 | 210,071 | 185 | 0 |
| sqlite3.alone | 77.89 / 455,224 | 28.65 / 895,436 | 15.29 / 2,535,192 | 1,800,124 | 1,611 | 0 |
| fmod.alone | 245.18 / 1,361,332 | 77.25 / 1,733,916 | 24.29 / 3,167,676 | 4,743,314 | 3,880 | 2 |
| libcocos2d.alone | 34.43 / 859,488 | 9.66 / 1,121,832 | 4.07 / 1,389,348 | 11,005,659 | 5,360 | 0 |
| libcocos2d.linked | 27.98 / 866,784 | 8.62 / 1,133,420 | 4.17 / 1,511,408 | 11,069,340 | 5,360 | 0 |
| libExtensions.alone | 1.96 / 90,244 | 0.60 / 136,956 | 0.34 / 202,792 | 837,945 | 1,024 | 0 |
| libExtensions.linked | 3.38 / 305,536 | 1.93 / 336,684 | 1.62 / 409,940 | 1,825,887 | 1,024 | 0 |
| GeometryDash.alone | 267.06 / 1,155,828 | 88.37 / 1,838,760 | 32.71 / 3,323,224 | 7,043,198 | 15,983 | 2 |
| GeometryDash.linked | 333.01 / 1,568,696 | 103.27 / 2,019,292 | 45.38 / 3,397,456 | 7,286,764 | 15,983 | 2 |
| cpp_hard | 0.19 / 43,028 | 0.10 / 48,524 | 0.07 / 62,772 | 20,306 | 103 | 0 |
| rust_hard | 31.38 / 316,524 | 13.70 / 543,892 | 8.01 / 1,016,912 | 252,370 | 621 | 0 |
| emerald | 83.45 / 737,296 | 25.72 / 961,520 | 8.71 / 1,792,596 | 4,339,618 | 15,913 | 0 |
| sm64-default | 33.18 / 374,672 | 10.79 / 766,624 | 4.45 / 1,466,592 | 699,184 | 2,301 | 0 |

### Synthetic determinism (`j1` vs `j12`)

All 7/7 pairs matched byte for byte; 14/14 scorecards had zero failures (`obf_easy/medium/hard`, `c_sys_easy/medium/hard`, `abi_hard`).

### Cold and warm SCC reuse (`--jobs 12`, serial)

All 8/8 cold/warm pairs matched byte for byte with `reuse_fallback: false` and **0 warm misses** (`41,679` reused SCCs total).

| Target | Cold s / KiB | Warm s / KiB | Bytes | Warm reused / reanalyzed SCCs |
| --- | --- | --- | ---: | ---: |
| rust_hard | 9.42 / 1,219,576 | 1.33 / 365,288 | 736,066 | 577 / 0 |
| cpp_hard | 0.08 / 63,596 | 0.04 / 47,292 | 63,094 | 103 / 0 |
| sqlite3.alone | 16.46 / 2,518,596 | 1.53 / 634,880 | 4,705,168 | 1,466 / 0 |
| libcocos2d.alone | 4.80 / 1,661,628 | 2.98 / 924,512 | 22,909,773 | 5,352 / 0 |
| c_sys_hard | 0.01 / 29,648 | 0.01 / 27,452 | 10,655 | 18 / 0 |
| emerald | 12.08 / 1,767,256 | 3.37 / 788,436 | 12,913,129 | 15,903 / 0 |
| sm64-default | 4.11 / 1,404,316 | 0.94 / 603,876 | 2,064,826 | 2,300 / 0 |
| GeometryDash.linked | 49.00 / 3,538,636 | 17.05 / 1,484,932 | 18,559,654 | 15,960 / 0 |

### Paired A/B vs Round 33 `0f5e5b29d3` (`--jobs 12`, serial)

| Target | R33 Cold s / KiB | R34 Cold s / KiB | Cold Wall Δ / RSS Δ | R33 Warm s / KiB | R34 Warm s / KiB | Warm Wall Δ / RSS Δ | Scorecard totals Δ (R34 − R33) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| libcocos2d.alone | 4.80 / 1,643,160 | 4.81 / 1,631,912 | +0.2% / -0.7% | 2.97 / 930,920 | 2.97 / 921,628 | +0.0% / -1.0% | `open_indirect` 762→763, `partial_indirect` 2,153→2,152 |
| sqlite3.alone | 16.07 / 2,569,104 | 16.35 / 2,712,336 | +1.7% / +5.6% | 1.44 / 526,832 | 1.50 / 691,472 | +4.2% / +31.3% | `open_indirect` 1,595→2,436, `partial_indirect` 890→49 |
| rust_hard | 8.36 / 1,081,784 | 8.20 / 1,058,396 | -1.9% / -2.2% | 1.04 / 363,088 | 1.15 / 371,412 | +10.6% / +2.3% | `open_indirect` 179→180, `partial_indirect` 162→161 |
| cpp_hard | 0.08 / 63,000 | 0.08 / 63,564 | +0.0% / +0.9% | 0.03 / 46,524 | 0.04 / 48,312 | +33.3% / +3.8% | unchanged |
| GeometryDash.linked | 50.69 / 3,559,468 | 49.75 / 3,410,084 | -1.9% / -4.2% | 18.69 / 1,453,136 | 19.31 / 1,549,188 | +3.3% / +6.6% | `corroborated_slots` 8,883→8,895, `open_indirect` 25,743→25,731, `partial_indirect` 8,918→8,930 |
| emerald | 12.11 / 1,716,036 | 12.92 / 1,801,200 | +6.7% / +5.0% | 3.28 / 780,364 | 3.70 / 788,488 | +12.8% / +1.0% | unchanged |

### Round 34 7-binary `--open-breakdown` census (`30,664` open sites; `+834` net vs R33)

| Binary | Open | A | P | C | X | M | L | O |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `GeometryDash.linked` | 25,731 | 0 | 0 | 0 | 0 | 2 | 1,284 | 24,445 |
| `sqlite3.alone` | 2,436 | 0 | 0 | 0 | 0 | 952 | 48 | 1,436 |
| `fmod.alone` | 1,540 | 0 | 0 | 1 | 0 | 63 | 142 | 1,334 |
| `libcocos2d.alone` | 763 | 1 | 0 | 0 | 0 | 177 | 1 | 584 |
| `rust_hard` | 180 | 0 | 0 | 1 | 0 | 9 | 0 | 170 |
| `c_sys_medium` | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| `cpp_hard` | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |

## 37 — Round 35

Frozen Rust commit: `46a619df1d78b8c8bf4fda38b284f2b877e98f0d` (`target/release/custom-ir` SHA-256 `b6d77116db503aeb3848565e19714a3ccde35b3a7b5a70f557032ecfc909eae4`), Schema V22 + QIDX v7, pinned `../sat_solver` `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`, quiet host under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

### Scaling determinism (`j1` == `j4` == `j12`, 39/39 byte-identical)

All 13/13 real targets matched byte for byte across `--jobs 1`, `--jobs 4`, and `--jobs 12`.

| Target | Functions | Failures | Index bytes | `open_indirect` | `partial_indirect` | `flow_sites` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| zlib1.alone | 185 | 0 | 225,713 | 63 | 1 | 0 |
| sqlite3.alone | 1,611 | 0 | 1,958,037 | 2,436 | 49 | 0 |
| fmod.alone | 3,880 | 2 | 4,999,223 | 1,540 | 435 | 3 |
| libcocos2d.alone | 5,360 | 0 | 11,394,891 | 763 | 2,155 | 0 |
| libcocos2d.linked | 5,360 | 0 | 11,462,775 | 763 | 2,155 | 0 |
| libExtensions.alone | 1,024 | 0 | 883,290 | 358 | 526 | 166 |
| libExtensions.linked | 1,024 | 0 | 1,875,062 | 358 | 526 | 164 |
| GeometryDash.alone | 15,934 | 2 | 8,661,236 | 25,670 | 8,866 | 5,171 |
| GeometryDash.linked | 15,934 | 2 | 8,832,998 | 25,643 | 8,874 | 5,179 |
| cpp_hard | 100 | 0 | 24,812 | 9 | 14 | 0 |
| rust_hard | 621 | 0 | 306,716 | 180 | 161 | 0 |
| emerald | 15,913 | 0 | 5,183,722 | 845 | 317 | 0 |
| sm64-default | 2,301 | 0 | 794,012 | 328 | 0 | 0 |

### Synthetic determinism (`j1` vs `j12`)

All 7/7 pairs matched byte for byte; 14/14 scorecards had zero failures (`obf_easy/medium/hard`, `c_sys_easy/medium/hard`, `abi_hard`).

### Cold and warm SCC reuse (`--jobs 12`, serial)

All 8/8 cold/warm pairs matched byte for byte with `reuse_fallback: false` and **0 warm misses** (`41,627` reused SCCs total).

| Target | Cold s / KiB | Warm s / KiB | Bytes | Warm reused / reanalyzed SCCs |
| --- | --- | --- | ---: | ---: |
| rust_hard | 7.58 / 1,140,648 | 0.92 / 360,996 | 847,488 | 577 / 0 |
| cpp_hard | 0.07 / 65,032 | 0.03 / 51,300 | 70,805 | 100 / 0 |
| sqlite3.alone | 14.86 / 2,604,224 | 1.36 / 523,528 | 5,055,667 | 1,466 / 0 |
| libcocos2d.alone | 4.48 / 1,604,276 | 2.86 / 945,208 | 23,816,302 | 5,352 / 0 |
| c_sys_hard | 0.04 / 47,840 | 0.01 / 47,840 | 11,371 | 18 / 0 |
| emerald | 11.65 / 1,696,900 | 3.52 / 855,200 | 14,715,808 | 15,903 / 0 |
| sm64-default | 3.91 / 1,582,772 | 0.94 / 721,024 | 2,265,287 | 2,300 / 0 |
| GeometryDash.linked | 43.82 / 3,487,548 | 15.41 / 1,639,076 | 21,657,662 | 15,911 / 0 |

### Paired A/B vs Round 34 `b4a4876` (`--jobs 12`, serial)

| Target | R34 Cold s / KiB | R35 Cold s / KiB | Cold Wall Δ / RSS Δ | R34 Warm s / KiB | R35 Warm s / KiB | Warm Wall Δ / RSS Δ | Scorecard totals Δ (R35 − R34) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| libcocos2d.alone | 4.40 / 1,658,080 | 4.49 / 1,602,640 | +2.0% / -3.3% | 2.87 / 918,100 | 2.90 / 955,784 | +1.0% / +4.1% | identical |
| sqlite3.alone | 15.06 / 2,609,484 | 14.86 / 2,517,136 | -1.3% / -3.5% | 1.50 / 667,484 | 1.43 / 528,528 | -4.7% / -20.8% | identical |
| rust_hard | 7.58 / 1,148,800 | 7.57 / 1,018,756 | -0.1% / -11.3% | 0.92 / 369,316 | 0.98 / 369,168 | +6.5% / -0.0% | identical |
| cpp_hard | 0.07 / 64,596 | 0.07 / 64,592 | +0.0% / -0.0% | 0.03 / 47,956 | 0.03 / 50,560 | +0.0% / +5.4% | sound tail-call boundary tightening (`resolved_calls` 218→211, `unknown_call` 87→84) |
| GeometryDash.linked | 43.51 / 3,531,896 | 43.52 / 3,715,176 | +0.0% / +5.2% | 15.17 / 1,517,032 | 15.43 / 1,595,672 | +1.7% / +5.2% | identical (`flow_sites` 5,179→5,179) |
| emerald | 11.53 / 1,732,260 | 11.70 / 1,866,452 | +1.5% / +7.7% | 3.22 / 785,620 | 3.50 / 855,780 | +8.7% / +8.9% | `resolved_calls` 53,228→53,227 |

### Paired Opt-In `win64.jsonl` Runtime-Pack A/B vs Round 34 `b4a4876` (`--jobs 12`)

| Target + `win64.jsonl` | R34 Cold s / KiB | R35 Cold s / KiB | R34 → R35 Warm s | R34 → R35 `open_indirect` | R34 → R35 `partial_indirect` | R34 → R35 `flow_sites` | R35 Warm Reused |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: |
| sqlite3.alone | 16.74 / 2,704,860 | 16.54 / 2,694,760 | 1.24 → 1.26 | 2,436 → 2,436 | 49 → 49 | 0 → 0 | 1,474 / 0 |
| fmod.alone | 23.22 / 3,185,624 | 23.33 / 3,276,780 | 3.41 → 3.41 | 1,543 → 1,543 | 432 → 432 | 0 → 0 | 3,818 / 0 |
| libcocos2d.linked | 6.43 / 2,038,912 | 7.15 / 2,153,260 | 2.13 → 2.82 | 763 → 763 | 2,154 → 2,154 | 0 → 0 | 5,372 / 0 |
| libExtensions.linked | 1.23 / 428,976 | 1.26 / 440,996 | 1.10 → 1.20 | 560 → 366 (-194) | 324 → 518 (+194) | 0 → 156 | 1,039 / 0 |
| GeometryDash.linked | 52.45 / 3,743,744 | 65.21 / 3,673,492 | 13.27 → 26.37 | 30,866 → 25,903 (-4,963) | 3,648 → 8,614 (+4,966) | 0 → 4,918 | 15,931 / 0 |

### Round 35 7-binary `--open-breakdown` census (`30,576` open sites; `-88` net vs R34)

| Binary | Open | A | P | C | X | M | L | O |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `GeometryDash.linked` | 25,643 | 0 | 0 | 0 | 0 | 2 | 1,401 | 24,240 |
| `sqlite3.alone` | 2,436 | 0 | 0 | 0 | 0 | 952 | 48 | 1,436 |
| `fmod.alone` | 1,540 | 0 | 0 | 1 | 0 | 63 | 142 | 1,334 |
| `libcocos2d.alone` | 763 | 1 | 0 | 0 | 0 | 177 | 1 | 584 |
| `rust_hard` | 180 | 0 | 0 | 1 | 0 | 9 | 0 | 170 |
| `c_sys_medium` | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| `cpp_hard` | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |

## 38 — Round 36

Frozen Rust commit: `eb9bd4cac0c1bbeb989bfd087e889b09bc87769f` (`target/release/custom-ir` SHA-256 `164eaaa2e2f2b7f68c93bff6927c37da06c8db454b3f806ff5b1afdffc188357`), Schema V23 + QIDX v8, pinned `../sat_solver` `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`, quiet host under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

### Scaling determinism (`j1` == `j4` == `j12`, 39/39 byte-identical)

All 13/13 real targets matched byte for byte across `--jobs 1` (6-way), `--jobs 4` (3-way), and `--jobs 12` (serial).

| Target | j1 s / KiB (6-way) | j4 s / KiB (3-way) | j12 s / KiB (serial) | Bytes | Functions | Failures | `open_indirect` | `partial_indirect` | `flow_sites` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| zlib1.alone | 6.46 / 210,128 | 2.21 / 335,984 | 1.47 / 559,956 | 248,502 | 185 | 0 | 63 | 1 | 0 |
| sqlite3.alone | 75.67 / 475,356 | 27.57 / 960,080 | 15.18 / 2,578,852 | 2,699,401 | 1,611 | 0 | 1,595 | 890 | 841 |
| fmod.alone | 238.35 / 1,397,628 | 72.09 / 1,749,840 | 24.37 / 3,202,604 | 5,903,026 | 3,880 | 2 | 1,540 | 435 | 3 |
| libcocos2d.alone | 33.96 / 902,308 | 10.03 / 1,140,396 | 4.39 / 1,451,852 | 12,135,092 | 5,360 | 0 | 739 | 2,143 | 0 |
| libcocos2d.linked | 32.88 / 908,216 | 8.55 / 1,186,388 | 4.47 / 1,516,196 | 12,174,405 | 5,360 | 0 | 739 | 2,143 | 0 |
| libExtensions.alone | 1.99 / 93,188 | 0.66 / 147,252 | 0.38 / 220,508 | 973,921 | 1,025 | 0 | 357 | 527 | 167 |
| libExtensions.linked | 3.96 / 330,660 | 2.14 / 353,016 | 1.88 / 431,180 | 1,934,963 | 1,025 | 0 | 357 | 527 | 165 |
| GeometryDash.alone | 253.75 / 1,333,532 | 82.27 / 1,910,344 | 32.16 / 3,486,376 | 13,983,861 | 15,925 | 2 | 25,668 | 8,868 | 5,173 |
| GeometryDash.linked | 319.57 / 1,486,604 | 96.34 / 2,058,808 | 43.47 / 3,396,244 | 11,647,711 | 15,925 | 2 | 25,641 | 8,876 | 5,181 |
| cpp_hard | 0.19 / 46,204 | 0.09 / 50,988 | 0.07 / 65,016 | 32,431 | 100 | 0 | 9 | 14 | 0 |
| rust_hard | 30.28 / 323,572 | 12.20 / 586,916 | 7.50 / 1,266,896 | 488,884 | 621 | 0 | 163 | 162 | 1 |
| emerald | 93.80 / 964,004 | 27.92 / 1,255,348 | 11.70 / 2,040,100 | 9,665,493 | 15,913 | 0 | 845 | 317 | 0 |
| sm64-default | 32.46 / 390,752 | 8.86 / 865,472 | 4.03 / 1,542,264 | 1,210,355 | 2,301 | 0 | 328 | 0 | 0 |

### Synthetic determinism (`j1` vs `j12`)

All 7/7 pairs matched byte for byte; 14/14 scorecards had zero failures (`obf_easy/medium/hard`, `c_sys_easy/medium/hard`, `abi_hard`).

### Cold and warm SCC reuse (`--jobs 12`, serial)

All 8/8 cold/warm pairs matched byte for byte with `reuse_fallback: false` and **0 warm misses** (`41,618` reused SCCs total).

| Target | Cold s / KiB | Warm s / KiB | Bytes | Warm reused / reanalyzed SCCs |
| --- | ---: | ---: | ---: | ---: |
| rust_hard | 7.68 / 1,289,756 | 1.03 / 386,820 | 1,229,100 | 577 / 0 |
| cpp_hard | 0.08 / 67,668 | 0.05 / 52,320 | 95,397 | 100 / 0 |
| sqlite3.alone | 15.52 / 2,575,256 | 2.51 / 657,952 | 6,489,256 | 1,466 / 0 |
| libcocos2d.alone | 6.90 / 1,735,252 | 6.63 / 999,040 | 25,929,322 | 5,352 / 0 |
| c_sys_hard | 0.01 / 33,652 | 0.01 / 30,488 | 14,604 | 18 / 0 |
| emerald | 17.08 / 2,117,360 | 8.70 / 1,121,208 | 23,082,077 | 15,903 / 0 |
| sm64-default | 4.43 / 1,501,308 | 1.56 / 439,116 | 3,266,207 | 2,300 / 0 |
| GeometryDash.linked | 49.44 / 3,599,020 | 19.94 / 1,695,276 | 27,320,562 | 15,902 / 0 |

### Paired A/B vs Round 35 `46a619d` (`--jobs 12`, serial)

| Target | R35 Cold s | R36 Cold s | Cold Δ | R35 Warm s | R36 Warm s | Scorecard totals Δ (R36 − R35) |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| libcocos2d.alone | 4.63 | 6.43 | +38.9% | 3.01 | 6.61 | `open_indirect` 763→739 (-24), `closed_indirect` 2,218→2,230 (+12), `partial_indirect` 2,155→2,143 |
| sqlite3.alone | 15.88 | 15.61 | -1.7% | 1.46 | 2.52 | `open_indirect` **2,436→1,595 (-841, -34.5%)**, `partial_indirect` 49→890, `flow_sites` 0→841, `out_writes` 15→16 |
| rust_hard | 7.82 | 7.79 | -0.4% | 1.01 | 1.05 | `open_indirect` **180→163 (-17, -9.4%)**, `partial_indirect` 161→162, `flow_sites` 0→1, `closed_indirect` 1,635→1,634 (ELF section tightening on `rust_eh_personality`) |
| cpp_hard | 0.07 | 0.08 | +14.3% | 0.03 | 0.05 | identical (3 secondary-base vtable installations recovered at `+24`) |
| GeometryDash.linked | 46.52 | 47.91 | +3.0% | 16.16 | 19.62 | `open_indirect` 25,643→25,641 (-2), `partial_indirect` 8,874→8,876, `flow_sites` 5,179→5,181, `closed_indirect` 61,019→61,043 (+24) |
| emerald | 14.26 | 16.65 | +16.8% | 3.98 | 8.79 | identical (plus V23 `GlobalFootprint`, `FieldDep`, `ReturnRange`, `CallerRanges`) |

### Paired Opt-In `win64.jsonl` Runtime-Pack A/B vs Round 35 `46a619d` (`--jobs 12`, serial)

| Target + `win64.jsonl` | R35 Cold s / KiB | R36 Cold s / KiB | R35 → R36 Warm s | R35 → R36 `open_indirect` | R35 → R36 `partial_indirect` | R35 → R36 `flow_sites` | R36 Warm Reused |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| sqlite3.alone | 17.42 / 2,699,292 | 17.58 / 2,702,116 | 1.36 → 2.25 | 2,436 → 2,436 | 49 → 49 | 0 → 0 | 1,474 / 0 |
| fmod.alone | 24.00 / 3,152,176 | 24.85 / 3,364,552 | 3.47 → 5.49 | 1,543 → 1,543 | 432 → 432 | 0 → 0 | 3,818 / 0 |
| libcocos2d.linked | 7.28 / 2,170,160 | 8.69 / 2,171,280 | 2.92 → 5.61 | 763 → 739 (-24) | 2,154 → 2,142 | 0 → 0 | 5,372 / 0 |
| libExtensions.linked | 1.33 / 465,624 | 2.46 / 458,264 | 1.21 → 2.51 | 366 → 365 (-1) | 518 → 519 | 156 → 157 | 1,040 / 0 |
| GeometryDash.linked | 69.59 / 3,651,632 | 68.96 / 4,016,672 | 26.67 → 31.09 | 25,903 → 25,903 | 8,614 → 8,614 | 4,918 → 4,918 | 15,920 / 0 |

### Round 36 7-binary `--open-breakdown` census (`29,692` open sites; `-884` net vs R35)

| Binary | Open | A | P | C | X | M | L | O |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `GeometryDash.linked` | 25,641 | 0 | 0 | 0 | 0 | 2 | 1,401 | 24,238 |
| `sqlite3.alone` | 1,595 | 0 | 0 | 0 | 0 | 111 | 48 | 1,436 |
| `fmod.alone` | 1,540 | 0 | 0 | 1 | 0 | 63 | 142 | 1,334 |
| `libcocos2d.alone` | 739 | 1 | 0 | 0 | 0 | 177 | 1 | 560 |
| `rust_hard` | 163 | 0 | 0 | 1 | 0 | 8 | 0 | 154 |
| `c_sys_medium` | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| `cpp_hard` | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |

## 39 — Round 37

Frozen Rust commit: `6a18f3e3d6691c20d37649097def0d62115caa33` (`target/release/custom-ir` SHA-256 `b0d173411ec55f34672e9ed86ae3c0f77264eb60990ab358669bab06b2b6a79e`), Schema V24 + QIDX v9, pinned `../sat_solver` `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`, quiet host under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

### Scaling determinism (`j1 == j4 == j12`, 39/39 byte-identical)

All 13/13 real targets matched byte-for-byte across `--jobs 1` (6-way), `--jobs 4` (3-way), and `--jobs 12` (serial).

| Target | j1 s / KiB (6-way) | j4 s / KiB (3-way) | j12 s / KiB (serial) | Bytes | Functions | Failures | `open_indirect` | `partial_indirect` | `flow_sites` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| zlib1.alone | 6.34 / 210,840 | 2.54 / 334,192 | 1.42 / 591,624 | 240,165 | 185 | 0 | 63 | 1 | 0 |
| sqlite3.alone | 74.47 / 488,876 | 27.17 / 990,504 | 14.45 / 2,584,472 | 2,370,326 | 1,611 | 0 | 1,583 | 902 | 853 |
| fmod.alone | 228.70 / 1,411,416 | 71.29 / 1,751,184 | 23.25 / 3,223,924 | 5,404,581 | 3,880 | 0 | 1,534 | 441 | 9 |
| libcocos2d.alone | 34.00 / 905,844 | 9.38 / 1,161,756 | 4.14 / 1,446,296 | 11,773,247 | 5,360 | 0 | 732 | 2,147 | 7 |
| libExtensions.alone | 1.99 / 96,168 | 0.60 / 150,876 | 0.35 / 216,232 | 933,603 | 1,025 | 0 | 357 | 527 | 167 |
| GeometryDash.alone | 254.16 / 1,420,444 | 79.39 / 2,005,600 | 30.70 / 3,447,484 | 11,243,122 | 15,974 | 0 | 25,756 | 8,924 | 5,203 |
| cpp_hard | 0.18 / 45,692 | 0.07 / 52,732 | 0.07 / 67,296 | 25,698 | 100 | 0 | 9 | 39 | 0 |
| rust_hard | 30.42 / 343,168 | 12.45 / 596,712 | 7.55 / 1,115,136 | 333,710 | 621 | 0 | 163 | 1,633 | 1 |
| emerald | 83.25 / 912,276 | 22.91 / 1,190,352 | 8.95 / 1,819,064 | 7,258,329 | 15,913 | 0 | 845 | 317 | 0 |
| sm64-default | 31.23 / 393,396 | 8.77 / 810,132 | 3.75 / 1,524,900 | 1,080,336 | 2,301 | 0 | 328 | 0 | 0 |
| libcocos2d.linked | 26.19 / 910,512 | 8.33 / 1,202,912 | 4.11 / 1,535,500 | 11,832,899 | 5,360 | 0 | 732 | 2,147 | 7 |
| libExtensions.linked | 3.58 / 438,952 | 1.78 / 400,116 | 1.42 / 509,516 | 1,912,873 | 1,025 | 0 | 357 | 527 | 165 |
| GeometryDash.linked | 303.83 / 1,566,624 | 95.93 / 2,128,024 | 41.81 / 3,560,824 | 10,252,392 | 15,974 | 0 | 25,729 | 8,932 | 5,211 |

### Synthetic determinism (`j1 == j12`, 7/7 byte-identical, 0 failures)

| Target | j1 s | j12 s | Bytes | Failures |
| --- | ---: | ---: | ---: | ---: |
| obf_easy | 0.07 | 0.02 | 6,664 | 0 |
| obf_medium | 0.04 | 0.02 | 6,523 | 0 |
| obf_hard | 0.02 | 0.01 | 6,854 | 0 |
| c_sys_easy | 0.02 | 0.01 | 6,665 | 0 |
| c_sys_medium | 0.03 | 0.01 | 8,109 | 0 |
| c_sys_hard | 0.02 | 0.01 | 7,123 | 0 |
| abi_hard | 0.02 | 0.01 | 7,210 | 0 |

### Cold & warm SCC reuse (`--jobs 12`, serial; 8/8 byte-identical, `41,667` reused SCCs, 0 warm misses, `reuse_fallback: false`)

| Target | Cold s / KiB | Warm s / KiB | Reusable Bytes | Reused / Misses |
| --- | ---: | ---: | ---: | ---: |
| rust_hard | 7.43 / 998,000 | 0.80 / 335,672 | 658,840 | 577 / 0 |
| cpp_hard | 0.07 / 65,660 | 0.03 / 53,140 | 60,563 | 100 / 0 |
| sqlite3.alone | 14.65 / 2,576,176 | 1.26 / 666,852 | 3,648,419 | 1,466 / 0 |
| libcocos2d.alone | 4.59 / 1,687,876 | 2.31 / 1,192,928 | 15,993,277 | 5,352 / 0 |
| c_sys_hard | 0.01 / 33,728 | 0.01 / 33,000 | 12,845 | 18 / 0 |
| emerald | 11.96 / 1,891,180 | 3.55 / 1,258,572 | 13,585,626 | 15,903 / 0 |
| sm64-default | 3.89 / 1,411,348 | 0.95 / 427,036 | 2,065,836 | 2,300 / 0 |
| GeometryDash.linked | 41.98 / 3,732,452 | 12.76 / 2,075,532 | 19,618,429 | 15,951 / 0 |

### Paired A/B vs Round 36 baseline `2ac436e` (`--jobs 12`, serial)

| Target | R36 → R37 Cold s | Cold Δ | R36 → R37 Warm s | Warm Δ | R36 → R37 Reusable Bytes | Size Δ | Semantic Δ (R37 − R36) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| libcocos2d.alone | 6.13 → 4.64 | -24.3% | 6.40 → 2.35 | **-63.3%** | 25,929,295 → 15,993,277 | **-38.3%** | `open` 739→732 (**-7**), `partial` 2,140→2,147, `flow_sites` 0→7 |
| sqlite3.alone | 14.78 → 14.87 | +0.6% | 2.41 → 1.29 | **-46.5%** | 6,489,279 → 3,648,419 | **-43.8%** | `open` 1,595→1,583 (**-12**), `partial` 890→902, `flow_sites` 841→853 |
| fmod.alone | 23.92 → 23.37 | -2.3% | 5.41 → 3.04 | **-43.8%** | 14,134,592 → 7,364,766 | **-47.9%** | `open` 1,540→1,534 (**-6**), `partial` 435→441, `flow_sites` 3→9 |
| rust_hard | 7.43 → 7.40 | -0.4% | 0.99 → 0.83 | **-16.2%** | 1,229,181 → 658,840 | **-46.4%** | `open` 163→163, `closed` 1,634→163 / `partial` 162→1,633 (sound split-ELF GOT downgrade), `numeric_admitted` false→**true** |
| cpp_hard | 0.08 → 0.07 | -12.5% | 0.05 → 0.03 | -40.0% | 95,460 → 60,563 | **-36.6%** | `open` 9→9, `closed` 25→0 / `partial` 14→39 (sound split-ELF GOT downgrade), `numeric_admitted` false→**true** |
| GeometryDash.linked | 46.57 → 41.30 | **-11.3%** | 19.29 → 12.72 | **-34.1%** | 27,371,509 → 19,618,429 | **-28.3%** | `open` 25,726→25,726 (0 regressions), `flow_sites` 5,211→5,211 |
| emerald | 13.57 → 11.79 | **-13.1%** | 7.67 → 3.61 | **-52.9%** | 21,475,965 → 13,585,626 | **-36.7%** | `open` 845→845 (identical semantics, plain archive 9.67M→7.26M) |
| sm64-default | 4.13 → 3.86 | -6.5% | 1.46 → 0.93 | **-36.3%** | 3,266,246 → 2,065,836 | **-36.8%** | `open` 328→328 (identical semantics; `VerifiedBoot` ROM audit enabled) |

### Paired Opt-In `win64.jsonl` Runtime-Pack A/B vs Round 36 `2ac436e` (`--jobs 12`, serial)

| Target + `win64.jsonl` | R36 → R37 Warm s | Warm Δ | R36 → R37 `open_indirect` | R36 → R37 `partial_indirect` | R36 → R37 `flow_sites` | R37 Warm Reused |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| sqlite3.alone | 2.16 → 1.19 | **-44.9%** | 1,595 → 1,583 (**-12**) | 890 → 902 | 841 → 853 | 1,474 / 0 |
| fmod.alone | 5.38 → 3.10 | **-42.4%** | 1,543 → 1,537 (**-6**) | 432 → 438 | 0 → 6 | 3,818 / 0 |
| libcocos2d.linked | 5.42 → 2.73 | **-49.6%** | 739 → 732 (**-7**) | 2,139 → 2,146 | 0 → 7 | 5,372 / 0 |
| libExtensions.linked | 2.27 → 1.39 | **-38.8%** | 365 → 357 (**-8**) | 519 → 527 | 157 → 165 | 1,040 / 0 |
| GeometryDash.linked | — | — | 25,981 → 25,725 (**-256**) | 8,677 → 8,933 | 4,955 → 5,211 | 15,971 / 0 |

### Round 37 7-binary `--open-breakdown` census (`29,755` total; `-25` across `sqlite3`/`fmod`/`libcocos2d` vs. paired R36)

| Binary | Open | A | P | C | X | M | L | O |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `GeometryDash.linked` | 25,729 | 0 | 0 | 0 | 0 | 2 | 1,284 | 24,443 |
| `sqlite3.alone` | 1,583 | 0 | 0 | 0 | 0 | 110 | 48 | 1,425 |
| `fmod.alone` | 1,534 | 0 | 0 | 1 | 0 | 62 | 142 | 1,329 |
| `libcocos2d.alone` | 732 | 1 | 0 | 0 | 0 | 173 | 1 | 557 |
| `rust_hard` | 163 | 0 | 0 | 1 | 0 | 8 | 0 | 154 |
| `c_sys_medium` | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 5 |
| `cpp_hard` | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |

*(Note: `GeometryDash.linked` paired R36 `2ac436e` vs. R37 `6a18f3e` under identical `--index-exports` link flags is `25,726 → 25,726` profile / `25,729` scorecard; `local_blocker` dropped `1,401 → 1,284`.)*

### Round 37 dynamic-ELF numeric admission (`audit --arithmetic-anomalies`) & QIDX v9 latency

| Dynamic ELF | R36 `numeric_admitted` | R37 `numeric_admitted` | `range_inspections` | `return_ranges` | `div_zero_count` |
| --- | :---: | :---: | ---: | ---: | ---: |
| `c_sys_easy` | `false` | **`true`** | 0 | 1 | 0 |
| `c_sys_medium` | `false` | **`true`** | 0 | 1 | 0 |
| `c_sys_hard` | `false` | **`true`** | 0 | 0 | 0 |
| `cpp_hard` | `false` | **`true`** | 0 | 0 | 0 |
| `rust_hard` | `false` | **`true`** | 7 | 2 | 0 |

Targeted QIDX v9 query latency on `GeometryDash.linked` (`--function 0x140046310`): `--write-query-cache` `1,038.5 ms` (`112,514,354 B`), uncached `507.3 ms`, cached `198.8 ms` / `200.9 ms` (`2.55×` speedup).

## 40 - Round 38

Frozen Rust commit: `04c427030be5af8e1c54847dfb241738c2f51fb4` (`target/release/custom-ir` SHA-256 `03439cccce4f2397aa2e49422d9f8c1720aace143caa04868062bb827a8e6fbe`), Schema V24 + QIDX v9 frozen, pinned `../sat_solver` `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`, quiet host under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

### Determinism (`j1 == j12`, 15/15 byte-identical)

| Target | `j1` s | `j12` s | Plain Bytes | SHA-256 (12) | Match |
| --- | ---: | ---: | ---: | --- | :---: |
| `c_sys_easy` | 0.02 | 0.01 | 6,724 | `e2cf5b5f4acd` | `==` |
| `c_sys_medium` | 0.03 | 0.01 | 7,985 | `4da21ba20c46` | `==` |
| `c_sys_hard` | 0.02 | 0.01 | 7,193 | `eea4d7e93f06` | `==` |
| `cpp_hard` | 0.18 | 0.07 | 25,944 | `cbfa46207711` | `==` |
| `abi_hard` | 0.02 | 0.01 | 7,210 | `6ef5c1acc69d` | `==` |
| `obf_easy` | 0.03 | 0.02 | 6,699 | `6acde0ad03df` | `==` |
| `obf_medium` | 0.04 | 0.02 | 6,523 | `f7d81cda31b5` | `==` |
| `obf_hard` | 0.02 | 0.01 | 6,854 | `fcc0616a5b3e` | `==` |
| `rust_hard` | 25.68 | 7.29 | 337,603 | `060a55a55720` | `==` |
| `emerald` | 71.23 | 8.73 | 7,263,103 | `1eb3177777c6` | `==` |
| `sm64-default` | 25.22 | 3.80 | 1,084,624 | `575d50a3cccf` | `==` |
| `zlib1.alone` | 5.35 | 1.39 | 241,605 | `52fe5178cabc` | `==` |
| `libExtensions.alone` | 1.82 | 0.34 | 938,261 | `57e9cd49d43d` | `==` |
| `libcocos2d.alone` | 22.46 | 3.52 | 14,331,172 | `61400eb3eaf5` | `==` |
| `sqlite3.alone` | 61.19 | 14.79 | 2,384,589 | `4a3dcd2d3fd6` | `==` |

### Quiet-Host Paired R37 (`6a18f3e`) → R38 (`04c4270`) A/B & Cold/Warm Reuse (`--jobs 12`, serial)

| Target | R37 → R38 Cold s | R37 → R38 Warm s | Warm Reused / Misses | R37 → R38 Archive Bytes | Size Δ | `open_indirect` Δ | `partial` / `closed` / `MachineReturn` Δ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `zlib1.alone` | 1.41 → 1.42 | — | — | 240,165 → 241,605 | +0.6% | 63 → 63 (0) | `partial` 1→1, `closed` 94→94, `MR` 240→240 |
| `sqlite3.alone` | 15.51 → 15.09 | 1.25 → 1.27 | 1,466 / 0 | 3,648,440 → 3,672,723 | +0.7% | 1,583 → 1,584 (+1) | `partial` 902→896 (-6 sound budget veto), `closed` 91→91, `MR` 2,130→2,135 (**+5**) |
| `fmod.alone` | 24.32 → 24.25 | 3.15 → 3.00 | 3,841 / 0 | 7,364,963 → 7,412,480 | +0.7% | 1,534 → 1,533 (**-1**) | `partial` 441→441, `closed` 442→442, `MR` 3,733→3,735 (**+2**) |
| `libcocos2d.alone` | 4.74 → 4.65 | 2.39 → 2.81 | 5,352 / 0 | 15,992,619 → 19,734,571 | +23.4% | 732 → 671 (**-61**) | `partial` 2,147→2,147, `closed` 2,230→2,230, `MR` 5,473→5,534 (**+61**) |
| `libcocos2d.linked` | 4.19 → 3.54 | — | — | 11,832,899 → 14,383,019 | +21.6% | 732 → 671 (**-61**) | `partial` 2,147→2,147, `closed` 2,230→2,230, `MR` 5,473→5,534 (**+61**) |
| `libExtensions.linked` | 1.52 → 1.82 | — | — | 1,912,873 → 2,392,427 | +25.1% | 357 → 351 (**-6**) | `partial` 527→527, `closed` 1,608→1,608, `MR` 762→768 (**+6**) |
| `GeometryDash.linked` | 44.08 → 53.24 | 13.42 → 14.46 | 15,951 / 0 | 19,617,725 → 19,950,116 | +1.7% | 25,729 → 25,079 (**-650**) | `partial` 8,932→9,420 (**+488**), `closed` 61,173→61,173, `MR` 15,791→15,964 (**+173**) |
| `rust_hard` | 7.55 → 7.65 | 0.84 → 0.82 | 577 / 0 | 659,056 → 666,347 | +1.1% | 163 → 158 (**-5**) | `partial` 1,633→1,633, `closed` 163→164 (**+1**), `MR` 513→519 (**+6**) |
| `c_sys_easy` | 0.01 → 0.01 | — | — | 6,665 → 6,724 | +0.9% | 2 → 2 (0) | `partial` 1→1, `closed` 2→2, `MR` 27→27 |
| `c_sys_medium` | 0.01 → 0.01 | — | — | 8,109 → 7,985 | -1.5% | 5 → 3 (**-2**) | `partial` 9→9, `closed` 0→0, `MR` 21→23 (**+2**) |
| `cpp_hard` | 0.06 → 0.06 | — | — | 25,698 → 25,944 | +1.0% | 9 → 9 (0) | `partial` 39→39, `closed` 0→0, `MR` 60→60 |
| `emerald` | 12.31 → 12.26 | 3.79 → 3.76 | 15,903 / 0 | 13,585,972 → 13,590,412 | +0.0% | 845 → 784 (**-61**) | `partial` 317→317, `closed` 708→708, `MR` 15,202→15,263 (**+61**) |
| `sm64-default` | 4.01 → 4.07 | 0.95 → 0.95 | 2,300 / 0 | 2,065,673 → 2,074,065 | +0.4% | 328 → 323 (**-5**) | `partial` 0→0, `closed` 0→0, `MR` 2,165→2,170 (**+5**) |

*(Notes: GD cold `+20.8%` / warm `+7.7%` is concentrated in downstream `retypd` type synthesis (`189.5 → 243.7 s` CPU) and specialization (`370,222 → 396,862` nodes) proportionally driven by the `+488` newly recovered conditional call sites and `+173` returns, while lift/abstract CPU stayed flat (`60.5 / 56.4 s`). `libcocos2d` / `libExtensions` archive growth (`+23.4%` / `+25.1%`) comes from compact `factory-reject` / `return-site-encoding` diagnostics on C++ exported constructors and remains well below R36's `25.9 MB`.)*

### Soundness, `0xC3` Verification, CLI==MCP Parity & `trace-audit` v2

- **Per-site soundness across all 9 active corpora:** `0` lost `Exhaustive`, `0` `Open → Exhaustive`, `0` lost `MachineReturn`, `0` null budget tags.
- **Native `0xC3` verification:** **255/255** newly recovered x86-64 `MachineReturn` PCs map to byte `0xC3` (`173` GD, `61` Cocos, `6` Extensions, `6` rust_hard, `5` SQLite, `2` FMOD, `2` c_sys_medium), plus `+61` ARM/Thumb (`emerald`) and `+5` MIPS O32 (`sm64-default`) = **`+321`** total newly recovered returns.
- **CLI == MCP `--open-breakdown --by-loss` parity:** `3/3` byte-identical JSON & text (`rust_hard` `23,066 B` / `11,263 B`, `libcocos2d.alone` `36,743 B` / `14,788 B`, `c_sys_medium` `1,499 B` / `623 B`).
- **Dynamic-ELF numeric admission & `trace-audit` v2:** `5/5` ELFs `numeric_admitted: true` (`rust_hard` `7` ranges / `2` return ranges); `trace-audit` v2 `0` discrepancies, `0` ambiguous (`c_sys_easy` `10` closed, `c_sys_medium` `18` corroborated, `cpp_hard` `8` newly witnessed open, `rust_hard` `239` corroborated + `2` newly witnessed open).

## 41 — Round 39

Frozen Rust commit: `aea0e313346cdcfb5ff0b6fa36270ca77a1ad239` (`target/release/custom-ir` SHA-256 `2d817e3e878858425d92adc1bdab18be0ec5e0635dff0d178436f04d7d2635ce`), Schema V25 + QIDX v10 (clean single-version cutover), pinned `../sat_solver` `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`, quiet host under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

### Determinism (`j1 == j12`, 20/20 byte-identical)

| Target | `j1` s | `j12` s | Plain Bytes | SHA-256 (12) | Match |
| --- | ---: | ---: | ---: | --- | :---: |
| `c_sys_easy` | 0.02 | 0.01 | 6,635 | `4dc6246872cc` | `==` |
| `c_sys_medium` | 0.03 | 0.01 | 7,894 | `fc56d76bf9be` | `==` |
| `c_sys_hard` | 0.02 | 0.01 | 7,083 | `39fefd06dd53` | `==` |
| `cpp_hard` | 0.17 | 0.06 | 25,605 | `485e845c74da` | `==` |
| `abi_hard` | 0.02 | 0.01 | 7,128 | `c83dd85c954b` | `==` |
| `obf_easy` | 0.02 | 0.02 | 6,618 | `2e9575250d6b` | `==` |
| `obf_medium` | 0.04 | 0.02 | 6,435 | `bce42ae2a3c5` | `==` |
| `obf_hard` | 0.02 | 0.01 | 6,767 | `e7bc89251f3a` | `==` |
| `rust_hard` | 25.33 | 7.56 | 333,943 | `0136e0f9f118` | `==` |
| `emerald` | 73.09 | 8.65 | 7,236,616 | `f6fb4157caba` | `==` |
| `sm64-default` | 24.98 | 3.91 | 1,092,443 | `23625d11b617` | `==` |
| `zlib1.alone` | 5.22 | 1.44 | 240,781 | `6ca216c96b9c` | `==` |
| `sqlite3.alone` | 58.41 | 14.75 | 2,463,590 | `a83be52f68d1` | `==` |
| `fmod.alone` | 196.40 | 23.50 | 5,414,589 | `b064b14d7a34` | `==` |
| `libcocos2d.alone` | 21.90 | 3.43 | 14,435,294 | `3cb379b60d7b` | `==` |
| `libcocos2d.linked` | 21.95 | 3.51 | 14,487,478 | `61c50b8a432f` | `==` |
| `libExtensions.linked` | 4.20 | 1.76 | 2,416,351 | `a0fd8e5df957` | `==` |
| `GeometryDash.linked` | 362.02 | 49.09 | 10,975,701 | `e199a3251e57` | `==` |
| `libExtensions.linked+optin` | 4.20 | 1.75 | 2,418,379 | `d34f0bf38a38` | `==` |
| `GeometryDash.linked+optin` | 363.06 | 49.28 | 11,173,510 | `7098d2a40b20` | `==` |

### Quiet-Host Paired R38 (`04c4270`) → R39 (`aea0e31`) A/B & Cold/Warm Reuse (`--jobs 12`, Default Tier)

| Target | R38 → R39 Cold s | R38 → R39 Warm s | Warm Reused / Misses | R38 → R39 Plain Bytes | `open_indirect` Δ | `corroborated` / `exhaustive` / `MachineReturn` Δ |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `zlib1.alone` | 1.38 → 1.43 | — | — | 241,605 → 240,781 (-0.3%) | 63 → 63 (0) | `corr` 1→1, `exh` 94→94, `MR` 240→240 |
| `sqlite3.alone` | 14.42 → 14.93 | 1.24 → 1.25 | 1,470 / 0 | 2,384,589 → 2,463,590 (+3.3%) | 1,584 → 908 (**-676, -42.7%**) | `corr` 896→1,569 (**+673**), `exh` 91→93 (**+2**), `MR` 2,135→2,140 (**+5**) |
| `fmod.alone` | 23.54 → 23.63 | 3.05 → 3.11 | 3,841 / 0 | 5,435,959 → 5,414,589 (-0.4%) | 1,533 → 1,527 (**-6**) | `corr` 441→441, `exh` 442→442, `MR` 3,735→3,744 (**+9**) |
| `libcocos2d.alone` | 3.50 → 3.50 | 2.75 → 2.84 | 5,361 / 0 | 14,331,172 → 14,435,294 (+0.7%) | 671 → 670 (**-1**) | `corr` 2,147→2,147, `exh` 2,230→2,230, `MR` 5,534→5,536 (**+2**), `214` producers |
| `libcocos2d.linked` | 3.48 → 3.55 | — | — | 14,383,019 → 14,487,478 (+0.7%) | 671 → 670 (**-1**) | `corr` 2,147→2,147, `exh` 2,230→2,230, `MR` 5,534→5,536 (**+2**), `214` producers |
| `libExtensions.linked` | 1.76 → 1.77 | — | — | 2,392,427 → 2,416,351 (+1.0%) | 351 → 351 (0) | `corr` 527→525 (-2 sound tighten), `exh` 1,608→1,646 (**+38**), `MR` 768→770 (**+2**), `21` producers |
| `GeometryDash.linked` | 49.59 → 50.74 | 14.00 → 14.00 | 16,120 / 0 | 10,500,359 → 10,975,701 (+4.5%) | 25,079 → 24,858 (**-221**) | `corr` 9,420→9,622 (`+1,069` O→C installed, `-867` C→O sound tighten), `exh` 61,173→61,234 (**+61**), `MR` 15,964→16,014 (**+50**) |
| `rust_hard` | 7.34 → 7.70 | 0.80 → 0.78 | 577 / 0 | 337,603 → 333,943 (-1.1%) | 158 → 154 (**-4**) | `corr` 1,633→1,633, `exh` 164→164, `MR` 519→524 (**+5**) |
| `c_sys_easy` | 0.01 → 0.01 | — | — | 6,724 → 6,635 (-1.3%) | 2 → 2 (0) | `corr` 1→1, `exh` 2→2, `MR` 27→27 |
| `c_sys_medium` | 0.01 → 0.01 | — | — | 7,985 → 7,894 (-1.1%) | 3 → 3 (0) | `corr` 9→9, `exh` 0→0, `MR` 23→23 |
| `cpp_hard` | 0.07 → 0.07 | — | — | 25,944 → 25,605 (-1.3%) | 9 → 9 (0) | `corr` 39→39, `exh` 0→0, `MR` 60→60 |
| `emerald` | 9.11 → 9.21 | 3.75 → 3.69 | 15,903 / 0 | 7,263,103 → 7,236,616 (-0.4%) | 784 → 778 (**-6**) | `corr` 317→318 (**+1** `_call_via_rN`), `exh` 708→708, `MR` 15,263→15,268 (**+5**) |
| `sm64-default` | 4.03 → 4.14 | 0.92 → 1.11 | 2,300 / 0 | 1,084,626 → 1,092,443 (+0.7%) | 323 → 320 (**-3**) | `corr` 0→0, `exh` 0→0, `MR` 2,170→2,173 (**+3**), `no_diagnostic` **323 → 0** |

### Opt-In `--observed-vptr-stability` Tier (Separately Labeled, `--jobs 12`)

| Target | Cold s | Warm s (Reused / Misses) | Plain Bytes | `open_indirect` (vs R38) | `corroborated` (vs R38) | Installed / Opt-in Cond Sites |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `libExtensions.linked+optin` | 1.79 | — | 2,418,379 | 343 (**-8**) | 533 (`+8` O→C, `-2` C→O) | `8` / `8` |
| `GeometryDash.linked+optin` | 51.93 | 14.33 (`16,120` / 0) | 11,173,510 | 23,677 (**-1,402**) | 10,803 (`+2,234` O→C, `-851` C→O) | `2,445` / `1,181` |

### Soundness, MachineReturn Byte Verification, SM64 Diagnostics, CLI==MCP & `trace-audit` v2

- **Exact MachineReturn instruction verification (`81/81`):** `73/73` unique x86-64 PCs verified `0xC3` (`50` GD, `9` FMOD, `5` SQLite, `5` rust_hard, `2` Cocos, `2` Extensions), `5/5` Emerald ARM `1eff2fe1` / Thumb `7047`, and `3/3` SM64 MIPS O32 `03e00008` (`+81` unique newly recovered returns across all 3 ISAs; `0` lost `Exhaustive`, `0` lost `MachineReturn`).
- **SM64 `no_diagnostic -> 0`:** `323 -> 0`; all `320` open sites now attributed (`234` `unresolved_receiver`, `82` `unvalidated_table_prefix`, `3` `mutable_registration_lookup`, `1` `missing_caller_binding`).
- **CLI == MCP `--open-breakdown --by-loss` parity (`5/5`):** `sm64-default`, `sqlite3.alone` (64 KiB MCP cap verified), `rust_hard`, `c_sys_medium`, `emerald` all exact.
- **Live `trace-audit` v2 (`4/4`):** `0` discrepancies, `0` ambiguous (`c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open).

## 42 - Round 40

Frozen Rust commit: `bcf36a0ac302f49596d9b95c433c08d0bfbf8f4d` (`target/release/custom-ir` SHA-256 `5132ff1602a2fa71def8c199940187e9cca6b6a7b13ca480de94c94c04eb137d`), Schema V25 + QIDX v10 strictly frozen, pinned `../sat_solver` `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`, quiet host under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

### Determinism (`j1 == j12`, 21/21 byte-identical)

| Target | `j1` s | `j12` s | Plain Bytes | SHA-256 (12) | Match |
| --- | ---: | ---: | ---: | --- | --- |
| `c_sys_easy` | 0.02 | 0.01 | 6,635 | `4dc6246872cc` | `==` |
| `c_sys_medium` | 0.02 | 0.01 | 7,894 | `fc56d76bf9be` | `==` |
| `c_sys_hard` | 0.02 | 0.01 | 7,083 | `39fefd06dd53` | `==` |
| `cpp_hard` | 0.16 | 0.06 | 25,605 | `485e845c74da` | `==` |
| `abi_hard` | 0.02 | 0.01 | 7,128 | `c83dd85c954b` | `==` |
| `obf_easy` | 0.02 | 0.02 | 6,618 | `2e9575250d6b` | `==` |
| `obf_medium` | 0.04 | 0.02 | 6,435 | `bce42ae2a3c5` | `==` |
| `obf_hard` | 0.02 | 0.01 | 6,767 | `e7bc89251f3a` | `==` |
| `rust_hard` | 25.27 | 7.30 | 333,600 | `0b846e8f1458` | `==` |
| `emerald` | 70.92 | 9.04 | 7,236,616 | `f6fb4157caba` | `==` |
| `sm64-default` | 25.42 | 3.95 | 1,092,443 | `23625d11b617` | `==` |
| `zlib1.alone` | 5.31 | 1.43 | 240,807 | `48ca917df28e` | `==` |
| `sqlite3.alone` | 59.39 | 14.58 | 2,462,216 | `080a9d3205c6` | `==` |
| `fmod.alone` | 196.16 | 23.22 | 5,415,501 | `d4c985b5ae78` | `==` |
| `libcocos2d.alone` | 22.06 | 3.49 | 14,438,698 | `ba7e2625072b` | `==` |
| `libcocos2d.linked` | 22.04 | 3.53 | 14,491,232 | `32c7c539a05e` | `==` |
| `libExtensions.alone` | 1.81 | 0.35 | 956,360 | `16930b4cd42f` | `==` |
| `libExtensions.linked` | 4.22 | 1.80 | 2,416,331 | `c748266e5c76` | `==` |
| `GeometryDash.linked` | 365.95 | 50.16 | 10,975,840 | `71a4cac8f670` | `==` |
| `libExtensions.linked+optin` | 4.26 | 1.76 | 2,416,505 | `a4bc91ac0e0d` | `==` |
| `GeometryDash.linked+optin` | 366.93 | 49.42 | 11,194,107 | `6d072f6dc88c` | `==` |

### Quiet-Host Paired R39 (`aea0e31`) → R40 (`bcf36a0`) A/B & Cold/Warm Reuse (`--jobs 12`, Default Tier)

| Target | R39 → R40 Cold s | R39 → R40 Warm s | Warm Reused / Misses | R39 → R40 Plain Bytes | `open_indirect` Δ | `corroborated` / `exhaustive` / `MachineReturn` Δ |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `zlib1.alone` | 1.47 → 1.39 | — | — | 240,781 → 240,807 (+0.0%) | 63 → 62 (**-1**) | `corr` 1→2 (**+1**), `exh` 94→94, `MR` 240→240 |
| `sqlite3.alone` | 14.94 → 14.81 | 1.29 → 1.27 | 1,470 / 0 | 2,463,590 → 2,462,216 (-0.1%) | 908 → 772 (**-136, -15.0%**) | `corr` 1,569→1,705 (**+136**), `exh` 93→93, `MR` 2,140→2,140, CFG `W0` `3 -> 0` |
| `fmod.alone` | 23.89 → 24.39 | 3.14 → 3.28 | 3,841 / 0 | 5,414,589 → 5,415,501 (+0.0%) | 1,527 → 1,525 (**-2**) | `corr` 441→443 (**+2**), `exh` 442→442, `MR` 3,744→3,744, CFG `W0` **`62 -> 0`** |
| `libcocos2d.alone` | 4.19 → 4.50 | 2.95 → 3.02 | 5,361 / 0 | 14,435,294 → 14,438,698 (+0.0%) | 670 → 667 (**-3**) | `corr` 2,147→2,150 (**+3**), `exh` 2,230→2,230, `MR` 5,536→5,536 |
| `libcocos2d.linked` | 3.63 → 3.58 | — | — | 14,487,478 → 14,491,232 (+0.0%) | 670 → 667 (**-3**) | `corr` 2,147→2,150 (**+3**), `exh` 2,230→2,230, `MR` 5,536→5,536 |
| `libExtensions.alone` | 0.36 → 0.35 | — | — | — → 956,360 | 351 → 348 (**-3**) | `corr` 525→528 (**+3**), `exh` 1,646→1,646, `MR` 770→770 |
| `libExtensions.linked` | 1.80 → 1.79 | — | — | 2,416,351 → 2,416,331 (-0.0%) | 351 → 348 (**-3**) | `corr` 525→528 (**+3**), `exh` 1,646→1,646, `MR` 770→770 |
| `GeometryDash.linked` | 51.50 → 50.47 | 14.34 → 14.17 | 16,120 / 0 | 10,975,701 → 10,975,840 (+0.0%) | 24,858 → 24,859 (+1) | `corr` 9,622→9,621 (-1 sound R39 P2 R5 tighten), `exh` 61,234→61,234, `MR` 16,014→16,014 |
| `rust_hard` | 7.72 → 7.66 | 0.87 → 0.83 | 577 / 0 | 333,943 → 333,600 (-0.1%) | 154 → 126 (**-28, -18.2%**) | `corr` 1,633→1,661 (**+28**), `exh` 164→164, `MR` 524→524 |
| `c_sys_easy` | 0.01 → 0.01 | — | — | 6,635 → 6,635 (0.0%) | 2 → 2 (0) | `corr` 1→1, `exh` 2→2, `MR` 27→27 |
| `c_sys_medium` | 0.01 → 0.01 | — | — | 7,894 → 7,894 (0.0%) | 3 → 3 (0) | `corr` 9→9, `exh` 0→0, `MR` 23→23 |
| `cpp_hard` | 0.06 → 0.07 | — | — | 25,605 → 25,605 (0.0%) | 9 → 9 (0) | `corr` 39→39, `exh` 0→0, `MR` 60→60 |
| `emerald` | 12.45 → 12.12 | 3.65 → 3.69 | 15,903 / 0 | 7,236,616 → 7,236,616 (0.0%) | 778 → 778 (0) | `corr` 318→318, `exh` 708→708, `MR` 15,268→15,268 |
| `sm64-default` | 4.17 → 4.16 | 1.11 → 1.08 | 2,300 / 0 | 1,092,443 → 1,092,443 (0.0%) | 320 → 320 (0) | `corr` 0→0, `exh` 0→0, `MR` 2,173→2,173 |

### Opt-In `--observed-vptr-stability` Tier (Separately Labeled, `--jobs 12`)

| Target | R39 → R40 Cold s | R39 → R40 Warm s (Reused / Misses) | Plain Bytes | `open_indirect` (vs R39) | `corroborated` (vs R39) | Installed / Opt-in Cond Sites |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `libExtensions.linked+optin` | 1.77 → 1.80 | — | 2,416,505 | 343 → 348 (+5) | 533 → 528 (`+3` CFG, `-8` sound tighten) | `8 -> 0` / `8 -> 0` |
| `GeometryDash.linked+optin` | 51.14 → 51.32 | 14.55 → 14.44 (`16,120` / 0) | 11,194,107 | 23,677 → 23,470 (**-207**) | 10,803 → 11,010 (`+208` O→C, `-1` C→O) | `2,445 -> 2,653` / `1,181 -> 1,389` |

### Soundness, Disassembly Spot-Checks, B1–B5, CLI == MCP & `trace-audit` v2

- **Per-site soundness (`21/21`):** `0` lost `Exhaustive`, `0` unexpected `Open -> Exhaustive`, `0` lost `MachineReturn`.
- **Track 1B CFG dispatch (`W0 -> 0`):** `fmod` `0x180144488` `62 -> 0`, `sqlite3` `0x1800d0380` `3 -> 0`.
- **CLI == MCP parity (`5/5` + `explain_why`):** `--open-breakdown --by-loss` exact on `sm64-default`, `rust_hard`, `c_sys_medium`, `emerald`, `sqlite3.alone` (64 KiB cap); `explain_why` exact on `sm64-default` (`0xffffffff80246514`), `emerald` (`0X08122024/ctx1`), `fmod` (`0x1801205a4`); B5 `libcocos2d.dll+0xc1e90 (0x1800c1e90)` verified across `--callers`, `--function`, and `--format pseudo` (`--pseudo-strict` body parity untouched).
- **Live `trace-audit` v2 (`4/4`):** `0` discrepancies, `0` ambiguous (`c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open).

## 43 - Round 41

Frozen Rust commit: `67534d469d6e1ac54af93780dd06ace2b825f28e` (`target/release/custom-ir` SHA-256 `f74a6d9ce6a56cbbe8387a2da1285969affad745f7ed64eaadc31877f78e0a20`). Schema V25 + QIDX v10 strictly frozen (zero wire-format churn), pinned `../sat_solver` `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e`, quiet host under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

### Determinism (`j1 == j12`, 21/21 byte-identical — all 21/21 bit-for-bit identical to R40)

| Target | `j1` s | `j12` s | Plain Bytes | SHA-256 (12) | Match |
| --- | ---: | ---: | ---: | --- | --- |
| `c_sys_easy` | 0.02 | 0.01 | 6,635 | `4dc6246872cc` | `==` |
| `c_sys_medium` | 0.03 | 0.01 | 7,894 | `fc56d76bf9be` | `==` |
| `c_sys_hard` | 0.02 | 0.01 | 7,083 | `39fefd06dd53` | `==` |
| `cpp_hard` | 0.18 | 0.07 | 25,605 | `485e845c74da` | `==` |
| `abi_hard` | 0.03 | 0.01 | 7,128 | `c83dd85c954b` | `==` |
| `obf_easy` | 0.03 | 0.02 | 6,618 | `2e9575250d6b` | `==` |
| `obf_medium` | 0.04 | 0.02 | 6,435 | `bce42ae2a3c5` | `==` |
| `obf_hard` | 0.02 | 0.01 | 6,767 | `e7bc89251f3a` | `==` |
| `rust_hard` | 25.74 | 7.34 | 333,600 | `0b846e8f1458` | `==` |
| `emerald` | 73.32 | 9.10 | 7,236,616 | `f6fb4157caba` | `==` |
| `sm64-default` | 27.69 | 5.64 | 1,092,443 | `23625d11b617` | `==` |
| `zlib1.alone` | 5.83 | 1.43 | 240,807 | `48ca917df28e` | `==` |
| `sqlite3.alone` | 62.39 | 16.19 | 2,462,216 | `080a9d3205c6` | `==` |
| `fmod.alone` | 210.77 | 24.29 | 5,415,501 | `d4c985b5ae78` | `==` |
| `libcocos2d.alone` | 23.09 | 3.64 | 14,438,698 | `ba7e2625072b` | `==` |
| `libcocos2d.linked` | 22.98 | 3.53 | 14,491,232 | `32c7c539a05e` | `==` |
| `libExtensions.alone` | 1.90 | 0.39 | 956,360 | `16930b4cd42f` | `==` |
| `libExtensions.linked` | 4.51 | 1.84 | 2,416,331 | `c748266e5c76` | `==` |
| `GeometryDash.linked` | 388.42 | 50.84 | 10,975,840 | `71a4cac8f670` | `==` |
| `libExtensions.linked+optin` | 4.29 | 1.79 | 2,416,505 | `a4bc91ac0e0d` | `==` |
| `GeometryDash.linked+optin` | 375.74 | 58.67 | 11,194,107 | `6d072f6dc88c` | `==` |

### Quiet-Host Paired R40 (`bcf36a0`) → R41 (`67534d4`) A/B & Cold/Warm Reuse (`--jobs 12`)

| Target | R40 → R41 Cold s | R40 → R41 Warm s | Warm Reused / Misses | R40 → R41 Plain Bytes | `open` / `corr` / `exh` / `MR` Δ |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.02 → 0.01 | — | — | 6,635 → 6,635 (0.0%) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.03 → 0.01 | — | — | 7,894 → 7,894 (0.0%) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.01 → 0.01 | — | — | 7,083 → 7,083 (0.0%) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.07 → 0.07 | — | — | 25,605 → 25,605 (0.0%) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.02 → 0.01 | — | — | 7,128 → 7,128 (0.0%) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.03 → 0.02 | — | — | 6,618 → 6,618 (0.0%) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.04 → 0.03 | — | — | 6,435 → 6,435 (0.0%) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.02 → 0.02 | — | — | 6,767 → 6,767 (0.0%) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 8.37 → 8.08 | 0.81 → 0.84 | 577 / 0 | 333,600 → 333,600 (0.0%) | 126 / 1,661 / 164 / 524 (0 Δ) |
| `emerald` | 9.22 → 9.27 | 3.70 → 3.72 | 15,903 / 0 | 7,236,616 → 7,236,616 (0.0%) | 778 / 318 / 708 / 15,268 (0 Δ) |
| `sm64-default` | 4.05 → 4.23 | 1.19 → 1.19 | 2,300 / 0 | 1,092,443 → 1,092,443 (0.0%) | 320 / 0 / 0 / 2,173 (0 Δ) |
| `zlib1.alone` | 1.45 → 1.51 | — | — | 240,807 → 240,807 (0.0%) | 62 / 2 / 94 / 240 (0 Δ) |
| `sqlite3.alone` | 15.00 → 14.97 | 1.31 → 1.36 | 1,470 / 0 | 2,462,216 → 2,462,216 (0.0%) | 772 / 1,705 / 93 / 2,140 (0 Δ) |
| `fmod.alone` | 24.67 → 24.40 | 3.19 → 3.22 | 3,841 / 0 | 5,415,501 → 5,415,501 (0.0%) | 1,525 / 443 / 442 / 3,744 (0 Δ) |
| `libcocos2d.alone` | 3.69 → 3.72 | 4.06 → 3.74 | 5,361 / 0 | 14,438,698 → 14,438,698 (0.0%) | 667 / 2,150 / 2,230 / 5,536 (0 Δ) |
| `libcocos2d.linked` | 4.24 → 4.20 | — | — | 14,491,232 → 14,491,232 (0.0%) | 667 / 2,150 / 2,230 / 5,536 (0 Δ) |
| `libExtensions.alone` | 0.38 → 0.38 | — | — | 956,360 → 956,360 (0.0%) | 348 / 528 / 1,646 / 770 (0 Δ) |
| `libExtensions.linked` | 1.83 → 1.84 | — | — | 2,416,331 → 2,416,331 (0.0%) | 348 / 528 / 1,646 / 770 (0 Δ) |
| `GeometryDash.linked` | 53.51 → 51.76 | 14.23 → 14.22 | 16,120 / 0 | 10,975,840 → 10,975,840 (0.0%) | 24,859 / 9,621 / 61,234 / 16,014 (0 Δ) |
| `libExtensions.linked+optin` | 1.81 → 1.84 | — | — | 2,416,505 → 2,416,505 (0.0%) | 348 / 528 / 1,646 / 770 (0 Δ) |
| `GeometryDash.linked+optin` | 50.51 → 51.21 | 14.37 → 14.28 | 16,120 / 0 | 11,194,107 → 11,194,107 (0.0%) | 23,470 / 11,010 / 61,234 / 16,014 (0 Δ) |

### Track 2E Live Consumer-Contract Verification, CLI == MCP & `trace-audit` v2

- **1A (`sqlite3_value_dup`, `--view clean --index`):** Spurious `host observes state` `204 -> 0` (`10 -> 0` on `--max-functions 1`); 4-way `(canonical|clean) × (unindexed|indexed)` clean across `sqlite3_value_dup`, `Emerald::Task_ContinueTaskAfterMessagePrints`, and `SM64::jal_8024a85c`.
- **1B (`Emerald::Task_ContinueTaskAfterMessagePrints`):** Dead GBA CPSR flag writes `7 -> 0` across all 4 matrix cells.
- **1C (`obf_hard::op_add_mba`):** Compact `pseudo` and `--specialize` disclose `eval immutable mappings only; no synthetic import bytes`; `--pseudo-strict` SHA-256 parity `4/4` exact vs. R40 (`sqlite3_value_dup`, `emerald_task`, `obf_hard_mba`, `sm64_jal`).
- **2B (`Emerald::gBattleMons --offset +0x28 --field-deps`):** `8` exact/bounded hops + `7` `possible_unbounded` modular matches; CLI == MCP exact (text + JSON).
- **2C (`Emerald::Cmd_subattackerhpbydmg` `audit --blast-radius`):** `2/2` complete writes, `0` budget-interrupted, `work_truncated=false`, `71` overlaps (`2,113` readers), `0` duplicate rows (CLI == MCP exact: text `21,996 B`, JSON 64 KiB cap prefix of `151,141 B`); `--site 0x8056e94/ctx1` `1/1` complete / `22` overlaps (CLI == MCP exact).
- **2D (`PcSelector` & CLI ergonomics):** `why --site` round-trip CLI == MCP exact across all 3 ISAs (`0x5555555976ef/ctx0`, `0x800084e/ctx1`, `0xffffffff802a3e60/ctx0`); positional `n64 PATH == --n64 PATH` byte-identical; duplicate `--n64` rejected; `challenge` flat-memory leaf-`ret` reports `--private-stack` hint on `c_sys_easy::g_st_idle@0x4011e8`.
- **Live `trace-audit` v2 (`4/4`):** `0` discrepancies, `0` ambiguous (`c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open).

## 44 - Round 42

Frozen Rust commit: `169926e7eff7dbc5b67b8d9243bc372903263904` (`target/release/custom-ir` SHA-256 `a8b7dfe8dbaaa485208c61803dcea8f702a163534145320e8cac6c2cd1675fc4`). Clean single-version cutover to Schema V26 (`CURRENT_SCHEMA_VERSION = 26`) with QIDX v10 (`IRQIDX\x0a\0`) unchanged. Verified non-PE evidence archive: `/home/dennis/.cache/custom_ir-round42-169926e-evidence.tar.gz` (`8,839,614` bytes, SHA-256 `21118b9ca3b833ebf4ae6e93a4178cb2b95d653e73ca41c67d29c84a7a3c0dea`, 18/18 files OK, 0 PE files/indexes).

### Determinism (`j1 == j12`, 21/21 byte-identical)

| Target | `j1` s | `j12` s | Plain Bytes | SHA-256 (12) | Match |
| --- | ---: | ---: | ---: | --- | :---: |
| `c_sys_easy` | 0.02 | 0.01 | 6,639 | `d3beb6499347` | `==` |
| `c_sys_medium` | 0.02 | 0.01 | 7,894 | `3d037d0bbf8c` | `==` |
| `c_sys_hard` | 0.02 | 0.01 | 7,085 | `790c196d9b7b` | `==` |
| `cpp_hard` | 0.17 | 0.06 | 25,907 | `1156433df561` | `==` |
| `abi_hard` | 0.02 | 0.01 | 7,134 | `6e6c32e7dbc2` | `==` |
| `obf_easy` | 0.03 | 0.02 | 6,618 | `ccf1212d0927` | `==` |
| `obf_medium` | 0.04 | 0.02 | 6,435 | `266a77b61b2c` | `==` |
| `obf_hard` | 0.02 | 0.01 | 6,759 | `ef8f2b0c13ef` | `==` |
| `rust_hard` | 25.13 | 7.27 | 334,425 | `ffded07c4702` | `==` |
| `emerald` | 70.25 | 8.62 | 7,236,615 | `89e7b94953d4` | `==` |
| `sm64-default` (2,300 entries) | 25.31 | 4.00 | 1,092,438 | `520388999829` | `==` |
| `zlib1.alone` | 5.22 | 1.45 | 239,674 | `b70e66b6d668` | `==` |
| `sqlite3.alone` | 59.44 | 14.61 | 2,462,273 | `8a7b034252f9` | `==` |
| `fmod.alone` | 187.47 | 22.41 | 5,372,429 | `30a5e790e115` | `==` |
| `libcocos2d.alone` | 22.04 | 3.42 | 13,975,440 | `8b98fa5128fd` | `==` |
| `libcocos2d.linked` | 21.99 | 3.53 | 13,939,573 | `54cef4e66743` | `==` |
| `libExtensions.alone` | 1.79 | 0.34 | 912,383 | `f86f46607d90` | `==` |
| `libExtensions.linked` | 3.87 | 1.67 | 609,084 | `a79b1169fdbd` | `==` |
| `GeometryDash.linked` | 290.86 | 40.97 | 11,085,820 | `7d6fc1e8ce6d` | `==` |
| `libExtensions.linked+optin` | 3.84 | 1.64 | 609,155 | `53ba9b433a27` | `==` |
| `GeometryDash.linked+optin` | 289.62 | 42.52 | 11,310,273 | `8c2ce449ad41` | `==` |

### Quiet-Host Paired R41 (`67534d4`) → R42 (`169926e`) A/B & Cold/Warm Reuse (`--jobs 12`)

| Target | R41 → R42 Cold s | R42 Warm s (Reused / Misses) | R41 → R42 Plain Bytes | `open` / `corr` / `exh` / `MR` | `CallerRanges` Δ |
| --- | ---: | ---: | ---: | --- | --- |
| `c_sys_easy` | 0.01 → 0.01 | — | 6,635 → 6,639 (+0.1%) | 2 / 1 / 2 / 27 (0 Δ) | 12 → 12 |
| `c_sys_medium` | 0.01 → 0.01 | — | 7,894 → 7,894 (0.0%) | 3 / 9 / 0 / 23 (0 Δ) | 0 → 0 |
| `c_sys_hard` | 0.01 → 0.01 | — | 7,083 → 7,085 (+0.0%) | 5 / 2 / 0 / 24 (0 Δ) | 3 → 3 |
| `cpp_hard` | 0.07 → 0.07 | — | 25,605 → 25,907 (+1.2%) | 9 / 39 / 0 / 60 (0 Δ) | 0 → 0 |
| `abi_hard` | 0.01 → 0.01 | — | 7,128 → 7,134 (+0.1%) | 3 / 1 / 0 / 22 (0 Δ) | 5 → 5 |
| `obf_easy` | 0.02 → 0.02 | — | 6,618 → 6,618 (0.0%) | 2 / 2 / 0 / 19 (0 Δ) | 0 → 0 |
| `obf_medium` | 0.02 → 0.02 | — | 6,435 → 6,435 (0.0%) | 3 / 2 / 2 / 20 (0 Δ) | 0 → 0 |
| `obf_hard` | 0.01 → 0.01 | — | 6,767 → 6,759 (-0.1%) | 3 / 1 / 1 / 27 (0 Δ) | 3 → 3 |
| `rust_hard` | 7.27 → 7.45 | 0.81 (577 / 0) | 333,600 → 334,425 (+0.2%) | 126 / 1,661 / 164 / 524 (0 Δ) | 20 → 20 |
| `emerald` | 8.87 → 8.70 | 3.63 (15,903 / 0) | 7,236,616 → 7,236,615 (-0.0%) | 778 / 318 / 708 / 15,268 (0 Δ) | 3,492 → 3,492 |
| `sm64-default` | 3.98 → 4.02 | 1.06 (2,300 / 0) | 1,092,443 → 1,092,438 (-0.0%) | 320 / 0 / 0 / 2,173 (0 Δ) | 1,090 → 1,090 |
| `zlib1.alone` | 1.48 → 1.42 | — | 240,807 → 239,674 (-0.5%) | 62 / 2 / 94 / 240 (0 Δ) | 55 → 55 |
| `sqlite3.alone` | 14.80 → 14.57 | 1.29 (1,470 / 0) | 2,462,216 → 2,462,273 (+0.0%) | 772 / 1,705 / 93 / 2,140 (0 Δ) | 519 → 519 |
| `fmod.alone` | 23.48 → 22.30 | 3.11 (3,841 / 0) | 5,415,501 → 5,372,429 (-0.8%) | 1,525 / 443 / 442 / 3,744 (0 Δ) | 861 → 858 (-3) |
| `libcocos2d.alone` | 3.47 → 3.45 | 2.89 (5,361 / 0) | 14,438,698 → 13,975,440 (-3.2%) | 667 / 2,150 / 2,230 / 5,536 (0 Δ) | 617 → 586 (-31) |
| `libcocos2d.linked` | 3.51 → 3.46 | — | 14,491,232 → 13,939,573 (-3.8%) | 667 / 2,150 / 2,230 / 5,536 (0 Δ) | 590 → 585 (-5) |
| `libExtensions.alone` | 0.33 → 0.33 | — | 956,360 → 912,383 (-4.6%) | 348 / 528 / 1,646 / 770 (0 Δ) | 55 → 55 |
| `libExtensions.linked` | 1.80 → 1.67 | — | 2,416,331 → 609,084 (-74.8%) | 348 / 528 / 1,646 / 770 (0 Δ) | 26 → 32 (+6) |
| `GeometryDash.linked` | 49.41 → 40.94 | 13.87 (16,120 / 0) | 10,975,840 → 11,085,820 (+1.0%) | **24,857 (-2) / 9,623 (+2)** / 61,234 / 16,014 | **184 → 287 (+103)** |
| `libExtensions.linked+optin` | 1.78 → 1.66 | — | 2,416,505 → 609,155 (-74.8%) | 348 / 528 / 1,646 / 770 (0 Δ) | 26 → 32 (+6) |
| `GeometryDash.linked+optin` | 49.19 → 40.97 | 13.86 (16,120 / 0) | 11,194,107 → 11,310,273 (+1.0%) | **23,468 (-2) / 11,012 (+2)** / 61,234 / 16,014 | **184 → 287 (+103)** |

### Default PE Index Size Delta (No `--index-exports`) & Live Track 1–4 Verification

- **Track 1 & 3B (Default PE index delta & numeric admission):** `sqlite3.dll` `1,721,951 → 1,727,790` B (`+5,839 B`, `numeric_admitted: true`, `check --use-caller-ranges` `0x180001a50` `holds`); `libExtensions.dll` `344,812 → 338,010` B (`-6,802 B`, `numeric_admitted: true`, `0x1800014e0` `holds`); `libcocos2d.dll` `2,831,631 → 2,877,896` B (`+46,265 B` / `+1.6%` for `5,917` export names, `numeric_admitted: true`, `0x180001bc0` `holds`, `0x180089e40` synthetic `CallerRanges` `None`).
- **Track 2 (`compare` lazy-ROM interning):** `libcocos2d.dll` `getPositionX` vs `getPositionY` **`Divergent`** (`0.082s`), `sqlite3_libversion` **`Equivalent`** (`0.031s`), `rust_hard::frame_dummy` **`Equivalent`** (`0.094s`).
- **Track 3A & 3B (`--indirect-tables` & aliases):** `cpp_hard` `10` groups / `10` distinct slots / `14` calls / `0` unattributed (CLI == MCP exact); `libcocos2d` `3,862` groups / `3,855` distinct slots / `1,926` calls / `215` jumps / `56,570` unattributed (CLI == MCP 64 KiB cap exact); `libcocos2d` default QIDX `find`/`function` exact; `--link` cleanly rejects names-only indexes; `cpp_hard` ELF alias lookup CLI == MCP exact (`1,606 B`).
- **Track 4 (`eval --mem`, CLI/MCP parity & `pseudo` C1/C2):** `eval --mem` `emerald::Random` returns `r0=0x41c6` (`306` steps); `check --real DIR` and raw-ROM diagnostics verified; `obf_medium::read_input` `[0, bv16]` C1 elided; `SM64::jal_80254f44` C2 trailing `sp`/`pc` elided; `abi_hard::caller_mixed_abis` `rip` writes `10 -> 3`; `6/6` `--pseudo-strict` SHA-256 byte-identical vs. R41; `6/6` MCP `decompile_pseudo` `{view, root_only}` CLI-exact.
- **Live `trace-audit` v2 (`4/4`):** `0` discrepancies, `0` ambiguous (`c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open).

## 45 — Round 43

Frozen Rust commit: `80aaf904af63dcab1bd2a0cfbd67837dbe165f01` (`target/release/custom-ir` SHA-256 `c0594bc630dec3a8332c44738c0e93f0ec4300d52a9310b6e1178cead74805c6`). Schema V27 + QIDX v10 strictly verified; sibling `../sat_solver` pinned at `654294b6df8c20b06e9b47a5ca0f4b84568e3b1e` (`tools/check_solver_pin.sh` exit `0`). Verified non-PE archive: `/home/dennis/.cache/custom_ir-round43-80aaf90-evidence.tar.gz` (`8,863,325` bytes, SHA-256 `82f417b6fa843a7308c8f8dade38e25e06d4bbe65cb01686c240672fce64747f`, `17/17` OK, `0` PE files/indexes).

### Determinism (`j1 == j12`, 21/21 byte-identical via `tools/cert_round.py`)

| Target | `j1` s | `j12` s | Plain Bytes | Identical SHA-256 (12) | Parity |
| --- | ---: | ---: | ---: | --- | --- |
| `c_sys_easy` | 0.023 | 0.010 | 6,640 | `72a0954b90d7` | `==` |
| `c_sys_medium` | 0.028 | 0.015 | 7,883 | `7e9e111deae0` | `==` |
| `c_sys_hard` | 0.022 | 0.011 | 7,087 | `5fa34b0860b7` | `==` |
| `cpp_hard` | 0.184 | 0.076 | 25,921 | `a61d77fb69cc` | `==` |
| `abi_hard` | 0.025 | 0.013 | 7,134 | `a2fcbb6e2ddc` | `==` |
| `obf_easy` | 0.027 | 0.019 | 6,618 | `efe16317da16` | `==` |
| `obf_medium` | 0.046 | 0.026 | 6,436 | `76f7a2e740aa` | `==` |
| `obf_hard` | 0.024 | 0.014 | 6,760 | `520db2873005` | `==` |
| `rust_hard` | 27.44 | 7.90 | 335,099 | `6f9188cf64ba` | `==` |
| `emerald` | 77.97 | 9.78 | 7,256,933 | `0c90078ed9da` | `==` |
| `sm64-default` (2,300 entries) | 27.43 | 4.27 | 1,096,771 | `c7173ac47e2a` | `==` |
| `zlib1.alone` | 5.56 | 1.54 | 239,584 | `a34ab71418c8` | `==` |
| `sqlite3.alone` | 65.66 | 16.38 | 2,460,343 | `162fa5a4182a` | `==` |
| `fmod.alone` | 203.67 | 23.77 | 5,345,662 | `fa79a8e4e6a5` | `==` |
| `libcocos2d.alone` | 23.98 | 4.10 | 14,044,136 | `cfc2bf1c19f2` | `==` |
| `libExtensions.alone` | 2.00 | 0.43 | 912,170 | `ac999145eb7c` | `==` |
| `libcocos2d.linked` | 24.07 | 4.06 | 14,006,048 | `51ae5fe9d91d` | `==` |
| `libExtensions.linked` | 4.27 | 1.85 | 608,560 | `062cffc5919d` | `==` |
| `GeometryDash.linked` | 321.51 | 45.22 | 11,112,428 | `1d16a1aa9c1f` | `==` |
| `libExtensions.linked+optin` | 4.30 | 1.88 | 608,687 | `e7069eeef864` | `==` |
| `GeometryDash.linked+optin` | 321.96 | 44.69 | 11,334,937 | `e4129da4e471` | `==` |

### Quiet-Host Paired R42 (`169926e`) → R43 (`80aaf90`) A/B & Cold/Warm Reuse (`--jobs 12`)

| Target | R42 → R43 Cold s | R43 Warm s (Reused / Misses) | R42 → R43 Plain Bytes | `open` | `corr` | `exh` | `MachineReturn` |
| --- | ---: | ---: | ---: | --- | --- | --- | --- |
| `c_sys_easy` | 0.011 → 0.009 | 0.007 (22 / 0) | 6,639 → 6,640 | 2 → 2 | 1 → 1 | 2 → 2 | 27 → 27 |
| `c_sys_medium` | 0.013 → 0.014 | 0.011 (29 / 0) | 7,894 → 7,883 | 3 → 3 | 9 → 9 | 0 → 0 | 23 → 23 |
| `c_sys_hard` | 0.011 → 0.010 | 0.008 (18 / 0) | 7,085 → 7,087 | 5 → 5 | 2 → 2 | 0 → 0 | 24 → 24 |
| `cpp_hard` | 0.072 → 0.071 | 0.038 (100 / 0) | 25,907 → 25,921 | 9 → 9 | 39 → 39 | 0 → 0 | 60 → 60 |
| `abi_hard` | 0.014 → 0.013 | 0.008 (25 / 0) | 7,134 → 7,134 | 3 → 3 | 1 → 1 | 0 → 0 | 22 → 22 |
| `obf_easy` | 0.019 → 0.019 | 0.010 (22 / 0) | 6,618 → 6,618 | 2 → 2 | 2 → 2 | 0 → 0 | 19 → 19 |
| `obf_medium` | 0.025 → 0.027 | 0.011 (23 / 0) | 6,435 → 6,436 | 3 → 3 | 2 → 2 | 2 → 2 | 20 → 20 |
| `obf_hard` | 0.015 → 0.015 | 0.010 (21 / 0) | 6,759 → 6,760 | 3 → 3 | 1 → 1 | 1 → 1 | 27 → 27 |
| `rust_hard` | 7.73 → 8.06 | 0.96 (577 / 0) | 334,425 → 335,099 | **126 → 119 (-7)** | 1,661 → 1,661 | 164 → 164 | **524 → 533 (+9)** |
| `emerald` | 9.50 → 9.81 | 3.92 (15,903 / 0) | 7,236,615 → 7,256,933 | **778 → 765 (-13)** | 318 → 318 | 708 → 708 | **15,268 → 15,282 (+14)** |
| `sm64-default` | 4.26 → 4.25 | 1.13 (2,300 / 0) | 1,092,438 → 1,096,771 | **320 → 319 (-1)** | 0 → 0 | 0 → 0 | **2,173 → 2,174 (+1)** |
| `zlib1.alone` | 1.45 → 1.52 | 0.25 (185 / 0) | 239,674 → 239,584 | **62 → 60 (-2)** | 2 → 2 | 94 → 94 | **240 → 242 (+2)** |
| `sqlite3.alone` | 15.03 → 15.54 | 1.67 (1,470 / 0) | 2,462,273 → 2,460,343 | **772 → 737 (-35)** | 1,705 → 1,705 | 93 → 93 | **2,140 → 2,181 (+41)** |
| `fmod.alone` | 22.32 → 22.40 | 3.33 (3,838 / 0) | 5,372,429 → 5,345,662 | **1,525 → 1,475 (-50)** | 443 → 442 (-1) | 442 → 442 | **3,744 → 3,797 (+53)** |
| `libcocos2d.alone` | 3.54 → 3.89 | 2.99 (5,361 / 0) | 13,975,440 → 14,044,136 | **667 → 658 (-9)** | 2,150 → 2,150 | 2,230 → 2,230 | **5,536 → 5,549 (+13)** |
| `libExtensions.alone` | 0.33 → 0.39 | 0.33 (1,071 / 0) | 912,383 → 912,170 | **348 → 343 (-5)** | 528 → 528 | 1,646 → 1,646 | **770 → 775 (+5)** |
| `libcocos2d.linked` | 3.57 → 3.92 | 3.01 (5,361 / 0) | 13,939,573 → 14,006,048 | **667 → 658 (-9)** | 2,150 → 2,150 | 2,230 → 2,230 | **5,536 → 5,549 (+13)** |
| `libExtensions.linked` | 1.80 → 1.79 | 1.75 (1,071 / 0) | 607,137 → 608,560 | **348 → 343 (-5)** | 528 → 528 | 1,646 → 1,646 | **770 → 775 (+5)** |
| `GeometryDash.linked` | 41.22 → 41.86 | 14.57 (16,119 / 0) | 11,085,815 → 11,112,428 | 24,857 → 24,877 (+20)* | 9,623 → 9,559 (-64)* | 61,234 → 61,234 | **16,014 → 16,060 (+46)** |
| `libExtensions.linked+optin` | 1.81 → 1.82 | 1.75 (1,071 / 0) | 607,245 → 608,687 | **348 → 343 (-5)** | 528 → 528 | 1,646 → 1,646 | **770 → 775 (+5)** |
| `GeometryDash.linked+optin` | 41.24 → 41.76 | 14.41 (16,119 / 0) | 11,310,270 → 11,334,937 | 23,468 → 23,488 (+20)* | 11,012 → 10,948 (-64)* | 61,234 → 61,234 | **16,014 → 16,060 (+46)** |

*\*On `GeometryDash.linked` and `GeometryDash.linked+optin`, `44` previously open sites moved to `MachineReturn`, while `64` previously corroborated sites tightened soundly to `Open` (`16` budget-frontier + `48` PE competing-table / `omitted_members` soundness tightenings; `0` lost `Exhaustive`, `0` `Open → Exhaustive`, `0` lost `MachineReturn`).*

### Live Track 1–4 Verification & `trace-audit` v2

- **Track 1 (SM64 metamorphic & DefaultN64):** `check --n64 SM64 --entry 0x802471a4 --ram --depends-on bb0:%8:mem:0x8033b06c:4` == `0xffffffff8033b06c` (`VALUE DEPENDENT`, exit `1`, identical witnesses); `eval --mem` and `query --xrefs 0x8032d93c` (`162` refs) identical across both spellings; invalid `/ctx1` rejected; `audit --arithmetic-anomalies --function 0x8027a718` returns `numeric_admitted: true`.
- **Track 2 (CLI == MCP & schema coverage):** exact parity on `rust_hard --stats --format json` (`index_stats`), `abi_hard::caller_mixed_abis` `decompile_pseudo` (`clean` + `mem2reg` + `root_only`), and `emerald::Random` `eval_function` (`memory=["0x03005d80=01020304"]`); permanent `schema_coverage.rs` passes.
- **Track 3 (100% 184-site `MachineReturn` byte audit):** `184/184` newly recovered `MachineReturn` PCs across x86-64, ARM/Thumb, and MIPS O32 verified against guest machine bytes; all 6 negative sentinels (`Emerald 0x82df496`, `0x8012f50`, `SM64 0x80246000`, `0x80285838`, `0x80287430`, `0x80303030`) verified unpromoted.
- **Track 4 (`--indirect-tables` V27 & `pseudo`):** `cpp_hard` `0` omitted/incomplete/unattributed (`14` coalesced); `libcocos2d.alone` `unattributed_site_targets` `56,570 → 42,018` (`-25.7%`, `1,829` placement-omitted sites, `385` scan-incomplete, `0` target-set-incomplete); `SM64::0x80254f44` `284 → 110` lines; `CCDirector::sharedDirector` affine stack fold verified; `4/4` `--pseudo-strict` SHA-256 byte-identical vs. R42.
- **Live `trace-audit` v2 (`4/4`):** `0` discrepancies, `0` ambiguous (`c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open).

## 46 - Round 44

Frozen Rust commit: `3f7245941eddcbb1c47bd6eb48d339f80e271d2d` (`target/release/custom-ir` SHA-256 `0203c97da837e979b45a507b46b0cb6e8e16f81fca15b5fc5f941f717eefe86f`).
Schema V27 + QIDX v10 strictly frozen (`21/21` V27 indexes 100% bit-for-bit identical to Round 43 `80aaf90`).
Verified non-PE archive: `/home/dennis/.cache/custom_ir-round44-3f72459-evidence.tar.gz` (`8,801,046` bytes, SHA-256 `62d61e82e18d3684475ae201d68a16cf0ea982e259039ac2e47e6900c8cab49d`).

### Determinism (`j1 == j12 == R43 80aaf90` bit-identical across all 21 targets)

| Target | `j1` s | `j12` s | Plain Bytes | Identical SHA-256 (12) | `j1 == j12 == R43` |
| --- | ---: | ---: | ---: | --- | :---: |
| `c_sys_easy` | 0.020 | 0.009 | 6,640 | `72a0954b90d7` | `==` |
| `c_sys_medium` | 0.028 | 0.013 | 7,883 | `7e9e111deae0` | `==` |
| `c_sys_hard` | 0.026 | 0.011 | 7,087 | `5fa34b0860b7` | `==` |
| `cpp_hard` | 0.176 | 0.069 | 25,921 | `a61d77fb69cc` | `==` |
| `abi_hard` | 0.024 | 0.012 | 7,134 | `a2fcbb6e2ddc` | `==` |
| `obf_easy` | 0.032 | 0.017 | 6,618 | `efe16317da16` | `==` |
| `obf_medium` | 0.043 | 0.024 | 6,436 | `76f7a2e740aa` | `==` |
| `obf_hard` | 0.023 | 0.013 | 6,760 | `520db2873005` | `==` |
| `rust_hard` | 25.53 | 7.43 | 335,099 | `6f9188cf64ba` | `==` |
| `emerald` | 71.52 | 9.05 | 7,256,933 | `0c90078ed9da` | `==` |
| `sm64-default` | 25.02 | 3.96 | 1,096,771 | `c7173ac47e2a` | `==` |
| `zlib1.alone` | 5.21 | 1.46 | 239,584 | `a34ab71418c8` | `==` |
| `sqlite3.alone` | 59.68 | 14.72 | 2,460,343 | `162fa5a4182a` | `==` |
| `fmod.alone` | 183.08 | 22.04 | 5,345,662 | `fa79a8e4e6a5` | `==` |
| `libcocos2d.alone` | 22.49 | 4.18 | 14,044,136 | `cfc2bf1c19f2` | `==` |
| `libExtensions.alone` | 2.07 | 0.43 | 912,170 | `ac999145eb7c` | `==` |
| `libcocos2d.linked` | 22.66 | 4.17 | 14,006,048 | `51ae5fe9d91d` | `==` |
| `libExtensions.linked` | 3.88 | 1.80 | 608,560 | `062cffc5919d` | `==` |
| `GeometryDash.linked` | 290.51 | 42.19 | 11,112,428 | `1d16a1aa9c1f` | `==` |
| `libExtensions.linked+optin` | 3.86 | 1.80 | 608,687 | `e7069eeef864` | `==` |
| `GeometryDash.linked+optin` | 292.44 | 41.50 | 11,334,937 | `e4129da4e471` | `==` |

### Quiet-Host Paired R43 (`80aaf90`) → R44 (`3f72459`) A/B & Cold/Warm Reuse (`--jobs 12`)

| Target | R43 → R44 Cold s | R44 Warm s (Reused / Misses) | R43 → R44 Plain Bytes | `open` / `corr` / `exh` / `MR` |
| --- | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.009 | 0.007 (22 / 0) | 6,640 → 6,640 | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.014 → 0.013 | 0.010 (29 / 0) | 7,883 → 7,883 | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.011 → 0.010 | 0.007 (18 / 0) | 7,087 → 7,087 | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.070 → 0.070 | 0.034 (100 / 0) | 25,921 → 25,921 | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.012 | 0.007 (25 / 0) | 7,134 → 7,134 | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.018 → 0.018 | 0.009 (22 / 0) | 6,618 → 6,618 | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.026 → 0.025 | 0.010 (23 / 0) | 6,436 → 6,436 | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.013 → 0.013 | 0.009 (21 / 0) | 6,760 → 6,760 | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.60 → 7.60 | 0.88 (577 / 0) | 335,099 → 335,099 | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 9.06 → 9.01 | 3.73 (15,903 / 0) | 7,256,933 → 7,256,933 | 765 / 318 / 708 / 15,282 (0 Δ) |
| `sm64-default` | 3.91 → 3.96 | 1.07 (2,300 / 0) | 1,096,771 → 1,096,771 | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.44 → 1.45 | 0.25 (185 / 0) | 239,584 → 239,584 | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.10 → 14.79 | 1.64 (1,470 / 0) | 2,460,343 → 2,460,343 | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.14 → 22.04 | 3.49 (3,838 / 0) | 5,345,662 → 5,345,662 | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.00 → 4.30 | 2.95 (5,361 / 0) | 14,044,136 → 14,044,136 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.40 → 0.40 | 0.33 (1,071 / 0) | 912,170 → 912,170 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 3.96 → 3.86 | 3.02 (5,361 / 0) | 14,006,048 → 14,006,048 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 1.84 → 1.81 | 1.72 (1,071 / 0) | 608,560 → 608,560 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 41.44 → 41.54 | 14.32 (16,119 / 0) | 11,112,428 → 11,112,428 | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 1.80 → 1.78 | 1.74 (1,071 / 0) | 608,687 → 608,687 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 41.40 → 41.69 | 14.25 (16,119 / 0) | 11,334,937 → 11,334,937 | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |

### Live Track 2A/2B & Track 3 Verification (`audit`, `learn`, `pseudo_scorecard.py`, `trace-audit` v2)

- **Track 2A (`audit --arithmetic-anomalies` R43 → R44):** `SM64` (`--max-functions 64`) `visited 10 → 64`, `budget_exhausted true → false`, `skipped_trap_guards 18`, `dead_edges 3 → 45`; `SM64` (`--max-functions 128`) `visited 128`, `budget_exhausted false`, `skipped_trap_guards 35`, `dead_edges 99`, `conditional_edges 4`; `SM64 --divisions-only` visits `39` division-bearing functions and reports **`2` division-by-zero witnesses** (`0.73s`, `CLI == MCP` exact); `Emerald` (`--max-functions 64`) `2.02s → 1.03s`, `ticks 380,886 → 46`; `GeometryDash` (`--max-functions 64`) `visited 64/64`, `budget_exhausted false` (`15` per-function budget hits cleanly isolated).
- **Track 2B (Multi-Cell Tuple + Mealy `learn` & `--scaffold`):** `c_sys_easy` 2-cell TLV Mealy (`mode` + `rem`, `observe: [rax:32]`) proves **`130` states / `139` transitions** (finite, `CLI == MCP` exact) and **`259` states / `516` transitions** across all 5 TLV modes `[0..4]` (symbolic `byte: 0..255`, exact 64 KiB MCP cap prefix match); `g_st_*` Mealy proves all **`5` states / `63` transitions** with `21` distinct `rax:32` outputs (`CLI == MCP` exact); index-assisted `--scaffold` auto-discovers all 4 TLV struct cells + 5 handlers (`CLI == MCP` exact).
- **Track 3 (`tools/pseudo_scorecard.py`, 9 functions across x86-64 / ARM / MIPS):** Lines **`445 → 423` (`-4.9%`)**, Tokens **`5,055 → 4,700` (`-7.0%`)**, `SBB` **`2 → 0`**, `Sign` **`3 → 0`**, `Mask` **`2 → 0`**, Params **`31 → 16` (`-48.4%`)**, `Goto` **`44 → 42`**, and **`9/9` `--pseudo-strict` outputs SHA-256 byte-identical** to R43 (`CLI == MCP` exact).
- **Live `trace-audit` v2 (`4/4`):** `0` discrepancies, `0` ambiguous (`c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open).

## 47 - Round 45

Frozen Rust commit: `7009c23cf84568214d1d11c85aa2282df38f2476` (`target/release/custom-ir` SHA-256 `8465271627f9b5fc51a8a71beb7a086ad158fcd845eecb3a67541063591946bf`).
Schema V27 + QIDX v10 strictly frozen (`21/21` V27 indexes 100% bit-for-bit identical to Round 44 `3f72459`).
Verified non-PE archive: `/home/dennis/.cache/custom_ir-round45-7009c23-evidence.tar.gz` (`9,196,494` bytes, SHA-256 `2b1c1e9ee6b68dd2171535c74675122a3ac72bc5d1451c49d3a6a5b807f55699`).

### Determinism (`j1 == j12 == R44 3f72459` bit-identical across all 21 targets)

| Target | `j1` s | `j12` s | Plain Bytes | Identical SHA-256 (12) | `j1 == j12 == R44` |
| --- | ---: | ---: | ---: | --- | :---: |
| `c_sys_easy` | 0.019 | 0.009 | 6,640 | `72a0954b90d7` | `==` |
| `c_sys_medium` | 0.027 | 0.014 | 7,883 | `7e9e111deae0` | `==` |
| `c_sys_hard` | 0.020 | 0.010 | 7,087 | `5fa34b0860b7` | `==` |
| `cpp_hard` | 0.177 | 0.069 | 25,921 | `a61d77fb69cc` | `==` |
| `abi_hard` | 0.022 | 0.012 | 7,134 | `a2fcbb6e2ddc` | `==` |
| `obf_easy` | 0.026 | 0.018 | 6,618 | `efe16317da16` | `==` |
| `obf_medium` | 0.044 | 0.025 | 6,436 | `76f7a2e740aa` | `==` |
| `obf_hard` | 0.023 | 0.014 | 6,760 | `520db2873005` | `==` |
| `rust_hard` | 26.33 | 7.62 | 335,099 | `6f9188cf64ba` | `==` |
| `emerald` | 73.27 | 9.24 | 7,256,933 | `0c90078ed9da` | `==` |
| `sm64-default` | 26.35 | 4.02 | 1,096,771 | `c7173ac47e2a` | `==` |
| `zlib1.alone` | 5.39 | 1.47 | 239,584 | `a34ab71418c8` | `==` |
| `sqlite3.alone` | 61.81 | 15.42 | 2,460,343 | `162fa5a4182a` | `==` |
| `fmod.alone` | 189.69 | 22.30 | 5,345,662 | `fa79a8e4e6a5` | `==` |
| `libcocos2d.alone` | 22.75 | 3.86 | 14,044,136 | `cfc2bf1c19f2` | `==` |
| `libExtensions.alone` | 1.87 | 0.40 | 912,170 | `ac999145eb7c` | `==` |
| `libcocos2d.linked` | 23.19 | 3.87 | 14,006,048 | `51ae5fe9d91d` | `==` |
| `libExtensions.linked` | 4.12 | 1.76 | 608,560 | `062cffc5919d` | `==` |
| `GeometryDash.linked` | 304.31 | 41.94 | 11,112,428 | `1d16a1aa9c1f` | `==` |
| `libExtensions.linked+optin` | 4.10 | 1.80 | 608,687 | `e7069eeef864` | `==` |
| `GeometryDash.linked+optin` | 298.75 | 42.16 | 11,334,937 | `e4129da4e471` | `==` |

### Quiet-Host Paired R44 (`3f72459`) → R45 (`7009c23`) A/B & Cold/Warm Reuse (`--jobs 12`)

| Target | R44 → R45 Cold s | R45 Warm s (Reused / Misses) | R44 → R45 Plain Bytes | `open` / `corr` / `exh` / `MR` |
| --- | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.009 | 0.007 (22 / 0) | 6,640 → 6,640 | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.014 → 0.014 | 0.010 (29 / 0) | 7,883 → 7,883 | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.011 → 0.010 | 0.007 (18 / 0) | 7,087 → 7,087 | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.070 → 0.071 | 0.037 (100 / 0) | 25,921 → 25,921 | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.012 | 0.007 (25 / 0) | 7,134 → 7,134 | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.018 → 0.018 | 0.008 (22 / 0) | 6,618 → 6,618 | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.025 → 0.026 | 0.009 (23 / 0) | 6,436 → 6,436 | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.013 → 0.013 | 0.009 (21 / 0) | 6,760 → 6,760 | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.57 → 7.57 | 0.89 (577 / 0) | 335,099 → 335,099 | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 9.16 → 9.19 | 3.81 (15,903 / 0) | 7,256,933 → 7,256,933 | 765 / 318 / 708 / 15,282 (0 Δ) |
| `sm64-default` | 4.01 → 4.01 | 1.04 (2,300 / 0) | 1,096,771 → 1,096,771 | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.49 → 1.41 | 0.27 (185 / 0) | 239,584 → 239,584 | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.13 → 15.24 | 1.66 (1,470 / 0) | 2,460,343 → 2,460,343 | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.54 → 22.79 | 3.31 (3,838 / 0) | 5,345,662 → 5,345,662 | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 3.89 → 3.85 | 3.13 (5,361 / 0) | 14,044,136 → 14,044,136 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.47 → 0.42 | 0.33 (1,071 / 0) | 912,170 → 912,170 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.18 → 4.03 | 3.05 (5,361 / 0) | 14,006,048 → 14,006,048 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 1.84 → 1.81 | 1.77 (1,071 / 0) | 608,560 → 608,560 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 43.01 → 42.29 | 14.43 (16,119 / 0) | 11,112,428 → 11,112,428 | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 1.78 → 1.80 | 1.72 (1,071 / 0) | 608,687 → 608,687 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 42.31 → 42.37 | 14.36 (16,119 / 0) | 11,334,937 → 11,334,937 | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |

### Live Track 2 Verification (`dyn_{easy,medium,hard}.elf` & `trace-audit` v2)

- **New non-PE `j1 == j12` index determinism:** `dyn_easy` (`1bd6ca39d52e`), `dyn_medium` (`7e2d426734f1`), `dyn_hard` (`4975813b9f66`) — `3/3` bit-identical across `--jobs 1` and `--jobs 12`.
- **`dyn_easy.elf` (`c4ea7354`, fixed `ET_EXEC`):**
  - **S1:** `dispatch_plugin` (`0x401471`) observed all 4 targets (`0x401380` `plug_add`, `0x401390` `plug_xor`, `0x4013a0` `plug_mix`, `0x4013c0` `plug_clamp`); exported `ir-trace v2` audited with `4` newly witnessed open, `0` discrepancies, `0` unmatched.
  - **S2:** `g_entities[2].hp` (`g_entities+0x44`, 4B) hardware watchpoint captured exact `WriteDelta` chain `0 → 70 → 63 → 57 → 60` across `init_entities` (`0x4014aa`), `damage_direct` (`0x40150d`), `damage_aliased` (`0x40151a`), `apply_regen` (`0x401547`) plus callbacks `0x4013e0`/`0x4013f0` at `0x401514`.
  - **S3:** `diff-exec` on `process_packet` returned `ExactMatch` (`8` regs, `4,352` bytes checked, `5,966` IR steps).
- **`dyn_medium.elf` (`fe553119`, fixed `ET_EXEC` C++20):**
  - **S1:** `run_scene` observed 9 virtual targets including MI secondary-base `+16` thunk `0x4024e0` (`_ZThn16_...audit_tag`) and `18` `VptrSample` records.
  - **S2:** `diverge` (`--seq a` vs. `--seq b`) pinpointed first causal divergence at `0x402875` (`seq b` hidden write) vs. `0x4028a0` (`seq a`), both `Exited(0)`.
  - **S3:** `tick_controller` (`0x402910`) observed `phase1_tick` (`0x4026b0`) → `phase2_tick` (`0x4026a0`) and `reduce_with_cmp` (`0x402967`) observed both `cmp_asc` (`0x4026d0`) and `cmp_abs` (`0x4026e0`), `14` total transfers, `trace-audit` `0` discrepancies.
- **`dyn_hard.elf` (`fd56671b`, PIE `ET_DYN` Rust):**
  - **S1:** Two ASLR runs (`0x558dfc334000` vs. `0x55bd8bad0000`) normalized to identical canonical edges across `dispatch_ops` (`0x15dc5`, `0x15dd0`) and `run_closures` (`0x15e5b`, `0x15e6a`).
  - **S2:** Single reused heap slot (`0x563bfbed8220`) separated cleanly across monotonic epochs (`2..8` → `0x15d50` `fn_epoch_a`, `10..16` → `0x15d60` `fn_epoch_b`).
  - **S3:** `chase_pure` returned `ExactMatch` (`4,480` bytes, `228` IR steps) at both `--chase-depth 3` (`DepthLimit`) and `--chase-depth 12` (`Unavailable` non-fatal termination), and honest `StoppedAtBoundary(MissingMemorySpan)` when capture omitted; `chase_with_syscall` returned honest `StoppedAtBoundary(ExternalJump)`.
  - **S4:** `eval_lut_chain` with `--mem-abs _RNvCs7b1Nh6C3kea_8dyn_hard11RUNTIME_LUT:1028` returned `ExactMatch` (`5,380` bytes, `1,736` IR steps).
- **Live `trace-audit` v2 (`4/4`) & process hygiene:** `0` discrepancies, `0` ambiguous (`c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open); `0` orphan adapter or guest processes.

## 48 — Round 46

Frozen Rust commit: `2ae01ee9151835a429ef834680fb902f99d2d348` (`e6f60f7` certified against rebuilt R45 `7009c23`, then Fix Passes A `b00b531` and B `2ae01ee` verified with `6/6` byte-identical V28 parity: `c_sys_easy`, `rust_hard`, `dyn_easy`, `dyn_medium`, `dyn_hard`, `emerald`). Mode: full, `jobs = 12`, Schema V28 + QIDX v11, SM64 roots: `2300`.

| Target | R45 → R46 j12 s | Warm s (Reused / Misses) | Baseline B → Candidate B | Open / Corroborated / Exhaustive / MachineReturn (Δ) |
| --- | ---: | ---: | ---: | ---: |
| `c_sys_easy` | 0.010 → 0.009 | 0.007 (22 / 0) | 6,640 → 6,708 | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.014 → 0.013 | 0.010 (29 / 0) | 7,883 → 8,068 | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.011 → 0.011 | 0.007 (18 / 0) | 7,087 → 7,148 | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.070 → 0.068 | 0.038 (100 / 0) | 25,921 → 26,640 | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.012 → 0.013 | 0.007 (25 / 0) | 7,134 → 7,196 | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.019 → 0.019 | 0.008 (22 / 0) | 6,618 → 6,681 | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.025 → 0.023 | 0.009 (23 / 0) | 6,436 → 6,501 | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.013 → 0.013 | 0.009 (21 / 0) | 6,760 → 6,884 | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.39 → 7.18 | 0.83 (577 / 0) | 335,099 → 348,954 | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 9.11 → 8.77 | 3.67 (15,903 / 0) | 7,256,933 → 7,341,750 | 765 / 318 / 708 / 15,282 (0 Δ) |
| `sm64-default` | 4.00 → 3.97 | 1.09 (2,300 / 0) | 1,096,771 → 1,121,173 | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.47 → 1.42 | 0.24 (185 / 0) | 239,584 → 243,762 | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.47 → 15.26 | 1.67 (1,470 / 0) | 2,460,343 → 2,857,017 | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.12 → 21.80 | 3.24 (3,838 / 0) | 5,345,662 → 5,435,171 | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 3.69 → 3.69 | 2.93 (5,361 / 0) | 14,044,136 → 14,128,152 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.40 → 0.39 | 0.32 (1,071 / 0) | 912,170 → 923,386 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 3.83 → 3.83 | 2.93 (5,361 / 0) | 14,006,048 → 14,092,472 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 1.76 → 1.74 | 1.72 (1,071 / 0) | 608,560 → 622,878 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 41.06 → 41.22 | 14.10 (16,119 / 0) | 11,112,428 → 11,524,088 | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 1.75 → 1.76 | 1.70 (1,071 / 0) | 608,687 → 622,958 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 41.33 → 41.02 | 14.15 (16,119 / 0) | 11,334,937 → 11,751,909 | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |
| `dyn_easy` | j1 0.041 / j12 0.019 | 0.010 (30 / 0) | 8,409 (V28) | `j1 == j12` (`473d43e81928`) |
| `dyn_medium` | j1 0.040 / j12 0.020 | 0.013 (51 / 0) | 10,926 (V28) | `j1 == j12` (`8ad69b371f25`) |
| `dyn_hard` | j1 24.36 / j12 7.28 | 0.80 (543 / 0) | 322,361 (V28) | `j1 == j12` (`efcfa12e4f7b`) |

- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Live `ir-linux-adapter`:** `dyn_easy` (`probe` 9 events, `trace-audit` ok, `diff-exec process_packet` `ExactMatch` 4,352 B / 5,966 steps, MCP `runtime_plan_probes` matches CLI), `dyn_medium` (`probe` 69 events, `trace-audit` ok; `diverge --seq a --seq b` stops at `epoch 2` on raw ASLR `External` libc target — tracked for R47 object-table design), `dyn_hard` (`probe` 62 events, `trace-audit` ok, `diff-exec chase_pure --chase-depth 12` `ExactMatch` 4,480 B / 228 steps).

## 49 — Round 47

Frozen Rust commit: `74e923f021d9dd1ce3415cb7158969b61b675618` (`cert_round.py` run on `5ced103` vs rebuilt R46 `2ae01ee`, followed by adapter-only Btrfs/overlayfs live-bytes verification fix `74e923f`). Mode: full, `jobs = 12`, Schema V29 + QIDX v12 + IRPB v2, SM64 roots: `2300`.

| Target | R46 → R47 j12 s | Warm s (Reused / Misses) | R46 B → R47 B | Open / Corroborated / Exhaustive / MachineReturn (Δ) |
| --- | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.010 | 0.008 (22 / 0) | 6,708 → 6,670 | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.015 → 0.014 | 0.010 (29 / 0) | 8,068 → 8,002 | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.012 → 0.011 | 0.008 (18 / 0) | 7,148 → 7,127 | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.082 → 0.081 | 0.040 (100 / 0) | 26,640 → 26,491 | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.014 | 0.008 (25 / 0) | 7,196 → 7,159 | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.019 → 0.020 | 0.008 (22 / 0) | 6,681 → 6,652 | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.025 → 0.026 | 0.009 (23 / 0) | 6,501 → 6,470 | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.014 → 0.015 | 0.010 (21 / 0) | 6,884 → 6,825 | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.90 → 8.06 | 0.93 (577 / 0) | 348,954 → 351,151 | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 11.15 → 11.27 | 4.58 (15,903 / 0) | 7,341,750 → 7,312,083 | 765 / 318 / 708 / 15,282 (0 Δ) |
| `sm64-default` | 4.49 → 4.66 | 1.27 (2,300 / 0) | 1,121,173 → 1,101,725 | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.58 → 1.51 | 0.27 (185 / 0) | 243,762 → 264,922 | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 17.56 → 17.82 | 2.18 (1,470 / 0) | 2,857,017 → 2,694,087 | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 25.42 → 26.24 | 3.74 (3,838 / 0) | 5,435,171 → 5,449,032 | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.22 → 4.26 | 3.14 (5,361 / 0) | 14,128,152 → 14,142,683 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.41 → 0.42 | 0.84 (1,071 / 0) | 923,386 → 920,062 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 5.13 → 4.70 | 3.23 (5,361 / 0) | 14,092,472 → 14,105,874 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 1.89 → 1.97 | 1.98 (1,071 / 0) | 622,878 → 625,085 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 47.15 → 48.88 | 15.98 (16,119 / 0) | 11,524,088 → 11,424,598 | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 1.89 → 1.97 | 1.96 (1,071 / 0) | 622,958 → 625,225 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 47.22 → 47.47 | 15.12 (16,119 / 0) | 11,751,909 → 11,645,935 | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |
| `dyn_easy` | V29 `j1 == j12` | `cold == warm` (30 / 0) | 8,332 (`2e6ddc2e4e40`) | — |
| `dyn_medium` | V29 `j1 == j12` | `cold == warm` (51 / 0) | 10,823 (`aa3304f5fbbf`) | — |
| `dyn_hard` | V29 `j1 == j12` | `cold == warm` (543 / 0) | 324,917 (`f7d399f2c116`) | — |
| `dyn_medium.stripped` | V29 `j1 == j12` | `cold == warm` (50 / 0) | 10,151 (`75df57275209`) | — |

- **Notable V29 size wins:** `sqlite3.alone` `-162,930 B` (`-5.7%`), `GeometryDash.linked` `-99,490 B`, `GeometryDash.linked+optin` `-105,974 B`, `emerald` `-29,667 B`, `sm64-default` `-19,448 B`.
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Live `ir-linux-adapter`:** `dyn_medium` normal + stripped `probe --plan-all` + `trace-audit` (`unmatched_site=0`, `discrepancies=0`, hex `Open frontier:`), `dyn_medium diverge --plan-open` (`No divergence`, 14 vs 14) and `--plan-all` (`No divergence`, 56 vs 56 across ASLR `libgcc_s`, `libc.so.6`, `libm.so.6`, `libstdc++.so.6`), `diff-exec` `Exact match` on `dyn_easy::process_packet`, `dyn_medium::tick_controller`, and `dyn_hard::chase_pure --chase-depth 12`, `tick_controller --pseudo-strict` labeled `Observed (observed-trace)`.

## 50 — Round 48

Frozen Rust commit: `1562ba835387f3dc84e9668235d3d720d7708efe` (`cert_round.py` run vs rebuilt R47 `74e923f`). Mode: full, `jobs = 12`, Schema V29 + QIDX v12 + IRPB v3, SM64 roots: `2300`.

| Target | R47 → R48 j12 s | Warm s (Reused / Misses) | R47 B → R48 B | Open / Corroborated / Exhaustive / MachineReturn (Δ) |
| --- | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.009 | 0.008 (22 / 0) | 6,670 → 6,670 | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.014 → 0.014 | 0.010 (29 / 0) | 8,002 → 8,002 | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.011 → 0.011 | 0.009 (18 / 0) | 7,127 → 7,127 | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.075 → 0.078 | 0.040 (100 / 0) | 26,491 → 26,491 | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.013 | 0.008 (25 / 0) | 7,159 → 7,159 | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.019 → 0.019 | 0.008 (22 / 0) | 6,652 → 6,652 | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.027 → 0.024 | 0.010 (23 / 0) | 6,470 → 6,470 | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.014 → 0.014 | 0.011 (21 / 0) | 6,825 → 6,825 | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.97 → 8.08 | 0.88 (577 / 0) | 351,151 → 351,151 | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 10.04 → 9.74 | 4.00 (15,903 / 0) | 7,312,083 → 7,312,083 | 765 / 318 / 708 / 15,282 (0 Δ) |
| `sm64-default` | 4.16 → 4.49 | 1.11 (2,300 / 0) | 1,101,725 → 1,101,725 | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.50 → 1.44 | 0.26 (185 / 0) | 264,922 → 264,922 | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.84 → 15.36 | 1.84 (1,470 / 0) | 2,694,087 → 2,694,087 | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.94 → 22.44 | 3.40 (3,838 / 0) | 5,449,032 → 5,449,032 | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.09 → 4.05 | 3.07 (5,361 / 0) | 14,142,683 → 14,142,683 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.39 → 0.41 | 0.35 (1,071 / 0) | 920,062 → 920,062 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.10 → 4.15 | 3.15 (5,361 / 0) | 14,105,874 → 14,105,874 | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 1.89 → 1.89 | 1.85 (1,071 / 0) | 625,085 → 625,085 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 44.98 → 44.62 | 14.74 (16,119 / 0) | 11,424,598 → 11,424,598 | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 1.89 → 1.87 | 1.82 (1,071 / 0) | 625,225 → 625,225 | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 45.30 → 44.43 | 14.76 (16,119 / 0) | 11,645,935 → 11,645,935 | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |
| `dyn_easy` | V29 `j1 == j12` | `cold == warm` (misses=0) | 8,332 (`2e6ddc2e4e40`) | Exact R47 bytes |
| `dyn_medium` | V29 `j1 == j12` | `cold == warm` (misses=0) | 10,823 (`aa3304f5fbbf`) | Exact R47 bytes |
| `dyn_hard` | V29 `j1 == j12` | `cold == warm` (misses=0) | 324,917 (`f7d399f2c116`) | Exact R47 bytes |
| `dyn_medium.stripped` | V29 `j1 == j12` | `cold == warm` (misses=0) | 10,151 (`75df57275209`) | Exact R47 bytes |

- **B.1 `j1` vs `j12` timings (s):** `rust_hard` `26.28 → 7.58`, `emerald` `76.25 → 10.32`, `sm64-default` `27.46 → 4.01`, `sqlite3.alone` `65.64 → 15.50`, `fmod.alone` `210.39 → 22.82`, `GeometryDash.linked` `319.15 → 45.54`, `GeometryDash.linked+optin` `332.56 → 46.07`. All `21/21` baseline + `4/4` `dyn_*` indexes are byte-identical across `j1`/`j12`, `cold`/`warm` (`0` misses), and R47 `74e923f`.
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Live Linux (`ir-linux-adapter`):** `dyn_medium` emitted `4` `ObjectMapped` entries (down from `7`); `diverge` neg (`No divergence`, 53 vs 53) and pos (`--seed 1` vs `--seed 2`: `0x40276c` `OscNode::step` vs `ClampNode::step`); `diff-exec` `Exact match` on `dyn_easy::process_packet`, `dyn_medium::_Z12as_auditableP4Node`, and `dyn_hard::chase_pure --chase-depth 12`.
- **Live GBA (`ir-mgba-adapter` on Emerald):** `probe` (`18` events, `500000` steps) + `trace-audit` (`newly_witnessed_open=3`, `ambiguous=0`, `unmatched_site=0`, `discrepancies=0`); single-checkpoint `gMain` watch `diverge` neg (`No divergence within 300000 steps`) and pos (`None` vs `Start`: `Divergence [WriteDelta] at event #4 (1:0x80005fa (ReadKeys+0x16)) ep_a=Some(6) ep_b=Some(74)`); `diff-exec` `Random` `Exact match` (`20 regs, 328 B RAM, 13 live steps / 306 IR steps`); `ReadKeys` `StoppedAtBoundary (Live): StepLimit`.

## 51 — Round 49

Frozen Rust commit: `364a40f03f8bc3e122f2ccee7132102438b444bc` (both `cert_round.py` fast and `--full-serial` run vs rebuilt R48 `1562ba8`). Mode: full, `jobs = 12`, Schema V29 + QIDX v12 + IRPB v4, SM64 roots: `2300`.

### Fast vs full-serial `cert_round.py`

| Mode | B.1 mode | B.1 wall s | Total wall s | Speedup vs full-serial |
| --- | --- | ---: | ---: | ---: |
| Default fast | `j4==j12` giants, parallel waves | `369.811` | `957` (`15m56s`) | **`3.51×` B.1 / `1.96×` total** |
| `--full-serial` | `j1==j12` all, serial | `1298.232` | `1880` (`31m20s`) | `1.00×` |

### Full-serial B.1 / B.2 certification (`364a40f` vs R48 `1562ba8`)

| Target | R48 → R49 j12 s (B.2) | Full-serial `j1` → `j12` s (B.1) | Warm s (Reused / Misses) | Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn (Δ) |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.009 | 0.021 → 0.010 | 0.007 (22 / 0) | 6,670 (`686bb210af24`) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.013 → 0.014 | 0.029 → 0.014 | 0.010 (29 / 0) | 8,002 (`f29fab6708eb`) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.011 → 0.010 | 0.022 → 0.011 | 0.007 (18 / 0) | 7,127 (`5e2f8d0cc6ca`) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.069 → 0.068 | 0.194 → 0.078 | 0.039 (100 / 0) | 26,491 (`6e03971ea387`) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.012 | 0.025 → 0.014 | 0.007 (25 / 0) | 7,159 (`2e8b0b9ef476`) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.018 → 0.018 | 0.027 → 0.021 | 0.008 (22 / 0) | 6,652 (`e167bfad9832`) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.024 → 0.024 | 0.046 → 0.028 | 0.009 (23 / 0) | 6,470 (`93581f232f1a`) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.013 → 0.013 | 0.026 → 0.014 | 0.009 (21 / 0) | 6,825 (`614fda79d44d`) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.67 → 7.73 | 30.38 → 10.81 | 0.84 (577 / 0) | 351,151 (`1bb941df3149`) | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 10.00 → 9.85 | 80.50 → 9.73 | 4.14 (15,903 / 0) | 7,312,083 (`87c67e6cfa00`) | 765 / 318 / 708 / 15,282 (0 Δ) |
| `sm64-default` | 4.77 → 4.34 | 27.32 → 4.20 | 1.19 (2,300 / 0) | 1,101,725 (`ccc5ad35be8d`) | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.59 → 1.67 | 5.86 → 1.45 | 0.29 (185 / 0) | 264,922 (`c19105a60959`) | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.88 → 15.88 | 67.51 → 15.69 | 1.80 (1,470 / 0) | 2,694,087 (`77c794076b19`) | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 24.71 → 23.72 | 200.41 → 23.54 | 3.47 (3,838 / 0) | 5,449,032 (`e0553903efdd`) | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.15 → 4.19 | 24.01 → 4.11 | 3.14 (5,361 / 0) | 14,142,683 (`07d5a897eb4b`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.43 → 0.43 | 1.90 → 0.42 | 0.35 (1,071 / 0) | 920,062 (`aa76b8fece8a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.23 → 4.52 | 24.40 → 4.17 | 3.14 (5,361 / 0) | 14,105,874 (`c6d63b642166`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 1.94 → 1.92 | 4.49 → 1.88 | 1.89 (1,071 / 0) | 625,085 (`942d8029c0d8`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 45.73 → 45.52 | 332.34 → 44.20 | 14.71 (16,119 / 0) | 11,424,598 (`05e7b425ede2`) | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 1.91 → 1.91 | 4.42 → 1.94 | 1.87 (1,071 / 0) | 625,225 (`8aa195ebb10a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 47.56 → 45.03 | 326.31 → 45.35 | 14.67 (16,119 / 0) | 11,645,935 (`efabe69b36eb`) | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |
| `dyn_easy` | V29 `j1 == j12` | `cold == warm` (misses=0) | — | 8,332 (`2e6ddc2e4e40`) | Exact R48 bytes |
| `dyn_medium` | V29 `j1 == j12` | `cold == warm` (misses=0) | — | 10,823 (`aa3304f5fbbf`) | Exact R48 bytes |
| `dyn_hard` | V29 `j1 == j12` | `cold == warm` (misses=0) | — | 324,917 (`f7d399f2c116`) | Exact R48 bytes |
| `dyn_medium.stripped` | V29 `j1 == j12` | `cold == warm` (misses=0) | — | 10,151 (`75df57275209`) | Exact R48 bytes |

- **Exact parity:** All `21/21` baseline targets matched identically between `cert_fast`, `cert_full`, and rebuilt R48 `1562ba8`, plus `4/4` `dyn_*` matched R48; `0` warm misses, `0` soundness deltas (`Lost exhaustive = 0`, `Open → exhaustive = 0`, `Lost return PCs = 0`, `Lost returns = 0`).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Live Linux (`ir-linux-adapter`):** `dyn_medium` `4` `ObjectMapped` entries, `trace-audit` (`matched_corroborated=16`, `newly_witnessed_open=5`, `ambiguous=0`, `unmatched_site=0`, `discrepancies=0`), `diverge` neg (`No divergence (53 events vs 53)`) and pos (`0x40276c` `OscNode::step` vs `ClampNode::step`), `diff-exec` `Exact match` on `dyn_easy::process_packet`, `dyn_medium::_Z12as_auditableP4Node --mem-span rdi+0:32`, and `dyn_hard::chase_pure --chase-depth 12`.
- **Live GBA (`ir-mgba-adapter` on Emerald):** `--force-entry` `Random` (boot 200 & 199, `328 B`, `13` live / `306` IR steps) and `SeedRng` (boot 200, `--reg r0=0x1234`, `332 B`, `8` live / `56` IR steps) all `Exact match`; natural `Random` `Exact match` and `ReadKeys` stopped cleanly at `HostOp` (`1:0x80005e8 <ReadKeys+0x4>`); `probe` + `trace-audit` (`newly_witnessed_open=3`, `ambiguous=0`, `unmatched_site=0`, `discrepancies=0`); single-checkpoint `gMain` watch `diverge` neg (`No divergence within 600000 steps`) and pos (`Divergence [WriteDelta] at event #20 (1:0x80005fa (ReadKeys+0x16)) ep_a=Some(22) ep_b=Some(54)`).
- **Causal census & budget-rescue ablation:** Full tables in [`docs/r49_open_census.md`](docs/r49_open_census.md) (`316` net rescued across `27,208` open sites = `1.16%`, `0` newly exhaustive; `no_block_target` = `5,133` on `GeometryDash.linked`).

## 52 — Round 50

Frozen Rust commit: `a65ab794e0fd0b04b4ad8f68d9f42215403393e5` (`cert_round.py --jobs 12` fast mode vs rebuilt R49 `364a40f`). Mode: full, `jobs = 12`, Schema V29 + QIDX v12 + IRPB v4 (all frozen), Track Y `custom-ir-receipts-v3` / `custom-ir-proof-dag-v3` / `custom-ir-verify-v3`, SM64 roots: `2300`.

- **Wall time:** **`913 s` (`15m13s`)** total, B.1 wall **`353.722 s`** (slightly faster than R49 fast mode's `957 s` / `369.811 s`).

| Target | R49 → R50 j12 s (B.2) | Left jobs / s → j12 s (B.1) | Warm s (Reused / Misses) | Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn (Δ) |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.009 | 1 / 0.021 → 0.009 | 0.007 (22 / 0) | 6,670 (`686bb210af24`) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.014 → 0.014 | 1 / 0.028 → 0.013 | 0.011 (29 / 0) | 8,002 (`f29fab6708eb`) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.011 → 0.010 | 1 / 0.021 → 0.010 | 0.008 (18 / 0) | 7,127 (`5e2f8d0cc6ca`) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.071 → 0.071 | 1 / 0.180 → 0.077 | 0.037 (100 / 0) | 26,491 (`6e03971ea387`) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.012 | 1 / 0.021 → 0.012 | 0.007 (25 / 0) | 7,159 (`2e8b0b9ef476`) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.018 → 0.018 | 1 / 0.025 → 0.018 | 0.008 (22 / 0) | 6,652 (`e167bfad9832`) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.024 → 0.026 | 1 / 0.042 → 0.024 | 0.010 (23 / 0) | 6,470 (`93581f232f1a`) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.014 → 0.013 | 1 / 0.023 → 0.013 | 0.010 (21 / 0) | 6,825 (`614fda79d44d`) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.39 → 7.32 | 1 / 30.66 → 10.77 | 0.78 (577 / 0) | 351,151 (`1bb941df3149`) | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 9.57 → 9.52 | 4 / 25.31 → 12.38 | 4.02 (15,903 / 0) | 7,312,083 (`87c67e6cfa00`) | 765 / 318 / 708 / 15,282 (0 Δ) |
| `sm64-default` | 4.06 → 4.08 | 1 / 33.66 → 5.08 | 1.14 (2,300 / 0) | 1,101,725 (`ccc5ad35be8d`) | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.45 → 1.46 | 1 / 6.63 → 1.60 | 0.25 (185 / 0) | 264,922 (`c19105a60959`) | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.24 → 15.19 | 4 / 26.76 → 19.43 | 1.86 (1,470 / 0) | 2,694,087 (`77c794076b19`) | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.73 → 22.70 | 4 / 63.38 → 22.48 | 3.39 (3,838 / 0) | 5,449,032 (`e0553903efdd`) | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 3.99 → 3.97 | 1 / 31.79 → 4.74 | 3.14 (5,361 / 0) | 14,142,683 (`07d5a897eb4b`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.41 → 0.41 | 1 / 2.41 → 0.44 | 0.33 (1,071 / 0) | 920,062 (`aa76b8fece8a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.05 → 4.03 | 1 / 22.85 → 4.07 | 3.18 (5,361 / 0) | 14,105,874 (`c6d63b642166`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 1.87 → 2.00 | 1 / 4.54 → 2.15 | 1.96 (1,071 / 0) | 625,085 (`942d8029c0d8`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 44.02 → 44.25 | 4 / 122.23 → 70.33 | 14.82 (16,119 / 0) | 11,424,598 (`05e7b425ede2`) | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 1.88 → 2.00 | 1 / 4.54 → 2.12 | 2.01 (1,071 / 0) | 625,225 (`8aa195ebb10a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 44.04 → 44.29 | 4 / 122.71 → 69.87 | 14.79 (16,119 / 0) | 11,645,935 (`efabe69b36eb`) | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |
| `dyn_easy` | V29 `j1 == j12` | `cold == warm` (misses=0) | — | 8,332 (`2e6ddc2e4e40`) | Exact R49 bytes |
| `dyn_medium` | V29 `j1 == j12` | `cold == warm` (misses=0) | — | 10,823 (`aa3304f5fbbf`) | Exact R49 bytes |
| `dyn_hard` | V29 `j1 == j12` | `cold == warm` (misses=0) | — | 324,917 (`f7d399f2c116`) | Exact R49 bytes |
| `dyn_medium.stripped` | V29 `j1 == j12` | `cold == warm` (misses=0) | — | 10,151 (`75df57275209`) | Exact R49 bytes |

- **Exact parity:** All `21/21` baseline + `4/4` `dyn_*` indexes are **byte-identical to R49 `364a40f`**; `0` warm misses, `0` soundness deltas (`Lost exhaustive = 0`, `Open → exhaustive = 0`, `Lost return PCs = 0`, `Lost returns = 0`).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Live Track Y PE32+ crossing (`pe_rerun.log`):** `PE 0x401000 call 0x401012->0x401100 resume 0x401017, dispatch 0x401021->0x4011a0: InterveningCallClobber -> Corroborated; examined=1, discharged=1, unlocked=1, observed_vptr_stability=false` (1-byte overlap rejected with `Overlap`).
- **Live N64 caller/helper replay:** normalized SHA-1 `9bef1128717f958171a4afac3ed78ee2bb4e86ce`, ctx `0`, caller `0xffffffff80292a20` (`44 B`), JAL `0xffffffff80292a2c`, helper `0xffffffff8029ab94` (`20 B`), resume `0xffffffff80292a34`, byte `9` at `0xffffffff8033c5a0`.

## 53 — Round 51

Frozen Rust commit: `9cc70459ac82d511a7ce2c1788a8c5495f932c61` (`cert_round.py --jobs 12` fast mode vs rebuilt R50 `a65ab79`). Mode: full, `jobs = 12`, Schema V29 + QIDX v12 + IRPB v4 (all frozen), SM64 roots: `2300`.

- **Wall time:** **`15m35s`** total, B.1 wall **`361.248 s`** (R50 fast mode: `913 s` / `353.722 s`).

| Target | R50 → R51 s (B.2) | Left jobs / s → j12 s (B.1) | Warm s (Reused / Misses) | Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn (Δ) |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.010 | 1 / 0.018 → 0.010 | 0.008 (22 / 0) | 6,670 (`686bb210af24`) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.014 → 0.013 | 1 / 0.027 → 0.015 | 0.010 (29 / 0) | 8,002 (`f29fab6708eb`) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.010 → 0.010 | 1 / 0.020 → 0.011 | 0.008 (18 / 0) | 7,127 (`5e2f8d0cc6ca`) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.069 → 0.072 | 1 / 0.183 → 0.082 | 0.039 (100 / 0) | 26,491 (`6e03971ea387`) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.013 | 1 / 0.023 → 0.012 | 0.007 (25 / 0) | 7,159 (`2e8b0b9ef476`) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.018 → 0.019 | 1 / 0.026 → 0.018 | 0.008 (22 / 0) | 6,652 (`e167bfad9832`) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.025 → 0.025 | 1 / 0.041 → 0.024 | 0.010 (23 / 0) | 6,470 (`93581f232f1a`) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.014 → 0.013 | 1 / 0.022 → 0.013 | 0.009 (21 / 0) | 6,825 (`614fda79d44d`) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.67 → 7.73 | 1 / 30.54 → 10.92 | 0.83 (577 / 0) | 351,151 (`1bb941df3149`) | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 9.75 → 9.75 | 4 / 25.29 → 12.63 | 4.13 (15,903 / 0) | 7,312,083 (`87c67e6cfa00`) | 765 / 318 / 708 / 15,282 (0 Δ) |
| `sm64-default` | 4.09 → 4.23 | 1 / 33.58 → 5.20 | 1.14 (2,300 / 0) | 1,101,725 (`ccc5ad35be8d`) | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.49 → 1.43 | 1 / 6.49 → 1.56 | 0.25 (185 / 0) | 264,922 (`c19105a60959`) | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.66 → 15.55 | 4 / 27.34 → 19.81 | 1.92 (1,470 / 0) | 2,694,087 (`77c794076b19`) | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.84 → 23.11 | 4 / 63.26 → 22.70 | 3.44 (3,838 / 0) | 5,449,032 (`e0553903efdd`) | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.09 → 4.07 | 1 / 30.18 → 5.46 | 3.45 (5,361 / 0) | 14,142,683 (`07d5a897eb4b`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.43 → 0.43 | 1 / 2.26 → 0.54 | 0.38 (1,071 / 0) | 920,062 (`aa76b8fece8a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.29 → 4.11 | 1 / 23.28 → 4.04 | 3.20 (5,361 / 0) | 14,105,874 (`c6d63b642166`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 2.03 → 2.08 | 1 / 4.67 → 2.19 | 2.05 (1,071 / 0) | 625,085 (`942d8029c0d8`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 45.10 → 45.42 | 4 / 125.33 → 74.09 | 14.78 (16,119 / 0) | 11,424,598 (`05e7b425ede2`) | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 2.01 → 2.04 | 1 / 4.67 → 2.19 | 2.03 (1,071 / 0) | 625,225 (`8aa195ebb10a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 47.89 → 44.79 | 4 / 125.23 → 74.15 | 15.18 (16,119 / 0) | 11,645,935 (`efabe69b36eb`) | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |
| `dyn_easy` (non-reusable) | V29 `j1 == j12` | — | — | 8,332 (`2e6ddc2e4e40`) | Exact R50 bytes (reusable: `5219d74ae5eb`, `j1 == j12 == warm`) |
| `dyn_medium` (non-reusable) | V29 `j1 == j12` | — | — | 10,823 (`aa3304f5fbbf`) | Exact R50 bytes (reusable: `57548d3c6414`, `j1 == j12 == warm`) |
| `dyn_hard` (non-reusable) | V29 `j1 == j12` | — | — | 324,917 (`f7d399f2c116`) | Exact R50 bytes (reusable: `a09403e61843`, `j1 == j12 == warm`) |
| `dyn_medium.stripped` (non-reusable) | V29 `j1 == j12` | — | — | 10,151 (`75df57275209`) | Exact R50 bytes (reusable: `ba58df0b57d4`, `j1 == j12 == warm`) |

- **Exact parity:** All `21/21` baseline + `4/4` non-reusable `dyn_*` indexes are **byte-identical to R50 `a65ab79`**; `0` warm misses, `0` soundness deltas (`Lost exhaustive = 0`, `Open → exhaustive = 0`, `Lost return PCs = 0`, `Lost returns = 0`). Reusable `dyn_*` indexes match internally (`j1 == j12 == warm`) and embed the revision digest in reusable metadata.
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Track 3 black-box challenge suite:** `proof_easy`/`proof_medium`/`proof_hard` (unstripped + stripped) all `j1 == j12 == warm` byte-identical; live persistent MCP runtime session observed `0x401606` (normal + `--faulty`) and `0x401695` and fed `UntrustedProposal` into `proof lemma` (`ExactSmtUnsat`, `Conditional`); Emerald `agbcc` vs. GCC 15 `compare` proved `SanitizeItemId` `Equivalent` (`complete_paths`), and `verify` + `inspect --receipts` emitted `root=4652be209a6451cf73b39a040d86e74ba7e3764146c9d1a5a062f8f703614f70`.

## 54 — Round 52

Frozen Rust commit: `de8bfcb0ab598c6a235ad5edaf30be9314e740aa` (`cert_round.py --jobs 12` fast mode vs rebuilt R51 `9cc7045`). Mode: full, `jobs = 12`, Schema V29 + QIDX v12 + IRPB v4 (all frozen), SM64 roots: `2300`.

- **Wall time:** **`15m18s`** `cert_round.py` (+ `48s` `dyn_*` parity = `16m06s` total), B.1 wall **`354.867 s`** (R51 fast mode: `15m35s` / `361.248 s`).

| Target | R51 → R52 s (B.2) | Left jobs / s → j12 s (B.1) | Warm s (Reused / Misses) | Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn (Δ) |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.009 → 0.009 | 1 / 0.019 → 0.009 | 0.007 (22 / 0) | 6,670 (`686bb210af24`) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.013 → 0.013 | 1 / 0.027 → 0.014 | 0.010 (29 / 0) | 8,002 (`f29fab6708eb`) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.010 → 0.010 | 1 / 0.022 → 0.011 | 0.007 (18 / 0) | 7,127 (`5e2f8d0cc6ca`) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.069 → 0.068 | 1 / 0.187 → 0.074 | 0.037 (100 / 0) | 26,491 (`6e03971ea387`) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.012 | 1 / 0.022 → 0.012 | 0.007 (25 / 0) | 7,159 (`2e8b0b9ef476`) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.019 → 0.018 | 1 / 0.025 → 0.018 | 0.008 (22 / 0) | 6,652 (`e167bfad9832`) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.024 → 0.024 | 1 / 0.041 → 0.024 | 0.009 (23 / 0) | 6,470 (`93581f232f1a`) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.013 → 0.013 | 1 / 0.023 → 0.014 | 0.009 (21 / 0) | 6,825 (`614fda79d44d`) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.36 → 7.32 | 1 / 30.40 → 11.11 | 0.86 (577 / 0) | 351,151 (`1bb941df3149`) | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 9.58 → 9.51 | 4 / 25.19 → 12.42 | 3.99 (15,903 / 0) | 7,312,083 (`87c67e6cfa00`) | 765 / 318 / 708 / 15,282 (0 Δ) |
| `sm64-default` | 4.05 → 4.09 | 1 / 33.10 → 5.29 | 1.14 (2,300 / 0) | 1,101,725 (`ccc5ad35be8d`) | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.47 → 1.41 | 1 / 6.41 → 1.58 | 0.26 (185 / 0) | 264,922 (`c19105a60959`) | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.14 → 15.28 | 4 / 27.11 → 20.06 | 1.88 (1,470 / 0) | 2,694,087 (`77c794076b19`) | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.78 → 22.97 | 4 / 63.57 → 22.83 | 3.41 (3,838 / 0) | 5,449,032 (`e0553903efdd`) | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.05 → 4.00 | 1 / 30.46 → 5.08 | 3.13 (5,361 / 0) | 14,142,683 (`07d5a897eb4b`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.39 → 0.39 | 1 / 2.24 → 0.54 | 0.35 (1,071 / 0) | 920,062 (`aa76b8fece8a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.06 → 3.95 | 1 / 23.17 → 4.02 | 3.21 (5,361 / 0) | 14,105,874 (`c6d63b642166`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 2.03 → 2.05 | 1 / 4.65 → 2.18 | 1.98 (1,071 / 0) | 625,085 (`942d8029c0d8`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 44.22 → 44.40 | 4 / 122.84 → 69.79 | 14.55 (16,119 / 0) | 11,424,598 (`05e7b425ede2`) | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 2.02 → 2.02 | 1 / 4.64 → 2.20 | 1.98 (1,071 / 0) | 625,225 (`8aa195ebb10a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 44.35 → 44.63 | 4 / 122.43 → 70.27 | 14.91 (16,119 / 0) | 11,645,935 (`efabe69b36eb`) | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |
| `dyn_easy` (non-reusable) | V29 `j1 == j12` | — | — | 8,332 (`2e6ddc2e4e40`) | Exact R51/R50 bytes (reusable `cold == warm`: `6f0da3a84072`) |
| `dyn_medium` (non-reusable) | V29 `j1 == j12` | — | — | 10,823 (`aa3304f5fbbf`) | Exact R51/R50 bytes (reusable `cold == warm`: `606cfe3eab17`) |
| `dyn_hard` (non-reusable) | V29 `j1 == j12` | — | — | 324,917 (`f7d399f2c116`) | Exact R51/R50 bytes (reusable `cold == warm`: `568a1761e018`) |
| `dyn_medium.stripped` (non-reusable) | V29 `j1 == j12` | — | — | 10,151 (`75df57275209`) | Exact R51/R50 bytes (reusable `cold == warm`: `3325deaf935e`) |

- **Exact parity:** All `21/21` baseline + `4/4` non-reusable `dyn_*` indexes are **byte-identical to R51 `9cc7045` (and R50 `a65ab79`)**; `0` warm misses, `0` soundness deltas (`Lost exhaustive = 0`, `Open → exhaustive = 0`, `Lost return PCs = 0`, `Lost returns = 0`). Reusable `dyn_*` indexes match internally (`cold == warm`).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Track 5 black-box exam highlights:** `proof_easy.elf` (`clamp_id` unstripped/stripped `ExactSatDrat`, `mod_bucket` `ExactSmtUnsat`, `update_stats` `ExactSmtUnsat`); `proof_medium.elf` (`obf_score` `ExactSatDrat`, `check_session_access` UF self-`compare` `Conditional`, `check_session_access_buggy` backdoor `rcx=0x80000003, rdx=0x0`, `issue_challenge_pair` `Entropy`); `proof_hard.elf` (all safe handlers/hooks + `record_telemetry` `ExactSmtUnsat`, `FaultyHandler::step` `counterexample` at `rdx=0xb16b`, symbolic `ConditionalDispatch` `run_step` `handlers_ok` + `run_masked_hook` `hooks_ok` `Conditional`/`Total`, `handlers_faulty` catching `0x401370` at `r2=0xb16b`); Emerald `agbcc` vs. GCC 15 (`SanitizeItemId` and multi-function `GetItemHoldEffect` both `Equivalent` across compilers).

## 55 — Round 53

Frozen Rust commit: `5b53b15` (`run_cert_round.py --jobs 12` fast mode vs rebuilt R52 `de8bfcb`). Mode: full, `jobs = 12`, Schema V29 + QIDX v12 + IRPB v4 (all frozen), SM64 roots: `2300`.

- **Wall time:** **`16m09s`** total (`cert_round` B.1/B.2/B.3 + `dyn_*` parity), B.1 wall **`350.013 s`** (R52 fast mode: `15m18s` / `354.867 s`).

| Target | R52 → R53 s (B.2) | Left jobs / s → j12 s (B.1) | Warm s (Reused / Misses) | Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn (Δ) |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.010 | 1 / 0.018 → 0.009 | 0.007 (22 / 0) | 6,670 (`686bb210af24`) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.013 → 0.013 | 1 / 0.028 → 0.015 | 0.010 (29 / 0) | 8,002 (`f29fab6708eb`) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.010 → 0.011 | 1 / 0.021 → 0.010 | 0.008 (18 / 0) | 7,127 (`5e2f8d0cc6ca`) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.075 → 0.069 | 1 / 0.189 → 0.070 | 0.039 (100 / 0) | 26,491 (`6e03971ea387`) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.013 | 1 / 0.023 → 0.012 | 0.007 (25 / 0) | 7,159 (`2e8b0b9ef476`) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.020 → 0.019 | 1 / 0.025 → 0.019 | 0.009 (22 / 0) | 6,652 (`e167bfad9832`) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.026 → 0.025 | 1 / 0.043 → 0.025 | 0.009 (23 / 0) | 6,470 (`93581f232f1a`) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.015 → 0.013 | 1 / 0.023 → 0.014 | 0.009 (21 / 0) | 6,825 (`614fda79d44d`) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.53 → 7.36 | 1 / 30.81 → 11.98 | 0.86 (577 / 0) | 351,151 (`1bb941df3149`) | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 9.70 → 10.77 | 4 / 27.98 → 14.67 | 4.52 (15,878 / 0) | 7,592,610 (`fe0ad302c6c5`) | 721 (-44) / 319 (+1) / 754 (+46) / 15,306 (+24) |
| `sm64-default` | 4.19 → 4.07 | 1 / 32.92 → 6.35 | 1.20 (2,300 / 0) | 1,101,725 (`ccc5ad35be8d`) | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.44 → 1.49 | 1 / 6.59 → 1.66 | 0.27 (185 / 0) | 264,922 (`c19105a60959`) | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.75 → 15.66 | 4 / 26.33 → 19.69 | 1.95 (1,470 / 0) | 2,694,087 (`77c794076b19`) | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 23.03 → 23.28 | 4 / 62.61 → 22.46 | 3.54 (3,838 / 0) | 5,449,032 (`e0553903efdd`) | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.11 → 4.16 | 1 / 30.81 → 5.59 | 3.20 (5,361 / 0) | 14,142,683 (`07d5a897eb4b`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.42 → 0.42 | 1 / 2.24 → 0.57 | 0.33 (1,071 / 0) | 920,062 (`aa76b8fece8a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.14 → 4.11 | 1 / 23.27 → 4.00 | 3.23 (5,361 / 0) | 14,105,874 (`c6d63b642166`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 2.07 → 2.06 | 1 / 4.67 → 2.18 | 2.01 (1,071 / 0) | 625,085 (`942d8029c0d8`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 44.80 → 44.93 | 4 / 117.25 → 69.86 | 14.82 (16,119 / 0) | 11,424,598 (`05e7b425ede2`) | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 2.08 → 2.04 | 1 / 4.67 → 2.18 | 1.99 (1,071 / 0) | 625,225 (`8aa195ebb10a`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 43.48 → 43.80 | 4 / 118.62 → 69.18 | 14.62 (16,119 / 0) | 11,645,935 (`efabe69b36eb`) | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |
| `dyn_easy` (non-reusable) | V29 `j1 == j12` | — | — | 8,332 (`2e6ddc2e4e40`) | Exact R52/R51/R50 bytes (reusable `cold == warm`: `1b832b422923`) |
| `dyn_medium` (non-reusable) | V29 `j1 == j12` | — | — | 10,823 (`aa3304f5fbbf`) | Exact R52/R51/R50 bytes (reusable `cold == warm`: `8b2ffbeabb59`) |
| `dyn_hard` (non-reusable) | V29 `j1 == j12` | — | — | 324,917 (`f7d399f2c116`) | Exact R52/R51/R50 bytes (reusable `cold == warm`: `cdf8d5362578`) |
| `dyn_medium.stripped` (non-reusable) | V29 `j1 == j12` | — | — | 10,151 (`75df57275209`) | Exact R52/R51/R50 bytes (reusable `cold == warm`: `c3bd1cb93ef9`) |

- **Exact parity & monotonicity:** All `20/20` non-GBA baseline + `4/4` non-reusable `dyn_*` indexes are **bit-for-bit identical to R52 `de8bfcb` (and R51/R50)**; `0` warm misses across `21/21`. On `emerald`, unmodeled dropped **`17` (`4,081` callers) → `0` (`0` callers)**, `lost_exhaustive = 0`, `changed_exhaustive = 0`, `lost_return_pcs = 0`, `lost_return_counts = 0`, **`24/24` gained `MachineReturn`s byte-audited `[OK]`**, and **`46/46` newly `Exhaustive` switches byte-audited `[OK]`** (`28` bogus interior `sub_1_*` orphans removed, `4` interior entries newly surfaced in newly opened arms).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Track 1 final release-binary verification:** `validate_and_apply` `proved_equivalent`, `validate_and_apply_buggy` `counterexample` (`ReplayedOriginalBodies`), `mod_bucket --houdini` `inconclusive` (`Postcondition from bb23` with full replay), `route_policy_v1 == route_policy_v2` `Equivalent`, `route_policy_v2_buggy` `Divergent` (`original_body_replay`), `check_session_access_buggy` `Divergent` (`ReplayedOriginalBodies`), `issue_challenge_pair` `SharedChannel` `Equivalent` (`premise_ids: ["67ab3ed3..."]`) and `Independent` `Unknown` (`reasons: ["Entropy"]`).

## 56 — Round 54

Frozen Rust commit: `ed6e94c0305818305df8c1e34f1134aa40f114a5` (full-serial `j1 == j12` on all 21 baseline targets + 4 `dyn_*` targets; clean **Schema V30 + QIDX v13 + IRPB v5** cutover vs. R53 V29 `5b53b15` in detached worktree; B.1 wall `950.071 s`, full `cert_round.py` wall `23m31s`, Ryzen 9 9950X, `MemoryMax=32G`).

| Target | R53 → R54 s (B.2) | j1 s → j12 s (B.1) | Warm s (Reused / Misses) | V30 Bytes (`j1 == j12` SHA-256) | Open / Corroborated / Exhaustive / MachineReturn (Δ vs R53) |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.009 | 0.051 → 0.010 | 0.007 (22 / 0) | 6,964 (`7c6c104c8946`) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.014 → 0.014 | 0.048 → 0.014 | 0.010 (29 / 0) | 8,336 (`c541f34b87de`) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.011 → 0.010 | 0.020 → 0.010 | 0.008 (18 / 0) | 7,378 (`fa45fa16e84a`) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.074 → 0.071 | 0.178 → 0.069 | 0.036 (100 / 0) | 27,344 (`f8bc6fbd4892`) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.012 | 0.024 → 0.012 | 0.007 (25 / 0) | 7,425 (`37f58566f0bb`) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.018 → 0.018 | 0.025 → 0.018 | 0.008 (22 / 0) | 6,891 (`2f104dc18e55`) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.024 → 0.024 | 0.042 → 0.023 | 0.009 (23 / 0) | 6,772 (`ff108f3edeaa`) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.013 → 0.013 | 0.022 → 0.014 | 0.009 (21 / 0) | 7,110 (`49a67dd8a2b8`) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.181 → 7.258 | 24.322 → 7.140 | 0.794 (577 / 0) | 360,038 (`e81a4337108c`) | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 10.572 → 10.530 | 77.592 → 10.630 | 4.458 (15,878 / 0) | 7,760,266 (`177a6cb0a452`) | 721 / 319 / 754 / 15,306 (0 Δ) |
| `sm64-default` | 3.949 → 3.968 | 24.814 → 3.953 | 1.090 (2,300 / 0) | 1,127,478 (`561b9fbd35a4`) | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.768 → 1.713 | 5.899 → 1.699 | 0.256 (184 / 0) | 282,741 (`6408f43a877d`) | 60 / 2 / 95 / 251 (0 Δ) |
| `sqlite3.alone` | 14.984 → 14.884 | 61.083 → 15.056 | 1.873 (1,470 / 0) | 2,744,774 (`04cd1cf4bd63`) | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.205 → 22.182 | 185.320 → 22.183 | 3.341 (3,838 / 0) | 5,499,223 (`d7cee4561b44`) | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.923 → 4.950 | 30.329 → 4.894 | 2.842 (5,303 / 0) | 11,599,650 (`4c988616db5c`) | 699 / 2,136 / 2,273 / 5,481 (0 Δ) |
| `libExtensions.alone` | 0.363 → 0.359 | 1.830 → 0.383 | 0.344 (1,072 / 0) | 956,540 (`dab8cf71aaa6`) | 339 / 523 / 1,666 / 783 (0 Δ) |
| `libcocos2d.linked` | 4.965 → 4.952 | 30.333 → 4.950 | 2.867 (5,303 / 0) | 11,554,943 (`9b4b1798fd32`) | 699 / 2,136 / 2,273 / 5,481 (0 Δ) |
| `libExtensions.linked` | 1.650 → 1.643 | 4.113 → 1.650 | 1.622 (1,072 / 0) | 641,652 (`66f31be726a6`) | 339 / 523 / 1,666 / 783 (0 Δ) |
| `GeometryDash.linked` | 28.376 → 28.628 | 184.136 → 28.510 | 11.611 (12,623 / 0) | 8,504,996 (`20dad990c4ab`) | 19,420 / 7,017 / 46,657 / 12,934 (0 Δ) |
| `libExtensions.linked+optin` | 1.662 → 1.656 | 4.125 → 1.639 | 1.652 (1,072 / 0) | 641,757 (`9378ed570af8`) | 339 / 523 / 1,666 / 783 (0 Δ) |
| `GeometryDash.linked+optin` | 28.393 → 28.685 | 184.251 → 28.421 | 11.532 (12,623 / 0) | 8,618,723 (`ea548028b6a3`) | 18,783 / 7,654 / 46,657 / 12,934 (0 Δ) |
| `dyn_easy` | V29 ↔ V30 exact | `j1 == j12` | reusable (30 / 0) | 8,709 (`e608e7bba2de`) | 4 / 5 / 0 / 23 (0 Δ; reusable `cold == warm`: `b84cae7fc79e`) |
| `dyn_medium` | V29 ↔ V30 exact | `j1 == j12` | reusable (51 / 0) | 11,366 (`8089dda6ce76`) | 4 / 12 / 0 / 40 (0 Δ; reusable `cold == warm`: `6fa6ba7abcb1`) |
| `dyn_hard` | V29 ↔ V30 exact | `j1 == j12` | reusable (543 / 0) | 331,235 (`2c6efcb2dc9b`) | 108 / 1,601 / 134 / 516 (0 Δ; reusable `cold == warm`: `ab320a69c447`) |
| `dyn_medium.stripped` | V29 ↔ V30 exact | `j1 == j12` | reusable (50 / 0) | 10,642 (`788438b510d6`) | 4 / 12 / 0 / 40 (0 Δ; reusable `cold == warm`: `0b2ee9352d4c`) |

Note: the host `GeometryDash` binary set differs from the older §55 `PROFILE.md` snapshot (`24,877` open); the R53 baseline row above was built from clean detached `5b53b15` against the exact same host binaries, matching R54 `ed6e94c0` with `0` semantic deltas across all `21/21` baseline + `4/4` `dyn_*` targets.

- **Exact parity & monotonicity:** `21/21` baseline + `4/4` `dyn_*` bit-identical `j1 == j12`, `cold == warm` with `0` warm misses, and `0` lost/changed `Exhaustive`, `0` open→exhaustive, `0` lost `MachineReturn` PCs/counts, `0` changed failure/truncation counts.
- **Emerald QIDX v13 & anchors:** `15,889` functions (`0` failed, `0` unmodeled), `Task_MysteryGift` `37` targets (`5` at `bb133`). Repeated QIDX v13 builds bit-identical (`3bef95073b4db7e202d67b344791884ca05335bd4468c974eb1743414c31f6a6`, `99,329,670` B, magic `IRQIDX\x0d\0`); `archive == qidx` JSON exact match on `--stats` and `--function Task_MysteryGift`; QIDX v12 and V29 archives both rejected outright.
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly witnessed open, `rust_hard` 239 corroborated + 2 newly witnessed open (`0` ambiguous, `0` discrepancies).
- **Live IRPB v5 runtime:** Linux `dyn_medium` `probe` (`14` events), `trace-audit` (`4` newly witnessed open, `0` discrepancies), `diverge` (`NoDivergence`), `dyn_{easy,medium,hard}` `diff-exec` clean boundary stops. GBA Emerald `probe`/`trace-audit` (`ProcessDma3Requests+0x264 -> VBlankIntr+0x58`), `diverge` positive (`keys_a=0, keys_b=1` → `WriteDelta` at `ReadKeys+0x16`), `diff-exec --force-entry` `ExactMatch` on `Random` (`306`/`13` steps) and `SeedRng` (`56`/`8` steps).

## 57 — Round 55

Frozen Rust commit: `19ab514aa01a5171d54ccd7f547c612b7d38a10e` (full-serial `j1 == j12` on all 21 baseline targets; clean **Schema V31 + QIDX v14** cutover vs. R54 V30 `ed6e94c0`; B.1 wall `1319.484 s`, full `cert_round.py` wall `31m45s`, quiet host, RAM builds in `/tmp/r55-{target,build,tmp}`).

| Target | R54 → R55 s (B.2) | j1 s → j12 s (B.1) | Warm s (Reused / Misses) | V31 Bytes (`j1 == j12` SHA-256) | Open / Corroborated / Exhaustive / MachineReturn (Δ vs R54) |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.010 → 0.010 | 0.025 → 0.010 | 0.008 (22 / 0) | 6,989 (`c61b6052ba8c`) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.014 → 0.015 | 0.030 → 0.015 | 0.012 (29 / 0) | 8,363 (`ed7a0fe4f7b9`) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.011 → 0.012 | 0.024 → 0.013 | 0.009 (18 / 0) | 7,405 (`767e50f42f68`) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.074 → 0.079 | 0.217 → 0.087 | 0.047 (100 / 0) | 27,441 (`7f1bdd9f30ed`) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.013 | 0.031 → 0.014 | 0.009 (25 / 0) | 7,424 (`aba60d1d334f`) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.019 → 0.020 | 0.029 → 0.020 | 0.009 (22 / 0) | 6,891 (`75a4be29c4ab`) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.025 → 0.026 | 0.051 → 0.028 | 0.011 (23 / 0) | 6,773 (`b6fc75dd1e40`) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.014 → 0.015 | 0.028 → 0.016 | 0.011 (21 / 0) | 7,111 (`fe8f0dac0d7f`) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.519 → 7.792 | 27.280 → 7.849 | 0.980 (577 / 0) | 360,963 (`87c59966d151`) | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 10.790 → 11.022 | 86.595 → 11.045 | 5.108 (15,878 / 0) | 7,768,915 (`37fb27b00faf`) | 721 / 319 / 754 / 15,306 (0 Δ) |
| `sm64-default` | 4.122 → 4.255 | 27.206 → 4.592 | 1.305 (2,300 / 0) | 1,130,794 (`e42fcb2a4ea6`) | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.433 → 1.515 | 6.173 → 1.533 | 0.285 (185 / 0) | 268,606 (`08ec711e4e99`) | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.204 → 15.736 | 67.116 → 15.729 | 2.149 (1,470 / 0) | 2,752,366 (`47d06ea5e33e`) | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.562 → 22.897 | 200.663 → 22.949 | 3.963 (3,838 / 0) | 5,506,843 (`3303a289c9fe`) | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.031 → 4.318 | 25.705 → 4.317 | 3.510 (5,361 / 0) | 14,212,179 (`29b8dec217dd`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.405 → 0.448 | 2.149 → 0.449 | 0.379 (1,071 / 0) | 932,499 (`34d01f9b43fe`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.043 → 4.301 | 26.274 → 4.433 | 3.545 (5,361 / 0) | 14,173,992 (`a024aab0e086`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 2.057 → 2.124 | 5.175 → 2.193 | 2.054 (1,071 / 0) | 636,644 (`167d7d43b3fe`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 43.985 → 46.305 | 337.653 → 46.515 | 16.876 (16,119 / 0) | 11,746,028 (`32dc6448d917`) | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 2.063 → 2.075 | 5.068 → 2.147 | 2.022 (1,071 / 0) | 636,776 (`808d12ce0af1`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 43.807 → 45.219 | 333.120 → 44.645 | 17.290 (16,119 / 0) | 11,970,549 (`fa69d1d56a87`) | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |

- **Exact parity & monotonicity:** `21/21` baseline bit-identical `j1 == j12`, `cold == warm` with `0` warm misses, and `0` lost/changed `Exhaustive`, `0` open→exhaustive, `0` lost `MachineReturn` PCs/counts.
- **Emerald QIDX v14 & anchors:** `15,889` functions (`0` failed, `0` unmodeled), `Task_MysteryGift` `37` targets (`5` at second site; exact match to R54). Repeated QIDX v14 builds bit-identical (`b18fa95c60d6314ad71abc04ef9e340a0b18a234a88986d010ea1787fc257159`, magic `IRQIDX\x0e\0`, schema `31`); `archive == qidx` exact match on `--stats`, `--stats --format json`, `--list-functions --format json`, and `--function Task_MysteryGift --format json`; QIDX v13 and Schema V30 rejected outright.
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round55-19ab514-evidence.tar.gz` (SHA-256 `d44bc967e146d4728a561370f554d5e30f9f3bdbca5ec676492471ac12123b0f`).

## 58 — Round 56

Frozen Rust commit: `5919d713` (full-serial `j1 == j12` on all 21 baseline targets; **Receipt v3 → v4** cutover with **Schema V31 + QIDX v14** frozen vs. R55 `19ab514a`; B.1 wall `1411.623 s`, full `cert_round.py` wall `33m39s`, quiet host, RAM builds in `/tmp/{custom_ir-target,r55-target,r56-tmp}`).

| Target | R55 → R56 s (B.2) | j1 s → j12 s (B.1) | Warm s (Reused / Misses) | V31 Bytes (`j1 == j12` SHA-256) | Open / Corroborated / Exhaustive / MachineReturn (Δ vs R55) |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.011 → 0.010 | 0.026 → 0.011 | 0.008 (22 / 0) | 6,989 (`c61b6052ba8c`) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.015 → 0.014 | 0.034 → 0.016 | 0.012 (29 / 0) | 8,363 (`ed7a0fe4f7b9`) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.012 → 0.012 | 0.026 → 0.014 | 0.009 (18 / 0) | 7,405 (`767e50f42f68`) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.083 → 0.082 | 0.222 → 0.089 | 0.046 (100 / 0) | 27,441 (`7f1bdd9f30ed`) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.016 → 0.014 | 0.029 → 0.014 | 0.009 (25 / 0) | 7,424 (`aba60d1d334f`) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.020 → 0.019 | 0.032 → 0.022 | 0.010 (22 / 0) | 6,891 (`75a4be29c4ab`) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.027 → 0.026 | 0.053 → 0.028 | 0.011 (23 / 0) | 6,773 (`b6fc75dd1e40`) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.017 → 0.015 | 0.028 → 0.016 | 0.012 (21 / 0) | 7,111 (`fe8f0dac0d7f`) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 8.901 → 9.499 | 28.065 → 7.829 | 0.968 (577 / 0) | 360,963 (`87c59966d151`) | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 11.144 → 10.976 | 90.894 → 12.170 | 5.132 (15,878 / 0) | 7,768,915 (`37fb27b00faf`) | 721 / 319 / 754 / 15,306 (0 Δ) |
| `sm64-default` | 4.299 → 4.277 | 27.894 → 4.185 | 1.291 (2,300 / 0) | 1,130,794 (`e42fcb2a4ea6`) | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.515 → 1.528 | 5.677 → 1.499 | 0.284 (185 / 0) | 268,606 (`08ec711e4e99`) | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 16.280 → 15.979 | 69.046 → 17.184 | 2.130 (1,470 / 0) | 2,752,366 (`47d06ea5e33e`) | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.987 → 22.921 | 205.775 → 30.970 | 4.480 (3,838 / 0) | 5,506,843 (`3303a289c9fe`) | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.693 → 4.514 | 33.104 → 5.707 | 3.596 (5,361 / 0) | 14,212,179 (`29b8dec217dd`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.443 → 0.434 | 2.451 → 0.516 | 0.395 (1,071 / 0) | 932,499 (`34d01f9b43fe`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.389 → 4.352 | 31.758 → 4.942 | 3.564 (5,361 / 0) | 14,173,992 (`a024aab0e086`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 2.095 → 2.099 | 5.570 → 2.143 | 2.068 (1,071 / 0) | 636,644 (`167d7d43b3fe`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 45.047 → 45.281 | 349.334 → 52.567 | 18.854 (16,119 / 0) | 11,746,028 (`32dc6448d917`) | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 2.330 → 2.278 | 5.052 → 2.100 | 2.082 (1,071 / 0) | 636,776 (`808d12ce0af1`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 46.354 → 44.875 | 368.630 → 45.594 | 17.197 (16,119 / 0) | 11,970,549 (`fa69d1d56a87`) | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |

- **Exact parity & monotonicity:** `21/21` baseline bit-identical `j1 == j12`, `21/21` byte-identical R55 ↔ R56 V31 archives, `cold == warm` with `0` warm misses, and `0` lost/changed `Exhaustive`, `0` open→exhaustive, `0` lost `MachineReturn` PCs/counts.
- **Emerald QIDX v14 & anchors:** `15,889` functions (`0` failed, `0` unmodeled). Repeated QIDX v14 builds bit-identical to R55 (`b18fa95c60d6314ad71abc04ef9e340a0b18a234a88986d010ea1787fc257159`, `99,365,187` B, magic `IRQIDX\x0e\0`); `archive == qidx` exact match on `--stats`, `--stats --format json`, `--list-functions --format json`, and `--function Task_MysteryGift --format json`.
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round56-5919d713-evidence.tar.gz` (`158,821` B; SHA-256 `81b52af0e8a4db8ef79e795ebfd421045b657aefdc057269cc6cc3f7eb860f62`; `44/44` OK).

## 59 — Round 57

Frozen Rust commit: `9e241d32` (full-serial `j1 == j12` on all 21 baseline targets; **Receipt v4 → v5**, **IRPB v5 → v6**, and **Schema V31 → V32 + QIDX v14 → v15** vs. rebuilt R56 `5919d713`; B.1 wall `1270.722 s`, B.2+B.3 `9m41s`, quiet host, RAM builds in `/tmp/{custom_ir-target,r57-cert}`). Note: `tools/cert_round.py` checks `INDEX_VERSION` (`32`) on both baseline and candidate, so B.2 canonical inventory parity was run with `baseline` checked at schema `31` and `candidate` at schema `32` via the exact same `cert_round.inventory()` logic.

| Target | R56 → R57 s (B.2) | j1 s → j12 s (B.1) | Warm s (Reused / Misses) | V32 Bytes (`j1 == j12` SHA-256) | Open / Corroborated / Exhaustive / MachineReturn (Δ vs R56) |
| --- | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 0.011 → 0.010 | 0.024 → 0.010 | 0.008 (22 / 0) | 6,990 (`add94349c27f`) | 2 / 1 / 2 / 27 (0 Δ) |
| `c_sys_medium` | 0.015 → 0.014 | 0.029 → 0.015 | 0.012 (29 / 0) | 8,363 (`97169dd11320`) | 3 / 9 / 0 / 23 (0 Δ) |
| `c_sys_hard` | 0.012 → 0.011 | 0.022 → 0.011 | 0.009 (18 / 0) | 7,405 (`f66ba7907957`) | 5 / 2 / 0 / 24 (0 Δ) |
| `cpp_hard` | 0.078 → 0.072 | 0.202 → 0.075 | 0.044 (100 / 0) | 27,442 (`55c82f731749`) | 9 / 39 / 0 / 60 (0 Δ) |
| `abi_hard` | 0.013 → 0.013 | 0.027 → 0.013 | 0.008 (25 / 0) | 7,424 (`a1053c0924c0`) | 3 / 1 / 0 / 22 (0 Δ) |
| `obf_easy` | 0.018 → 0.018 | 0.028 → 0.019 | 0.009 (22 / 0) | 6,893 (`707e9eaef7d2`) | 2 / 2 / 0 / 19 (0 Δ) |
| `obf_medium` | 0.025 → 0.025 | 0.046 → 0.026 | 0.011 (23 / 0) | 6,771 (`505b7e2a5306`) | 3 / 2 / 2 / 20 (0 Δ) |
| `obf_hard` | 0.014 → 0.014 | 0.025 → 0.014 | 0.010 (21 / 0) | 7,110 (`41239d66716a`) | 3 / 1 / 1 / 27 (0 Δ) |
| `rust_hard` | 7.607 → 7.625 | 26.325 → 7.723 | 0.949 (577 / 0) | 360,964 (`200417ff848f`) | 119 / 1,661 / 164 / 533 (0 Δ) |
| `emerald` | 10.768 → 10.791 | 86.402 → 11.455 | 4.969 (15,878 / 0) | 7,768,920 (`6a2ef34b6c2a`) | 721 / 319 / 754 / 15,306 (0 Δ) |
| `sm64-default` | 4.115 → 4.103 | 26.283 → 4.147 | 1.279 (2,300 / 0) | 1,130,794 (`6f1e66e492a1`) | 319 / 0 / 0 / 2,174 (0 Δ) |
| `zlib1.alone` | 1.443 → 1.480 | 5.432 → 1.443 | 0.272 (185 / 0) | 268,606 (`e3556e2cee8a`) | 60 / 2 / 94 / 242 (0 Δ) |
| `sqlite3.alone` | 15.589 → 16.161 | 64.205 → 15.384 | 2.107 (1,470 / 0) | 2,752,367 (`3961f7742ea4`) | 737 / 1,705 / 93 / 2,181 (0 Δ) |
| `fmod.alone` | 22.591 → 22.564 | 194.539 → 22.617 | 3.841 (3,838 / 0) | 5,506,845 (`6ff1e69157f6`) | 1,475 / 442 / 442 / 3,797 (0 Δ) |
| `libcocos2d.alone` | 4.271 → 4.274 | 24.716 → 4.253 | 3.486 (5,361 / 0) | 14,212,181 (`845eea72316c`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.alone` | 0.440 → 0.446 | 2.101 → 0.431 | 0.374 (1,071 / 0) | 932,499 (`1453dbbff4d9`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `libcocos2d.linked` | 4.281 → 4.328 | 24.978 → 4.271 | 3.493 (5,361 / 0) | 14,173,993 (`546f04b6a525`) | 658 / 2,150 / 2,230 / 5,549 (0 Δ) |
| `libExtensions.linked` | 2.030 → 2.056 | 4.827 → 2.021 | 2.013 (1,071 / 0) | 636,644 (`50559ff0020e`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked` | 44.204 → 44.116 | 320.059 → 45.280 | 16.905 (16,119 / 0) | 11,746,026 (`62d1e7939a0d`) | 24,877 / 9,559 / 61,234 / 16,060 (0 Δ) |
| `libExtensions.linked+optin` | 2.055 → 2.049 | 4.906 → 2.042 | 1.998 (1,071 / 0) | 636,774 (`e5043ffd8242`) | 343 / 528 / 1,646 / 775 (0 Δ) |
| `GeometryDash.linked+optin` | 43.882 → 45.662 | 320.330 → 43.708 | 16.801 (16,119 / 0) | 11,970,550 (`63d15f0e4920`) | 23,488 / 10,948 / 61,234 / 16,060 (0 Δ) |

- **Exact parity & monotonicity:** `21/21` baseline bit-identical `j1 == j12`, `21/21` exact canonical inventory parity R56 V31 ↔ R57 V32, `cold == warm` with `0` warm misses, and `0` lost/changed `Exhaustive`, `0` open→exhaustive, `0` lost `MachineReturn` PCs/counts.
- **Emerald QIDX v15 & anchors:** `15,889` functions (`0` failed, `0` `skipped_by_budget`, `0` unsupported, `0` unmodeled). Repeated QIDX v15 builds bit-identical (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B, magic `IRQIDX\x0f\0`); `archive == qidx` exact match on `--stats`, `--stats --format json`, `--list-functions --format json`, `--function Task_MysteryGift --format json`, and `--failures --format json`; V31 archive cleanly rejected (`unsupported index version 31 (expected 32)`).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round57-9e241d32-evidence.tar.gz` (`9,662,905` B; SHA-256 `4dd4776d736b7b86bdb8c9a1c37622e8b96470f184e8ad5072e1c5d2bef63939`; `93/93` OK).

## 60 — Round 58

Frozen Rust commit: `b4608b8d` (`tools/cert_round.py --jobs 12`, fast mode for frozen **Schema V32 / QIDX v15** vs. rebuilt R57 `9e241d32`; total wall `16m23s`, B.1 wall `375.927 s`, quiet host, RAM builds in `/tmp/{custom_ir-target,r58-r57-target}`).

| Target | Left jobs | R57 → R58 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V32 Bytes (SHA-256, `== R57`) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.010 → 0.009 | 0.021 → 0.011 | 0.008 (22 / 0) | 6,990 (`add94349c27f`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.015 → 0.015 | 0.031 → 0.015 | 0.012 (29 / 0) | 8,363 (`97169dd11320`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.012 → 0.011 | 0.023 → 0.012 | 0.009 (18 / 0) | 7,405 (`f66ba7907957`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.079 → 0.078 | 0.222 → 0.087 | 0.047 (100 / 0) | 27,442 (`55c82f731749`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.013 → 0.013 | 0.025 → 0.013 | 0.008 (25 / 0) | 7,424 (`a1053c0924c0`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.019 → 0.020 | 0.029 → 0.020 | 0.009 (22 / 0) | 6,893 (`707e9eaef7d2`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.027 → 0.027 | 0.046 → 0.027 | 0.012 (23 / 0) | 6,771 (`505b7e2a5306`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.015 → 0.015 | 0.025 → 0.016 | 0.011 (21 / 0) | 7,110 (`41239d66716a`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.961 → 8.225 | 33.814 → 12.349 | 1.002 (577 / 0) | 360,964 (`200417ff848f`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 11.541 → 11.322 | 28.434 → 15.357 | 5.164 (15,878 / 0) | 7,768,920 (`6a2ef34b6c2a`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.913 → 4.318 | 36.882 → 6.653 | 1.297 (2,300 / 0) | 1,130,794 (`6f1e66e492a1`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.536 → 1.586 | 6.702 → 1.659 | 0.354 (185 / 0) | 268,606 (`e3556e2cee8a`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 16.344 → 16.742 | 27.847 → 22.710 | 2.100 (1,470 / 0) | 2,752,367 (`3961f7742ea4`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 23.174 → 23.436 | 65.730 → 24.677 | 3.920 (3,838 / 0) | 5,506,845 (`6ff1e69157f6`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.472 → 4.494 | 35.940 → 5.822 | 3.594 (5,361 / 0) | 14,212,181 (`845eea72316c`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.450 → 0.457 | 2.483 → 0.600 | 0.382 (1,071 / 0) | 932,499 (`1453dbbff4d9`) | 343 / 528 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.387 → 4.434 | 27.579 → 4.449 | 3.624 (5,361 / 0) | 14,173,993 (`546f04b6a525`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.059 → 2.090 | 5.184 → 2.352 | 2.044 (1,071 / 0) | 636,644 (`50559ff0020e`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 45.970 → 46.395 | 122.819 → 76.726 | 18.197 (16,119 / 0) | 11,746,026 (`62d1e7939a0d`) | 24,877 / 9,559 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.076 → 2.219 | 5.220 → 2.313 | 2.092 (1,071 / 0) | 636,774 (`e5043ffd8242`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 47.292 → 47.854 | 121.412 → 77.193 | 17.254 (16,119 / 0) | 11,970,550 (`63d15f0e4920`) | 23,488 / 10,948 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1 == j12` (`j4 == j12` on giants), `21/21` byte-for-byte identical R57 ↔ R58 V32 archives, `21/21` `cold == warm` (`0` warm misses), `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns.
- **Emerald QIDX v15:** repeated builds bit-identical to R57 (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B, magic `IRQIDX\x0f\0`); `archive == qidx` exact match on `--stats`, `--stats --format json`, `--list-functions --format json`, `--function Task_MysteryGift --format json`, and `--failures --format json`.
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round58-b4608b8d-evidence.tar.gz` (`107,848` B; SHA-256 `bf8b3e7c30767af393035e046c5019083beeaa5d5a173483f9853c855791d4be`; `18/18` OK).

## 61 — Round 59

Frozen Rust commit: `d22487de` (`tools/cert_round.py --jobs 12`, fast mode for frozen **Schema V32 / QIDX v15** vs. R58 `b4608b8d`; total wall `16m07s` incl. release `emerald_receipt`, B.1 wall `360.248 s`, quiet host, RAM build in `/tmp/custom_ir-target`).

| Target | Left jobs | R58 → R59 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V32 Bytes (SHA-256, `== R58`) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.011 → 0.010 | 0.022 → 0.010 | 0.009 (22 / 0) | 6,990 (`add94349c27f`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.015 → 0.015 | 0.030 → 0.015 | 0.012 (29 / 0) | 8,363 (`97169dd11320`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.013 → 0.012 | 0.025 → 0.012 | 0.009 (18 / 0) | 7,405 (`f66ba7907957`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.078 → 0.077 | 0.208 → 0.083 | 0.046 (100 / 0) | 27,442 (`55c82f731749`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.013 → 0.013 | 0.025 → 0.013 | 0.008 (25 / 0) | 7,424 (`a1053c0924c0`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.019 → 0.019 | 0.029 → 0.019 | 0.009 (22 / 0) | 6,893 (`707e9eaef7d2`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.025 → 0.025 | 0.046 → 0.026 | 0.011 (23 / 0) | 6,771 (`505b7e2a5306`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.014 → 0.014 | 0.026 → 0.016 | 0.010 (21 / 0) | 7,110 (`41239d66716a`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.822 → 7.631 | 31.814 → 11.909 | 0.942 (577 / 0) | 360,964 (`200417ff848f`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 11.066 → 11.075 | 26.571 → 14.414 | 5.010 (15,878 / 0) | 7,768,920 (`6a2ef34b6c2a`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.224 → 4.228 | 34.415 → 6.324 | 1.281 (2,300 / 0) | 1,130,794 (`6f1e66e492a1`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.537 → 1.451 | 6.765 → 1.649 | 0.276 (185 / 0) | 268,606 (`e3556e2cee8a`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.737 → 15.928 | 27.204 → 20.785 | 2.132 (1,470 / 0) | 2,752,367 (`3961f7742ea4`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 23.041 → 23.214 | 62.927 → 23.149 | 3.905 (3,838 / 0) | 5,506,845 (`6ff1e69157f6`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.367 → 4.308 | 34.784 → 5.705 | 3.477 (5,361 / 0) | 14,212,181 (`845eea72316c`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.448 → 0.443 | 2.423 → 0.479 | 0.391 (1,071 / 0) | 932,499 (`1453dbbff4d9`) | 343 / 528 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.301 → 4.383 | 25.781 → 4.331 | 3.558 (5,361 / 0) | 14,173,993 (`546f04b6a525`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.106 → 2.049 | 5.044 → 2.167 | 2.018 (1,071 / 0) | 636,644 (`50559ff0020e`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 45.198 → 45.322 | 121.318 → 71.546 | 16.917 (16,119 / 0) | 11,746,026 (`62d1e7939a0d`) | 24,877 / 9,559 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.079 → 2.075 | 5.067 → 2.161 | 2.016 (1,071 / 0) | 636,774 (`e5043ffd8242`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 46.422 → 45.244 | 120.993 → 71.551 | 16.577 (16,119 / 0) | 11,970,550 (`63d15f0e4920`) | 23,488 / 10,948 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1 == j12` (`j4 == j12` on giants), `21/21` byte-for-byte identical R58 ↔ R59 V32 archives, `21/21` `cold == warm` (`0` warm misses), `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns.
- **Emerald QIDX v15:** bit-identical to R58 (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B, magic `IRQIDX\x0f\0`).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round59-d22487de-evidence.tar.gz` (`123,640` B; SHA-256 `0cb841a1aeb2e303a7cb577f330a08b3a46f9fa9fba4be8c74a743cabb819602`; `13/13` OK).

## 62 — Round 60

Frozen Rust commit: `9aba5e77` (`tools/cert_round.py --jobs 12`, fast mode for frozen **Schema V32 / QIDX v15** vs. R59 `d22487de`; total wall `15m47s`, B.1 wall `359.382 s`, quiet host, RAM build in `/tmp/custom_ir-target`, isolated baseline in `/tmp/custom_ir-baseline-target`).

| Target | Left jobs | R59 → R60 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V32 Bytes (SHA-256, `== R59`) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.011 → 0.010 | 0.019 → 0.010 | 0.008 (22 / 0) | 6,990 (`add94349c27f`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.016 → 0.015 | 0.029 → 0.014 | 0.012 (29 / 0) | 8,363 (`97169dd11320`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.012 → 0.012 | 0.023 → 0.012 | 0.009 (18 / 0) | 7,405 (`f66ba7907957`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.079 → 0.076 | 0.202 → 0.083 | 0.048 (100 / 0) | 27,442 (`55c82f731749`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.014 → 0.014 | 0.024 → 0.012 | 0.009 (25 / 0) | 7,424 (`a1053c0924c0`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.020 → 0.019 | 0.028 → 0.020 | 0.009 (22 / 0) | 6,893 (`707e9eaef7d2`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.026 → 0.026 | 0.044 → 0.026 | 0.011 (23 / 0) | 6,771 (`505b7e2a5306`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.015 → 0.015 | 0.024 → 0.014 | 0.011 (21 / 0) | 7,110 (`41239d66716a`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.721 → 7.807 | 32.124 → 11.376 | 0.983 (577 / 0) | 360,964 (`200417ff848f`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 10.970 → 10.972 | 26.806 → 14.351 | 5.082 (15,878 / 0) | 7,768,920 (`6a2ef34b6c2a`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.203 → 4.215 | 34.831 → 6.212 | 1.283 (2,300 / 0) | 1,130,794 (`6f1e66e492a1`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.481 → 1.552 | 6.693 → 1.627 | 0.282 (185 / 0) | 268,606 (`e3556e2cee8a`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 16.006 → 15.710 | 26.919 → 20.643 | 2.134 (1,470 / 0) | 2,752,367 (`3961f7742ea4`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 23.811 → 23.391 | 62.850 → 23.257 | 4.025 (3,838 / 0) | 5,506,845 (`6ff1e69157f6`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.346 → 4.343 | 34.063 → 5.733 | 3.515 (5,361 / 0) | 14,212,181 (`845eea72316c`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.426 → 0.423 | 2.447 → 0.464 | 0.405 (1,071 / 0) | 932,499 (`1453dbbff4d9`) | 343 / 528 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.358 → 4.318 | 25.589 → 4.486 | 3.552 (5,361 / 0) | 14,173,993 (`546f04b6a525`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.087 → 2.075 | 5.134 → 2.232 | 2.069 (1,071 / 0) | 636,644 (`50559ff0020e`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 44.396 → 44.738 | 121.424 → 70.677 | 16.970 (16,119 / 0) | 11,746,026 (`62d1e7939a0d`) | 24,877 / 9,559 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.074 → 2.093 | 5.141 → 2.223 | 2.056 (1,071 / 0) | 636,774 (`e5043ffd8242`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 45.048 → 44.920 | 120.360 → 70.902 | 16.999 (16,119 / 0) | 11,970,550 (`63d15f0e4920`) | 23,488 / 10,948 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1 == j12` (`j4 == j12` on giants), `21/21` byte-for-byte identical R59 ↔ R60 V32 archives, `21/21` `cold == warm` (`0` warm misses), `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns.
- **Emerald QIDX v15:** bit-identical to R59 (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B, magic `IRQIDX\x0f\0`).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round60-9aba5e77-evidence.tar.gz` (`105,582` B; SHA-256 `c5d69ccb887d5483dd490e173f1920f6dfc978df754f798579df7e5b7b2ec8ed`; `14/14` OK).

## 63 — Round 61

Frozen Rust commit: `2f8a44b2` (`tools/cert_round.py --jobs 12`, fast mode for frozen **Schema V32 / QIDX v15** vs. R60 `9aba5e77`; total wall `15m55s`, B.1 wall `363.441 s`, quiet host, RAM build in `/tmp/custom_ir-target`, isolated baseline in `/tmp/custom_ir-baseline-target`).

| Target | Left jobs | R60 → R61 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V32 Bytes (SHA-256, `== R60`) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.010 → 0.010 | 0.020 → 0.010 | 0.009 (22 / 0) | 6,990 (`add94349c27f`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.015 → 0.014 | 0.031 → 0.014 | 0.012 (29 / 0) | 8,363 (`97169dd11320`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.012 → 0.012 | 0.023 → 0.012 | 0.009 (18 / 0) | 7,405 (`f66ba7907957`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.079 → 0.079 | 0.207 → 0.085 | 0.046 (100 / 0) | 27,442 (`55c82f731749`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.013 → 0.013 | 0.024 → 0.013 | 0.009 (25 / 0) | 7,424 (`a1053c0924c0`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.020 → 0.019 | 0.028 → 0.019 | 0.010 (22 / 0) | 6,893 (`707e9eaef7d2`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.026 → 0.028 | 0.047 → 0.026 | 0.011 (23 / 0) | 6,771 (`505b7e2a5306`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.015 → 0.015 | 0.025 → 0.015 | 0.011 (21 / 0) | 7,110 (`41239d66716a`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.687 → 7.636 | 32.138 → 11.809 | 0.958 (577 / 0) | 360,964 (`200417ff848f`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 11.033 → 10.972 | 26.595 → 14.565 | 5.119 (15,878 / 0) | 7,768,920 (`6a2ef34b6c2a`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.202 → 4.213 | 34.810 → 6.275 | 1.319 (2,300 / 0) | 1,130,794 (`6f1e66e492a1`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.482 → 1.551 | 6.892 → 1.677 | 0.302 (185 / 0) | 268,606 (`e3556e2cee8a`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.785 → 15.696 | 27.606 → 20.812 | 2.137 (1,470 / 0) | 2,752,367 (`3961f7742ea4`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 22.813 → 22.960 | 63.141 → 23.648 | 4.076 (3,838 / 0) | 5,506,845 (`6ff1e69157f6`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.338 → 4.371 | 34.044 → 5.674 | 3.513 (5,361 / 0) | 14,212,181 (`845eea72316c`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.443 → 0.447 | 2.560 → 0.486 | 0.380 (1,071 / 0) | 932,499 (`1453dbbff4d9`) | 343 / 528 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.429 → 4.367 | 25.934 → 4.649 | 3.636 (5,361 / 0) | 14,173,993 (`546f04b6a525`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.126 → 2.072 | 5.102 → 2.186 | 2.048 (1,071 / 0) | 636,644 (`50559ff0020e`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 45.412 → 45.520 | 122.739 → 71.849 | 16.885 (16,119 / 0) | 11,746,026 (`62d1e7939a0d`) | 24,877 / 9,559 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.046 → 2.041 | 5.097 → 2.185 | 2.077 (1,071 / 0) | 636,774 (`e5043ffd8242`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 45.599 → 45.805 | 122.691 → 71.055 | 17.067 (16,119 / 0) | 11,970,550 (`63d15f0e4920`) | 23,488 / 10,948 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1 == j12` (`j4 == j12` on giants), `21/21` byte-for-byte identical R60 ↔ R61 V32 archives, `21/21` `cold == warm` (`0` warm misses), `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns.
- **Emerald QIDX v15:** bit-identical to R57–R60 (`160e4d29bc7eb2b1837c4610cf03ff3a967e23f90fdab6d3cee33b8a6ea571c7`, `99,365,225` B, magic `IRQIDX\x0f\0`).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round61-2f8a44b2-evidence.tar.gz` (`98,898` B; SHA-256 `1d831e3a2c57b5c63ddb38ad093fb8c08d135b8366d8448569d0307ee7dc8c52`; `14/14` OK).

## 64 — Round 62

Frozen Rust commit: `ff7ce2e5` (test/scorecard commit `ce8376ac`; `tools/cert_round.py --jobs 12`, fast mode for frozen **Schema V32 / QIDX v15** vs. R61 `2f8a44b2`; total wall `15m30s`, B.1 wall `353.382 s`, quiet host, RAM build in `/tmp/custom_ir-target`, isolated baseline in `/tmp/custom_ir-baseline-target`).

| Target | Left jobs | R61 → R62 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V32 Bytes (SHA-256, `== R61`) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.010 → 0.010 | 0.022 → 0.010 | 0.008 (22 / 0) | 6,990 (`add94349c27f`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.014 → 0.015 | 0.032 → 0.014 | 0.012 (29 / 0) | 8,363 (`97169dd11320`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.012 → 0.012 | 0.025 → 0.011 | 0.010 (18 / 0) | 7,405 (`f66ba7907957`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.076 → 0.078 | 0.204 → 0.079 | 0.047 (100 / 0) | 27,442 (`55c82f731749`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.013 → 0.013 | 0.024 → 0.012 | 0.008 (25 / 0) | 7,424 (`a1053c0924c0`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.020 → 0.020 | 0.027 → 0.019 | 0.009 (22 / 0) | 6,893 (`707e9eaef7d2`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.027 → 0.027 | 0.046 → 0.025 | 0.011 (23 / 0) | 6,771 (`505b7e2a5306`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.015 → 0.015 | 0.023 → 0.014 | 0.011 (21 / 0) | 7,110 (`41239d66716a`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.742 → 7.757 | 31.997 → 11.251 | 0.957 (577 / 0) | 360,964 (`200417ff848f`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 10.841 → 10.756 | 26.853 → 14.029 | 4.997 (15,878 / 0) | 7,768,920 (`6a2ef34b6c2a`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.107 → 4.154 | 34.773 → 6.050 | 1.294 (2,300 / 0) | 1,130,794 (`6f1e66e492a1`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.477 → 1.466 | 6.715 → 1.688 | 0.271 (185 / 0) | 268,606 (`e3556e2cee8a`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.365 → 15.447 | 27.089 → 20.403 | 2.090 (1,470 / 0) | 2,752,367 (`3961f7742ea4`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 22.701 → 22.641 | 62.109 → 22.516 | 3.827 (3,838 / 0) | 5,506,845 (`6ff1e69157f6`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.281 → 4.255 | 33.609 → 5.562 | 3.473 (5,361 / 0) | 14,212,181 (`845eea72316c`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.436 → 0.422 | 2.476 → 0.453 | 0.387 (1,071 / 0) | 932,499 (`1453dbbff4d9`) | 343 / 528 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.313 → 4.279 | 24.778 → 4.264 | 3.471 (5,361 / 0) | 14,173,993 (`546f04b6a525`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.039 → 2.052 | 5.049 → 2.210 | 2.038 (1,071 / 0) | 636,644 (`50559ff0020e`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 44.141 → 43.941 | 120.300 → 68.674 | 16.723 (16,119 / 0) | 11,746,026 (`62d1e7939a0d`) | 24,877 / 9,559 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.058 → 2.040 | 5.040 → 2.217 | 2.024 (1,071 / 0) | 636,774 (`e5043ffd8242`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 44.020 → 44.275 | 118.911 → 68.760 | 16.848 (16,119 / 0) | 11,970,550 (`63d15f0e4920`) | 23,488 / 10,948 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1 == j12` (`j4 == j12` on giants), `21/21` byte-for-byte identical R61 ↔ R62 V32 archives, `21/21` `cold == warm` (`0` warm misses), `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns.
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round62-ff7ce2e5-evidence.tar.gz` (`11,674` B; SHA-256 `bb5c43dc2899021dc11f74a1f8825a11bcba8838974f5360c4c176642e8fa49e`; contains `cert_b_summary.md`, `cert_b_summary.json`, `SHA256SUMS`).

## 65 — Round 63

Frozen Rust commit: `8eda135e` (`tools/cert_round.py --jobs 12 --baseline-version 32`, fast mode for **Schema V33 / QIDX v15** vs. R62 V32 `ff7ce2e5`; `tools/cert_round.py` normalizer `c507f9c8`; total wall `15m38s`, B.1 wall `355.266 s`, quiet host, RAM build in `/tmp/custom_ir-target`).

| Target | Left jobs | R62 → R63 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V33 Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.011 → 0.009 | 0.020 → 0.011 | 0.008 (22 / 0) | 6,992 (`4ffb362bc170`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.014 → 0.014 | 0.033 → 0.015 | 0.011 (29 / 0) | 8,363 (`9294fc567f7d`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.011 → 0.011 | 0.022 → 0.012 | 0.009 (18 / 0) | 7,405 (`f260f3353a3f`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.075 → 0.074 | 0.203 → 0.081 | 0.042 (100 / 0) | 27,441 (`c1b8ce71a6b7`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.013 → 0.013 | 0.025 → 0.013 | 0.008 (25 / 0) | 7,426 (`6a3dc7e9b0c6`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.019 → 0.018 | 0.027 → 0.019 | 0.009 (22 / 0) | 6,892 (`88dd61c4a629`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.025 → 0.025 | 0.046 → 0.025 | 0.011 (23 / 0) | 6,772 (`8b749c167b4b`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.014 → 0.014 | 0.025 → 0.014 | 0.010 (21 / 0) | 7,110 (`21949ec83b96`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.624 → 7.651 | 32.008 → 11.348 | 0.965 (577 / 0) | 360,964 (`c1c5dc173581`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 10.789 → 10.573 | 26.574 → 14.034 | 5.027 (15,878 / 0) | 7,768,921 (`4a40974a8dd4`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.263 → 4.172 | 34.522 → 6.031 | 1.286 (2,300 / 0) | 1,130,794 (`357b3c155402`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.494 → 1.462 | 6.658 → 1.647 | 0.289 (185 / 0) | 268,606 (`595d4e8068d9`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.397 → 15.416 | 26.472 → 20.292 | 2.108 (1,470 / 0) | 2,752,367 (`84fc5a71ccbb`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 22.841 → 22.412 | 62.319 → 22.682 | 3.861 (3,838 / 0) | 5,506,845 (`51abc672d38d`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.230 → 4.282 | 33.925 → 5.695 | 3.471 (5,361 / 0) | 14,212,181 (`2f7bc6d2ff1c`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.427 → 0.424 | 2.422 → 0.469 | 0.394 (1,071 / 0) | 932,499 (`93d713fbfc00`) | 343 / 528 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.316 → 4.280 | 24.752 → 4.304 | 3.490 (5,361 / 0) | 14,173,993 (`7e07c5f3c441`) | 658 / 2,150 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.059 → 2.026 | 5.016 → 2.175 | 2.027 (1,071 / 0) | 636,644 (`20d184787a10`) | 343 / 528 / 1,646 / 775 |
| `libExtensions.linked+optin` | 1 | 2.057 → 2.054 | 5.018 → 2.185 | 2.027 (1,071 / 0) | 636,774 (`f5c3fc58d5b4`) | 343 / 528 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 44.142 → 44.012 | 120.438 → 69.975 | 16.682 (16,119 / 0) | 11,752,489 (`3c44860a8c07`) | 24,877 / 9,559 / 61,234 / 16,060 |
| `GeometryDash.linked+optin` | 4 | 44.144 → 46.073 | 119.129 → 70.074 | 17.311 (16,119 / 0) | 11,979,649 (`39c9d3e94788`) | 23,488 / 10,948 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1 == j12` (`j4 == j12` on giants), `21/21` exact soundness & `LiveEpoch`-normalized V32↔V33 site parity (only intentional schema-V33 `installed.evidence.{mode: "live_epoch", crossings}` tag rename on `1,264` rows in `GeometryDash.linked`), `21/21` `cold == warm` (`0` warm misses), `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns.
- **V33 feature corpus hits:** `0` `CapturedTarget` and `0` `secondary_rtti` across all 21 archives (both verified in unit/semantic-matrix tests). Read-only funnel on `GeometryDash.linked`: `934` corroborated `vptr > 0` `table_run` sites passed the site filter (`130` skipped as `installed`), `0` constructor pairs satisfied the strict no-intervening-call same-constructor epoch rule, `585` `open` `vptr > 0` sites are outside v1 scope, `1,264` `installed` sites are all `live_epoch`, and `22,130 / 24,877` open sites (`89%`) are `no_table_stored_at_the_vptr_offset_reaches_the_slot` (`21,940` at `vptr == 0`).
- **Emerald QIDX v15:** `99,365,225` B, SHA-256 `d9b3b4dcd6a9f1c46c84460dcbb3df1c4ecc8805f96ff9830ee359962bd09022`.
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round63-8eda135e-evidence.tar.gz` (`12,703` B; SHA-256 `d0c84b95ca1d3206ea1d5427cb627bb32fede932bd0fb37d33cec1b2e251e84b`; contains `cert_b_summary.md`, `cert_b_summary.json`, `SHA256SUMS`).

## 66 — Round 64

Frozen Rust commit: `b7501fca` (`tools/cert_round.py --jobs 12 --baseline-version 33`, fast mode for **Schema V34 / QIDX v15** vs. R63 V33 `8eda135e`; B.1 wall `360.086 s`, B.2+B.3 wall `9m44s`, quiet host, RAM build in `/tmp/custom_ir-target`).

| Target | Left jobs | R63 → R64 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V34 Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.011 → 0.010 | 0.021 → 0.010 | 0.009 (22 / 0) | 6,991 (`251d4b106fae`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.016 → 0.015 | 0.032 → 0.015 | 0.012 (29 / 0) | 8,364 (`bc21c94b03e0`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.013 → 0.011 | 0.025 → 0.012 | 0.009 (18 / 0) | 7,404 (`0e6e085c9992`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.080 → 0.078 | 0.214 → 0.082 | 0.050 (100 / 0) | 27,440 (`6d8c1b2c9ed6`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.013 → 0.013 | 0.026 → 0.012 | 0.008 (25 / 0) | 7,426 (`f068c2668173`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.019 → 0.019 | 0.029 → 0.020 | 0.010 (22 / 0) | 6,893 (`55da37c705b1`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.026 → 0.026 | 0.046 → 0.026 | 0.011 (23 / 0) | 6,773 (`2bd3b52b190b`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.015 → 0.014 | 0.025 → 0.016 | 0.011 (21 / 0) | 7,111 (`b04e6577cb5c`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.729 → 7.705 | 32.430 → 11.944 | 0.968 (577 / 0) | 360,962 (`e18c89005e7c`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 10.931 → 10.978 | 26.994 → 14.661 | 5.037 (15,878 / 0) | 7,768,921 (`a2a038416666`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.229 → 4.189 | 35.729 → 6.106 | 1.309 (2,300 / 0) | 1,130,794 (`59e89149568d`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.475 → 1.504 | 6.816 → 1.667 | 0.291 (185 / 0) | 268,606 (`dc6f1cbd734b`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.759 → 15.734 | 27.429 → 20.678 | 2.297 (1,470 / 0) | 2,752,367 (`54bfdaf73907`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 23.239 → 23.000 | 63.403 → 23.365 | 3.871 (3,838 / 0) | 5,506,845 (`ec19a1454437`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.262 → 4.311 | 34.576 → 5.808 | 3.540 (5,361 / 0) | 14,211,897 (`f0c1baa390ee`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.421 → 0.434 | 2.434 → 0.485 | 0.381 (1,071 / 0) | 939,231 (`a0ac358c050a`) | 329 / 542 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.162 → 4.300 | 25.461 → 4.358 | 3.537 (5,361 / 0) | 14,176,422 (`762d696b68d9`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.035 → 2.064 | 5.093 → 2.217 | 2.024 (1,071 / 0) | 647,049 (`2cd8d34949cc`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 44.340 → 44.401 | 120.376 → 70.882 | 16.998 (16,119 / 0) | 11,887,452 (`4354738807da`) | 24,510 / 9,926 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.080 → 2.045 | 5.084 → 2.245 | 2.005 (1,071 / 0) | 647,193 (`2b01e1b94df2`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 44.456 → 45.334 | 120.500 → 71.051 | 16.937 (16,119 / 0) | 11,988,094 (`b84cb05145c3`) | 23,484 / 10,952 / 61,234 / 16,060 |

### V33 → V34 additive corroboration & corpus-hit audit

| Target | Sites | CapturedTarget | LinkedImport crossings | Stability viol | secondary_rtti (witnesses) | Pos-vptr / Non-corrob viol | linked_captured_helpers |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `libcocos2d.alone` | 5,038 | 0 | 0 | 0 | 1 (8) | 0 / 0 | 0 |
| `libExtensions.alone` | 2,517 | 0 | 0 | 0 | 14 (54) | 0 / 0 | 0 |
| `libcocos2d.linked` | 5,038 | 0 | 0 | 0 | 1 (8) | 0 / 0 | 1 |
| `libExtensions.linked` | 2,517 | 0 | 0 | 0 | 14 (54) | 0 / 0 | 152 |
| `GeometryDash.linked` | 95,670 | 363 | 363 | 0 | 4 (7) | 0 / 0 | 244 |
| `libExtensions.linked+optin` | 2,517 | 0 | 0 | 0 | 14 (54) | 0 / 0 | 152 |
| `GeometryDash.linked+optin` | 95,670 | 0 | 0 | 0 | 4 (7) | 0 / 0 | 244 |

All other 14 targets had `0` `CapturedTarget`, `0` `secondary_rtti`, `0` `linked_captured_helpers`, and `0` site diffs vs. R63 V33.

- **Exact parity & monotonicity:** `21/21` bit-identical `j1 == j12` (`j4 == j12` on giants), `21/21` strict V33→V34 additive-corroboration pass (`0` lost exhaustive, `0` changed exhaustive targets, `0` open → exhaustive, `0` lost return PCs, `0` lost returns, `0` unexpected site diffs), `21/21` `cold == warm` (`0` warm misses).
- **GD `+optin` transition:** all `363` `GeometryDash.linked` `CapturedTarget` sites (`0` setting `observed_vptr_stability`) transition to `corroborated:live_epoch` under `--observed-vptr-stability`.
- **Spot audit:** `0x140091580→0x1400915c8` (`GeometryDash.linked`) `corroborated` via `linked_import` (`observed_vptr_stability: false`); `0x14003fd10` (`GeometryDash.linked`) `corroborated` with both `0x14003fd70` and `0x140144a40` (3 witnesses); `0x18006b2b0` (`libcocos2d.linked`) `corroborated` with 8 witnesses (8 ctors); `0x1800528ad` (`libcocos2d.linked`) remained `open` (ctor `0x180050920` recorded `rec_stores=1, sec_stores=0` after soundness tightening).
- **Emerald QIDX v15:** `99,365,225` B, repeated-build SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (0-byte diff on `--stats`, `--function Random`, `--open-breakdown` JSON parity).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round64-b7501fca-evidence.tar.gz` (`17,660` B; SHA-256 `b1e98b7daac0fd533ecc3e068b419ef7e37092304ac3107464e85eb504f304d8`; `7/7` `sha256sum -c` OK, `0` forbidden files).

## 67 — Round 65

Frozen Rust commit: `e087a87f` (`tools/cert_round.py --jobs 12`, fast mode for frozen **Schema V34 / QIDX v15** vs. R64 V34 `b7501fca`; total wall `15m56s`, B.1 wall `365.085 s`, quiet host, RAM build in `/tmp/custom_ir-target`).

| Target | Left jobs | R64 → R65 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V34 Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.011101 → 0.010972 | 0.019621 → 0.009548 | 0.008984 (22 / 0) | 6,991 (`251d4b106fae`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.016055 → 0.015178 | 0.030371 → 0.014842 | 0.012085 (29 / 0) | 8,364 (`bc21c94b03e0`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.012869 → 0.012304 | 0.023074 → 0.011085 | 0.009028 (18 / 0) | 7,404 (`0e6e085c9992`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.083613 → 0.083544 | 0.214511 → 0.083391 | 0.048594 (100 / 0) | 27,440 (`6d8c1b2c9ed6`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.013584 → 0.014137 | 0.024153 → 0.012115 | 0.009372 (25 / 0) | 7,426 (`f068c2668173`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.020589 → 0.020443 | 0.028036 → 0.018888 | 0.01054 (22 / 0) | 6,893 (`55da37c705b1`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.026368 → 0.026616 | 0.045036 → 0.025938 | 0.011513 (23 / 0) | 6,773 (`2bd3b52b190b`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.015287 → 0.015165 | 0.02363 → 0.014555 | 0.011142 (21 / 0) | 7,111 (`b04e6577cb5c`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.894756 → 7.900126 | 32.425289 → 11.675747 | 0.977765 (577 / 0) | 360,962 (`e18c89005e7c`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 10.623531 → 11.012816 | 26.8808 → 14.464467 | 5.150259 (15,878 / 0) | 7,768,921 (`a2a038416666`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.260282 → 4.194207 | 34.895705 → 6.309572 | 1.305489 (2,300 / 0) | 1,130,794 (`59e89149568d`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.481624 → 1.51738 | 6.884502 → 1.679565 | 0.304654 (185 / 0) | 268,606 (`dc6f1cbd734b`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.712718 → 15.713912 | 27.508128 → 20.848632 | 2.151819 (1,470 / 0) | 2,752,367 (`54bfdaf73907`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 23.207041 → 23.155793 | 63.556226 → 23.419081 | 3.933617 (3,838 / 0) | 5,506,845 (`ec19a1454437`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.422197 → 4.384277 | 34.292052 → 5.749306 | 3.540407 (5,361 / 0) | 14,211,897 (`f0c1baa390ee`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.447594 → 0.454429 | 2.516542 → 0.473763 | 0.388978 (1,071 / 0) | 939,231 (`a0ac358c050a`) | 329 / 542 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.408547 → 4.399702 | 25.557712 → 4.323584 | 3.599815 (5,361 / 0) | 14,176,422 (`762d696b68d9`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.085915 → 2.139249 | 5.165031 → 2.221703 | 2.07737 (1,071 / 0) | 647,049 (`2cd8d34949cc`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 45.619756 → 45.490253 | 122.168037 → 74.095559 | 17.179255 (16,119 / 0) | 11,887,452 (`4354738807da`) | 24,510 / 9,926 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.084555 → 2.091075 | 5.137743 → 2.225727 | 2.065087 (1,071 / 0) | 647,193 (`2b01e1b94df2`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 44.860233 → 44.889086 | 122.531524 → 73.967734 | 17.069775 (16,119 / 0) | 11,988,094 (`b84cb05145c3`) | 23,484 / 10,952 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1/j4 == j12`, `21/21` byte-identical R64↔R65 V34 archives (`0` diffs, `0` soundness deltas, `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns), `21/21` `cold == warm` (`0` warm misses).
- **Emerald QIDX v15:** `99,365,225` B, repeated-build SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64; 0-byte diff Archive == QIDX == MCP on `--stats` 3,680 B, `--function Random` 6,702 B, `--open-breakdown` 4,467 B, and `--field-search +0x4 --limit 5` 2,532 B).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **`PlayLayer` (`0x1407d59b8`) retention note:** In both standalone and linked `GeometryDash.linked`, `--table-entries 0x1407d59b8` reports `0` retained `slot_inventory` words and surfaces `6` corroborated `FieldWriter` witnesses (`+0x1c8`, `+0x408`, `+0x430`, `+0x480`) in the separate `unretained_placements` lane (exact-base `PlayLayer [RTTI]` label only).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round65-e087a87f-evidence.tar.gz` (`19,110` B; SHA-256 `158f4b98051c2a5605adca326f1ab07701f12236d155f0c9aaef6b38241110e4`; `11/11` `sha256sum -c` OK, `0` forbidden files).

## 68 — Round 66

Frozen Rust commit: `2104cd90` (`2104cd90f19d27b66a9bc1240107079a3f564394`; **Schema V34**, **QIDX v15**, and all 10 other `versions.toml` formats 100% frozen; **`0` lines changed** in `versions.toml` and `Cargo.lock`). Quiet-host `tools/cert_round.py --jobs 12` vs. R65 `e087a87f`: total `15m31s`, B.1 wall `352.554 s` (`j4==j12` on giants, parallel waves).

| Target | Left jobs | R65 → R66 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V34 Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.010921 → 0.009968 | 0.019496 → 0.009224 | 0.008221 (22 / 0) | 6,991 (`251d4b106fae`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.014616 → 0.014487 | 0.029912 → 0.014587 | 0.012119 (29 / 0) | 8,364 (`bc21c94b03e0`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.011358 → 0.011415 | 0.022015 → 0.011694 | 0.008882 (18 / 0) | 7,404 (`0e6e085c9992`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.07394 → 0.071926 | 0.199699 → 0.077788 | 0.045548 (100 / 0) | 27,440 (`6d8c1b2c9ed6`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.01271 → 0.012712 | 0.022933 → 0.01196 | 0.008458 (25 / 0) | 7,426 (`f068c2668173`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.019259 → 0.019118 | 0.025781 → 0.018653 | 0.008795 (22 / 0) | 6,893 (`55da37c705b1`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.02501 → 0.024673 | 0.043781 → 0.025726 | 0.010704 (23 / 0) | 6,773 (`2bd3b52b190b`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.013748 → 0.013708 | 0.023584 → 0.013501 | 0.010397 (21 / 0) | 7,111 (`b04e6577cb5c`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.686009 → 7.643124 | 31.714461 → 11.297948 | 0.894107 (577 / 0) | 360,962 (`e18c89005e7c`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 10.863625 → 10.750726 | 26.45562 → 14.210808 | 5.053272 (15,878 / 0) | 7,768,921 (`a2a038416666`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.135293 → 4.108614 | 34.599761 → 5.966155 | 1.26602 (2,300 / 0) | 1,130,794 (`59e89149568d`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.524553 → 1.453842 | 6.700703 → 1.666979 | 0.274924 (185 / 0) | 268,606 (`dc6f1cbd734b`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.407231 → 15.506243 | 26.898352 → 20.269478 | 2.100041 (1,470 / 0) | 2,752,367 (`54bfdaf73907`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 22.520487 → 22.494431 | 61.679117 → 22.482939 | 3.881744 (3,838 / 0) | 5,506,845 (`ec19a1454437`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.265091 → 4.267804 | 34.562917 → 5.468488 | 3.538291 (5,361 / 0) | 14,211,897 (`f0c1baa390ee`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.432369 → 0.430709 | 2.460651 → 0.467121 | 0.386315 (1,071 / 0) | 939,231 (`a0ac358c050a`) | 329 / 542 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.282603 → 4.309093 | 24.723667 → 4.287172 | 3.604755 (5,361 / 0) | 14,176,422 (`762d696b68d9`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.084812 → 2.053483 | 5.072451 → 2.165027 | 2.048452 (1,071 / 0) | 647,049 (`2cd8d34949cc`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 44.206921 → 44.965466 | 118.466575 → 69.477352 | 16.783777 (16,119 / 0) | 11,887,452 (`4354738807da`) | 24,510 / 9,926 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.057256 → 2.05803 | 5.04268 → 2.128546 | 2.044158 (1,071 / 0) | 647,193 (`2b01e1b94df2`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 43.630116 → 43.950445 | 119.155346 → 69.738755 | 16.774143 (16,119 / 0) | 11,988,094 (`b84cb05145c3`) | 23,484 / 10,952 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1/j4 == j12`, `21/21` byte-identical R65↔R66 V34 archives (`0` diffs, `0` soundness deltas, `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns), `21/21` `cold == warm` (`0` warm misses).
- **Pseudocode & query compression (`tools/pseudo_scorecard.py`, R65 `e087a87f` → R66 `2104cd90`):**
  - Standard 9-target: `418 → 416` lines, `4,480 → 3,992` tokens (`-10.9%`), `37,250 → 33,790 B`, `FPPol 3→0`, `Cct6 1→0`, `9/9` `--pseudo-strict` OK.
  - FP targets (`--assume-default-mxcsr`): `102 → 98` lines, `1,927 → 1,289` tokens (`-33.1%`), `10,426 → 8,366 B`, `FPPol 23→0`, `2/2` `--pseudo-strict` OK.
  - Large-PE stress lane (`GeometryDash.exe`): `0x140512390` standalone `109,990 → 79,801 B` (`-27.4%`, `FPPol 45→0`, `Cct6 33→0`, `RepLHS 111→8`, `P95L 188→109`, OK); `0x140471660` standalone `19,345 → 13,711 B` (`-29.1%`, OK); `0x140512390` indexed assumed-default `129,046 → 95,488 B` (`-26.0%`, `RetPush 13→0`, `RepLHS 102→3`, OK); `0x140471660` indexed assumed-default `22,781 → 17,174 B` (`-24.6%`, `RetPush 3→1`, OK); `0x140470d30` compact `--function` `27,814 → 12,299 B` (`-55.8%`, `Phys 207→123`, `QIDX == MCP` exact for compact, `--verbose`, and R65-identical JSON `169,570` B).
  - `PlayLayer` (`0x140512390`) indexed checked `pseudo`: `138,580 → 103,237 B` (`-25.5%`), `32,440 → 22,258` lexical tokens (`-31.4%`), `FPPol 0`, `Cct6 0`, `RepLHS 2`, `RetPush 1`; `--around-pc 0x140512659 --radius-blocks 2` `7,672 B` (`11/469` blocks); `--slice-to site:bb10:0 --limit-blocks 24` `7,498 B` (`6/469` blocks, `6/6` retained slice blocks shown); standalone `--assume-default-mxcsr` succeeds (`105,193 B`) with `188` partial-region functions disclosed.
- **Emerald QIDX v15:** `99,365,225` B, repeated-build SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64/R65; `0`-byte diff Archive == QIDX == MCP across `--stats` `4,147` B, `--function Random` compact `1,344` B, `--verbose` `1,306` B, JSON `6,702` B, `--open-breakdown` `2,828` B, and `--field-search +0x4 --limit 5` `1,482` B).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round66-2104cd90-evidence.tar.gz` (`63,445` B; SHA-256 `6ba4a8c4145a40d1ed32b185792318a1f65424f0d84ed9af5835c27df7a8fff6`; `9/9` `sha256sum -c` OK, `0` forbidden files).

## 69 — Round 67

Frozen Rust commit: `5a9fca8c` (`5a9fca8ca557f8044ac9a85118a7f42a6cb460ab`; **IRPB v6 → v7**; **Schema V34**, **QIDX v15**, and all 10 other `versions.toml` formats 100% frozen; **`0` lines changed** in `Cargo.lock`). Quiet-host `tools/cert_round.py --jobs 12` vs. R66 `2104cd90`: total `15m29s`, B.1 wall `352.387 s` (`j4==j12` on giants, parallel waves).

| Target | Left jobs | R66 → R67 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V34 Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.010368 → 0.009524 | 0.020554 → 0.010688 | 0.007752 (22 / 0) | 6,991 (`251d4b106fae`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.014506 → 0.013924 | 0.029597 → 0.015631 | 0.011069 (29 / 0) | 8,364 (`bc21c94b03e0`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.011331 → 0.011172 | 0.02246 → 0.012004 | 0.008276 (18 / 0) | 7,404 (`0e6e085c9992`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.073765 → 0.075887 | 0.204229 → 0.081161 | 0.04496 (100 / 0) | 27,440 (`6d8c1b2c9ed6`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.013188 → 0.012964 | 0.025068 → 0.011893 | 0.008435 (25 / 0) | 7,426 (`f068c2668173`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.019461 → 0.018709 | 0.027134 → 0.01891 | 0.009326 (22 / 0) | 6,893 (`55da37c705b1`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.0254 → 0.024881 | 0.044544 → 0.026275 | 0.01099 (23 / 0) | 6,773 (`2bd3b52b190b`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.014619 → 0.013852 | 0.023567 → 0.014017 | 0.010429 (21 / 0) | 7,111 (`b04e6577cb5c`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.70931 → 7.625235 | 31.843712 → 11.569356 | 0.970077 (577 / 0) | 360,962 (`e18c89005e7c`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 10.76144 → 10.789843 | 26.455554 → 14.082555 | 5.056135 (15878 / 0) | 7,768,921 (`a2a038416666`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.113017 → 4.165555 | 34.043003 → 6.260985 | 1.248445 (2300 / 0) | 1,130,794 (`59e89149568d`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.52905 → 1.455911 | 6.450026 → 1.644801 | 0.274933 (185 / 0) | 268,606 (`dc6f1cbd734b`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.450246 → 15.618612 | 27.005903 → 20.236886 | 2.088562 (1470 / 0) | 2,752,367 (`54bfdaf73907`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 22.556879 → 21.909395 | 61.820196 → 22.503395 | 3.827535 (3838 / 0) | 5,506,845 (`ec19a1454437`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.228175 → 4.316638 | 33.852251 → 5.6132 | 3.473343 (5361 / 0) | 14,211,897 (`f0c1baa390ee`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.43072 → 0.439264 | 2.40149 → 0.459783 | 0.391213 (1071 / 0) | 939,231 (`a0ac358c050a`) | 329 / 542 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.243485 → 4.260831 | 24.707822 → 4.287393 | 3.565166 (5361 / 0) | 14,176,422 (`762d696b68d9`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.070319 → 2.036492 | 4.979181 → 2.202638 | 2.043106 (1071 / 0) | 647,049 (`2cd8d34949cc`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 43.991197 → 43.879936 | 118.843393 → 69.38179 | 16.80287 (16119 / 0) | 11,887,452 (`4354738807da`) | 24,510 / 9,926 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.055717 → 2.076126 | 4.976903 → 2.22074 | 2.034815 (1071 / 0) | 647,193 (`2b01e1b94df2`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 43.842352 → 43.963656 | 118.347494 → 69.587193 | 16.806971 (16119 / 0) | 11,988,094 (`b84cb05145c3`) | 23,484 / 10,952 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1/j4 == j12`, `21/21` byte-identical R66↔R67 V34 archives (`0` diffs, `0` soundness deltas, `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns), `21/21` `cold == warm` (`0` warm misses).
- **Emerald QIDX v15:** SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64/R65/R66).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round67-5a9fca8c-evidence.tar.gz` (`115,417` B; SHA-256 `2060aa662d0f26bef3c43544ce2cdbf948b77bdc0ffe586a9164673bbcf3c876`; `29/29` `sha256sum -c` OK, `0` forbidden files).

## 70 — Round 68

Frozen Rust commit: `a8b7a050` (`a8b7a050d307736d4136e2a929a7dd948bf7a54e`; adds **`[patch_set] version = 1`**; **Schema V34**, **QIDX v15**, **IRPB v7**, and all 10 other `versions.toml` formats 100% frozen; **`0` lines changed** in `Cargo.lock`). Quiet-host `tools/cert_round.py --jobs 12` vs. R67 `5a9fca8c`: total `15m28s`, B.1 wall `352.138 s` (`j4==j12` on giants, parallel waves).

| Target | Left jobs | R67 → R68 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V34 Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.010475 → 0.009955 | 0.020329 → 0.010155 | 0.008001 (22 / 0) | 6,991 (`251d4b106fae`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.014984 → 0.014105 | 0.029742 → 0.01416 | 0.011905 (29 / 0) | 8,364 (`bc21c94b03e0`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.011693 → 0.01166 | 0.023463 → 0.011911 | 0.008829 (18 / 0) | 7,404 (`0e6e085c9992`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.075727 → 0.077551 | 0.2005 → 0.082655 | 0.046225 (100 / 0) | 27,440 (`6d8c1b2c9ed6`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.013319 → 0.013461 | 0.024893 → 0.011753 | 0.008737 (25 / 0) | 7,426 (`f068c2668173`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.019689 → 0.019165 | 0.026885 → 0.019706 | 0.009685 (22 / 0) | 6,893 (`55da37c705b1`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.025137 → 0.025268 | 0.044449 → 0.025526 | 0.010772 (23 / 0) | 6,773 (`2bd3b52b190b`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.014357 → 0.013962 | 0.02482 → 0.014058 | 0.010843 (21 / 0) | 7,111 (`b04e6577cb5c`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.506015 → 7.543331 | 32.052931 → 11.359438 | 0.966297 (577 / 0) | 360,962 (`e18c89005e7c`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 10.712397 → 10.789015 | 26.665363 → 14.081655 | 4.971811 (15878 / 0) | 7,768,921 (`a2a038416666`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.116368 → 4.121224 | 34.859616 → 5.989935 | 1.252696 (2300 / 0) | 1,130,794 (`59e89149568d`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.486638 → 1.429523 | 6.704474 → 1.599744 | 0.27623 (185 / 0) | 268,606 (`dc6f1cbd734b`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.224132 → 15.405513 | 27.326483 → 19.80799 | 2.079394 (1470 / 0) | 2,752,367 (`54bfdaf73907`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 22.565405 → 22.813213 | 61.859354 → 22.42304 | 3.91239 (3838 / 0) | 5,506,845 (`ec19a1454437`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.299339 → 4.224342 | 33.45275 → 5.412521 | 3.497041 (5361 / 0) | 14,211,897 (`f0c1baa390ee`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.428881 → 0.425321 | 2.403552 → 0.48212 | 0.430153 (1071 / 0) | 939,231 (`a0ac358c050a`) | 329 / 542 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.293362 → 4.257634 | 24.621377 → 4.241611 | 3.498401 (5361 / 0) | 14,176,422 (`762d696b68d9`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.059262 → 2.078873 | 4.965201 → 2.178172 | 2.027702 (1071 / 0) | 647,049 (`2cd8d34949cc`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 43.085408 → 44.064206 | 119.630013 → 68.573167 | 16.781562 (16119 / 0) | 11,887,452 (`4354738807da`) | 24,510 / 9,926 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.037017 → 2.077343 | 4.957591 → 2.162583 | 2.050212 (1071 / 0) | 647,193 (`2b01e1b94df2`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 43.844613 → 43.942751 | 118.54276 → 69.133745 | 16.795864 (16119 / 0) | 11,988,094 (`b84cb05145c3`) | 23,484 / 10,952 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1/j4 == j12`, `21/21` byte-identical R67↔R68 V34 archives (`0` diffs, `0` soundness deltas, `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns), `21/21` `cold == warm` (`0` warm misses).
- **Emerald QIDX v15:** SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R67).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round68-a8b7a050-evidence.tar.gz` (`113,724` B; SHA-256 `7bb5fae074874114502934d8b7eb45ac663946ec2a0bcd534832e2f39ea79d47`; `27/27` `sha256sum -c` OK, `0` forbidden files).

## 71 — Round 69

Frozen Rust commit: `977d812a` (`977d812ac3922f4b1e4e4f6d9b62024e35e51868`; **all 12 `versions.toml` formats 100% frozen**; **`0` lines changed** in `versions.toml` and `Cargo.lock`). Quiet-host `tools/cert_round.py --jobs 12` vs. R68 `a8b7a050`: total `15m32s`, B.1 wall `351.982 s` (`j4==j12` on giants, parallel waves).

| Target | Left jobs | R68 → R69 s (B.2) | Left s → j12 s (B.1) | Warm s (Reused / Misses) | V34 Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `c_sys_easy` | 1 | 0.010184 → 0.009659 | 0.019699 → 0.009946 | 0.007966 (22 / 0) | 6,991 (`251d4b106fae`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 1 | 0.014446 → 0.01388 | 0.029116 → 0.013912 | 0.011593 (29 / 0) | 8,364 (`bc21c94b03e0`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 1 | 0.011218 → 0.011133 | 0.022464 → 0.01187 | 0.00869 (18 / 0) | 7,404 (`0e6e085c9992`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 1 | 0.072565 → 0.071835 | 0.197812 → 0.079491 | 0.048858 (100 / 0) | 27,440 (`6d8c1b2c9ed6`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 1 | 0.012459 → 0.01235 | 0.022633 → 0.01186 | 0.008213 (25 / 0) | 7,426 (`f068c2668173`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 1 | 0.018732 → 0.017946 | 0.027041 → 0.018244 | 0.008941 (22 / 0) | 6,893 (`55da37c705b1`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 1 | 0.025129 → 0.024557 | 0.044202 → 0.024699 | 0.010862 (23 / 0) | 6,773 (`2bd3b52b190b`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 1 | 0.013602 → 0.013677 | 0.023561 → 0.013995 | 0.010474 (21 / 0) | 7,111 (`b04e6577cb5c`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 1 | 7.572652 → 7.493946 | 32.022929 → 11.629014 | 0.889878 (577 / 0) | 360,962 (`e18c89005e7c`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 4 | 10.820319 → 10.706393 | 26.466972 → 14.341904 | 4.879338 (15878 / 0) | 7,768,921 (`a2a038416666`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 1 | 4.084333 → 4.11041 | 34.193793 → 6.369528 | 1.248239 (2300 / 0) | 1,130,794 (`59e89149568d`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1 | 1.502221 → 1.421069 | 6.551376 → 1.646998 | 0.280178 (185 / 0) | 268,606 (`dc6f1cbd734b`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 4 | 15.216976 → 15.354425 | 26.705372 → 20.078138 | 2.105442 (1470 / 0) | 2,752,367 (`54bfdaf73907`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 4 | 22.496826 → 22.610522 | 61.532927 → 22.505232 | 3.799341 (3838 / 0) | 5,506,845 (`ec19a1454437`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 1 | 4.236446 → 4.202676 | 33.348362 → 5.521303 | 3.452923 (5361 / 0) | 14,211,897 (`f0c1baa390ee`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.alone` | 1 | 0.429425 → 0.420036 | 2.371867 → 0.465818 | 0.393308 (1071 / 0) | 939,231 (`a0ac358c050a`) | 329 / 542 / 1,646 / 775 |
| `libcocos2d.linked` | 1 | 4.24535 → 4.193711 | 24.4392 → 4.243683 | 3.465261 (5361 / 0) | 14,176,422 (`762d696b68d9`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.linked` | 1 | 2.004158 → 2.022676 | 4.89465 → 2.141536 | 1.977798 (1071 / 0) | 647,049 (`2cd8d34949cc`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked` | 4 | 43.977356 → 43.789762 | 118.55162 → 69.21011 | 17.551812 (16119 / 0) | 11,887,452 (`4354738807da`) | 24,510 / 9,926 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 1 | 2.227423 → 2.193332 | 4.895845 → 2.153207 | 2.239646 (1071 / 0) | 647,193 (`2b01e1b94df2`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 4 | 45.87926 → 44.758932 | 119.493961 → 68.83421 | 16.652041 (16119 / 0) | 11,988,094 (`b84cb05145c3`) | 23,484 / 10,952 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` bit-identical `j1/j4 == j12`, `21/21` explicit byte-for-byte R68↔R69 V34 SHA-256 parity (`0` diffs, `0` soundness deltas, `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns), `21/21` `cold == warm` (`0` warm misses).
- **Emerald QIDX v15:** SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (repeated-build verified, bit-identical to R64–R68).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round69-977d812a-evidence.tar.gz` (`204,792` B; SHA-256 `744e9a52b4e764ae2bec4da5be36fe2a71db93edf7bd23cb429f102cbbb2b9de`; `43/43` `sha256sum -c` OK, `0` forbidden files).

## 72 — Round 70

Frozen Rust commit: `db0a848c` (`db0a848cb2e48262509f393e5690cc0a0a54713b`; **`[irpb] version = 7 → 8`**; **Schema V34**, **QIDX v15**, and all 11 other `versions.toml` formats 100% frozen; **`0` lines changed** in `Cargo.lock`). Tier 1 quiet-host `tools/cert_round.py --jobs 12 --skip-b1 --skip-cold-warm` vs. R69 `977d812a` (with `--baseline-cache .../r69-977d812a` and `--save-candidate-cache .../r70-db0a848c`): **`skip_b1=true`**, **`skip_cold_warm=true`**, **`reuse_b1_j12=false`**, **`baseline_cache_hit=false`** (first run populating both caches for warm R71+ runs); combined task wall time incl. post-cert hash check, Emerald QIDX v15, and `REQUIRE_ALL=1 ./examples/run_all.sh` **`5m51s`** (vs. R69 `15m32s` for `cert_round.py` alone).

| Target | R69 → R70 s (B.2) | V34 Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | --- |
| `c_sys_easy` | 0.010613 → 0.009863 | 6,991 (`251d4b106fae`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 0.015034 → 0.015237 | 8,364 (`bc21c94b03e0`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 0.012068 → 0.011416 | 7,404 (`0e6e085c9992`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 0.080729 → 0.077965 | 27,440 (`6d8c1b2c9ed6`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 0.014118 → 0.01349 | 7,426 (`f068c2668173`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 0.019145 → 0.019546 | 6,893 (`55da37c705b1`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 0.026781 → 0.025708 | 6,773 (`2bd3b52b190b`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 0.014148 → 0.014514 | 7,111 (`b04e6577cb5c`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 7.758174 → 7.735267 | 360,962 (`e18c89005e7c`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 10.950923 → 11.053678 | 7,768,921 (`a2a038416666`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 4.197017 → 4.23366 | 1,130,794 (`59e89149568d`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1.465844 → 1.5202 | 268,606 (`dc6f1cbd734b`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 15.773407 → 15.659187 | 2,752,367 (`54bfdaf73907`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 23.553649 → 23.203728 | 5,506,845 (`ec19a1454437`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 4.384651 → 4.317414 | 14,211,897 (`f0c1baa390ee`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.alone` | 0.457128 → 0.445743 | 939,231 (`a0ac358c050a`) | 329 / 542 / 1,646 / 775 |
| `libcocos2d.linked` | 4.325079 → 4.362866 | 14,176,422 (`762d696b68d9`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.linked` | 2.370914 → 2.271551 | 647,049 (`2cd8d34949cc`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked` | 47.872773 → 44.66996 | 11,887,452 (`4354738807da`) | 24,510 / 9,926 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 2.14829 → 2.069448 | 647,193 (`2b01e1b94df2`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 44.650605 → 44.627245 | 11,988,094 (`b84cb05145c3`) | 23,484 / 10,952 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` explicit byte-for-byte R69↔R70 V34 SHA-256 parity (`0` diffs, `0` soundness deltas, `0` lost exhaustive, `0` open → exhaustive, `0` lost return PCs, `0` lost returns). B.1 `j1/j12` and B.2 `cold/warm` skipped under Tier 1 (`--skip-b1 --skip-cold-warm`); `r69-977d812a` and `r70-db0a848c` caches populated under `/home/dennis/.cache/custom_ir-cert-baseline/` for R71+.
- **Emerald QIDX v15:** SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R69).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round70-db0a848c-evidence.tar.gz` (`105,724` B; SHA-256 `32211e730ffc567da6c880221041b2077383fadd2df410e80d21bd547926962d`; `19/19` `sha256sum -c` OK, `0` forbidden files).

## 73 — Round 71

Frozen Rust commit: `8082d287` (test-only `cli.rs` alignment `e3b8298d`; **all `versions.toml` formats 100% frozen — `0` lines changed**; **`0` lines changed** in `Cargo.lock`). Tier 1 quiet-host `tools/cert_round.py --jobs 12 --skip-b1 --skip-cold-warm` vs. R70 `db0a848c` (with `--save-candidate-cache .../r71-8082d287`): `5m49s` cert wall time (`9m28s` incl. `3m39s` R70 baseline build and Emerald QIDX v15).

| Target | R70 → R71 s (B.2) | V34 Bytes (SHA-256) | Open / Corroborated / Exhaustive / MachineReturn |
| --- | ---: | ---: | --- |
| `c_sys_easy` | 0.010943 → 0.010582 | 6,991 (`251d4b106fae`) | 2 / 1 / 2 / 27 |
| `c_sys_medium` | 0.016138 → 0.015878 | 8,364 (`bc21c94b03e0`) | 3 / 9 / 0 / 23 |
| `c_sys_hard` | 0.012398 → 0.012296 | 7,404 (`0e6e085c9992`) | 5 / 2 / 0 / 24 |
| `cpp_hard` | 0.077187 → 0.076059 | 27,440 (`6d8c1b2c9ed6`) | 9 / 39 / 0 / 60 |
| `abi_hard` | 0.013365 → 0.012948 | 7,426 (`f068c2668173`) | 3 / 1 / 0 / 22 |
| `obf_easy` | 0.018761 → 0.018746 | 6,893 (`55da37c705b1`) | 2 / 2 / 0 / 19 |
| `obf_medium` | 0.024836 → 0.025207 | 6,773 (`2bd3b52b190b`) | 3 / 2 / 2 / 20 |
| `obf_hard` | 0.013506 → 0.014173 | 7,111 (`b04e6577cb5c`) | 3 / 1 / 1 / 27 |
| `rust_hard` | 7.609183 → 7.671032 | 360,962 (`e18c89005e7c`) | 119 / 1,661 / 164 / 533 |
| `emerald` | 10.905417 → 11.041724 | 7,768,921 (`a2a038416666`) | 721 / 319 / 754 / 15,306 |
| `sm64-default` | 4.227094 → 4.159525 | 1,130,794 (`59e89149568d`) | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | 1.432145 → 1.535008 | 268,606 (`dc6f1cbd734b`) | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | 15.625789 → 16.427266 | 2,752,367 (`54bfdaf73907`) | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | 23.343936 → 23.169973 | 5,506,845 (`ec19a1454437`) | 1,475 / 442 / 442 / 3,797 |
| `libcocos2d.alone` | 4.282778 → 4.294467 | 14,211,897 (`f0c1baa390ee`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.alone` | 0.457639 → 0.429773 | 939,231 (`a0ac358c050a`) | 329 / 542 / 1,646 / 775 |
| `libcocos2d.linked` | 4.312856 → 4.419576 | 14,176,422 (`762d696b68d9`) | 657 / 2,151 / 2,230 / 5,549 |
| `libExtensions.linked` | 2.104183 → 2.106386 | 647,049 (`2cd8d34949cc`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked` | 45.18597 → 45.575567 | 11,887,452 (`4354738807da`) | 24,510 / 9,926 / 61,234 / 16,060 |
| `libExtensions.linked+optin` | 2.081751 → 2.082447 | 647,193 (`2b01e1b94df2`) | 329 / 542 / 1,646 / 775 |
| `GeometryDash.linked+optin` | 45.595573 → 45.21262 | 11,988,094 (`b84cb05145c3`) | 23,484 / 10,952 / 61,234 / 16,060 |

- **Exact parity & monotonicity:** `21/21` exact byte-for-byte R70→R71 V34 SHA-256 parity (`0` diffs, `0` soundness deltas). Candidate baseline cache saved at `/home/dennis/.cache/custom_ir-cert-baseline/r71-8082d287`.
- **Emerald QIDX v15:** SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R70).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round71-e3b8298d-evidence.tar.gz` (`103,156` B; SHA-256 `faafe96c9a1016b7cee5ad980fd5c03b7ba487e72a77067e870d4e31297b18c2`; `7/7` `sha256sum -c` OK, `0` forbidden files).

## 74 — Round 72

Frozen Rust commit: `48b6384a` (`48b6384a6b77703714d542b568ea59bbf16af6c6`; **all `versions.toml` formats 100% frozen — `0` lines changed vs. `be2c796e`**; **`0` lines changed** in `Cargo.lock`). Tier 2 quiet-host `tools/cert_round.py --jobs 12` vs. R71 `8082d287` (`baseline_cache_hit=true`, `b1_wall_seconds=363.818s`) passed `21/21` B.1 `j1/j4 == j12` and exited `1` at B.2 `fmod.alone` strictly due to expected x86-64 lifter expansion; supplemental script completed `cold==warm` on the remaining 8 PE targets (`21/21` total, `0` warm misses) and `4/4` live `trace-audit v2`.

| Target | Exact R71=R72 | R71 → R72 Cold s | R72 Warm s | V34 Bytes (R71 → R72) | `unm_here` / `unm` | MXCSR guards | Open / Corrob. / Exhaust. / MachRet |
| --- | --- | ---: | ---: | ---: | --- | ---: | --- |
| `c_sys_easy` | True | 0.010582 → 0.013228 | 0.008735 | 6,991 | n/a | n/a | 2 / 1 / 2 / 27 |
| `c_sys_medium` | True | 0.015878 → 0.017884 | 0.011909 | 8,364 | n/a | n/a | 3 / 9 / 0 / 23 |
| `c_sys_hard` | True | 0.012296 → 0.013113 | 0.009422 | 7,404 | n/a | n/a | 5 / 2 / 0 / 24 |
| `cpp_hard` | True | 0.076059 → 0.088225 | 0.04837 | 27,440 | n/a | n/a | 9 / 39 / 0 / 60 |
| `abi_hard` | True | 0.012948 → 0.015628 | 0.008932 | 7,426 | n/a | n/a | 3 / 1 / 0 / 22 |
| `obf_easy` | True | 0.018746 → 0.021113 | 0.010141 | 6,893 | n/a | n/a | 2 / 2 / 0 / 19 |
| `obf_medium` | True | 0.025207 → 0.027563 | 0.011637 | 6,773 | n/a | n/a | 3 / 2 / 2 / 20 |
| `obf_hard` | True | 0.014173 → 0.016731 | 0.010816 | 7,111 | n/a | n/a | 3 / 1 / 1 / 27 |
| `rust_hard` | False | 7.671032 → 7.625323 | 0.975369 | 360,962 → 360,964 | 0 / 0 | 3 | 119 / 1,661 / 164 / 533 |
| `emerald` | True | 11.041724 → 14.484736 | 5.036079 | 7,768,921 | n/a | n/a | 721 / 319 / 754 / 15,306 |
| `sm64-default` | True | 4.159525 → 4.330521 | 1.274254 | 1,130,794 | n/a | n/a | 319 / 0 / 0 / 2,174 |
| `zlib1.alone` | True | 1.535008 → 1.56765 | 0.289441 | 268,606 | 2 / 52 | 0 | 60 / 2 / 94 / 242 |
| `sqlite3.alone` | False | 16.427266 → 15.972424 | 2.128504 | 2,752,367 → 2,752,364 | 2 / 1,017 | 491 | 737 / 1,705 / 93 / 2,181 |
| `fmod.alone` | False | 23.169973 → 24.843705 | 4.356899 | 5,506,845 → 4,220,514 | 143→70 / 2,478→2,360 | 17,206→19,697 | 1,475→1,482 / 442 / 442→445 / 3,797→3,812 |
| `libcocos2d.alone` | False | 4.294467 → 5.333866 | 3.553184 | 14,211,897 → 14,208,010 | 21→13 / 903→881 | 4,685→4,693 | 657→658 / 2,151 / 2,230 / 5,549→5,556 |
| `libExtensions.alone` | False | 0.429773 → 0.509607 | 0.40065 | 939,231 → 942,795 | 5→4 / 29→28 | 457→462 | 329 / 542→544 / 1,646 / 775→777 |
| `libcocos2d.linked` | False | 4.419576 → 5.295891 | 3.498673 | 14,176,422 → 14,171,778 | 21→13 / 902→880 | 4,685→4,693 | 657→658 / 2,151 / 2,230 / 5,549→5,556 |
| `libExtensions.linked` | False | 2.106386 → 2.186423 | 2.039538 | 647,049 → 651,247 | 5→4 / 22→21 | 96→101 | 329 / 542→544 / 1,646 / 775→777 |
| `GeometryDash.linked` | False | 45.575567 → 45.915462 | 16.970352 | 11,887,452 → 11,892,237 | 28→19 / 242→224 | 3,100→3,159 | 24,510→24,531 / 9,926→9,924 / 61,234→61,239 / 16,060→16,065 |
| `libExtensions.linked+optin` | False | 2.082447 → 2.143949 | 2.009387 | 647,193 → 651,387 | 5→4 / 22→21 | 96→101 | 329 / 542→544 / 1,646 / 775→777 |
| `GeometryDash.linked+optin` | False | 45.21262 → 45.934165 | 16.990411 | 11,988,094 → 11,993,626 | 28→19 / 242→224 | 3,100→3,159 | 23,484→23,505 / 10,952→10,950 / 61,234→61,239 / 16,060→16,065 |

- **Audited lifter-expansion parity:** `0` true lost `exhaustive` sites across all 21 targets (4 `fmod.alone`, 2 `libcocos2d`, and 39 `GeometryDash` sites are pure IR block-ID shifts with identical `(owner, kind, source)` and target sets); `+8` net new `exhaustive` (`+3` `fmod.alone`, `+5` `GeometryDash.linked/+optin`). All 4 `lost_machine_return_sites` trace to 3 instructions R71 previously left unmodeled (`fmod.dll` `0x180115908` `mulps`/`addps`, `fmod.dll` `0x180124030` `movntps` + `0x18012405b` `sfence`, `libcocos2d.dll` `0x1800e42bd` `ptest` exposing `vcruntime140.dll!memcmp`). `rust_hard` (+2 B) and `sqlite3.alone` (-3 B) are op-index shifts with `0` site/state/count changes.
- **Emerald QIDX v15:** SHA-256 `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R71).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Audited baseline cache:** `/home/dennis/.cache/custom_ir-cert-baseline/r72-48b6384a`.
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round72-48b6384a-evidence.tar.gz` (`116,869` B; SHA-256 `94c05037e07e1a730ebdb0c8fd2426cb9a0579c707c8a8d8ed23eb28c2d8d3fe`; `16/16` `sha256sum -c` OK, `0` forbidden files).

## 75 — Round 74 & Round 73

- **Round 74 (`c4f76bf4`, merged to `master` first):** zero V34 / `Cargo.lock` / `sat_solver.rev` delta; `83/83` Python tool tests, `mgba_conformance` `10/10`, `MGBA_BUILD_DIR=""` stub settles in `0.04s`, `r74-astra` **`Approved`**.
- **Round 73 (`98e463a5` prod / `85e0cf01` test-only, rebased onto `c4f76bf4`):** zero V34 / `Cargo.lock` / `sat_solver.rev` delta. Quiet-host `tools/cert_round.py --jobs 12 --audit-lifter-expansion` vs. R72 `48b6384a` (`/tmp/r73-r72-bin`, `55e5f5d4…`; `b1_wall_seconds=368.518s`, `reuse_b1_j12=True`): **`21/21` `j1/j4 == j12`**, **`21/21` `cold == warm` (`0` misses)**, **`4/4` live `trace-audit v2`** (`0` ambiguous, `0` discrepancies), **`13/21` exact R72→R73 SHA-256 parity**, **`0` lost `exhaustive`, `0` target changes, `0` ambiguous, `0` lost return PCs, `0` new failures/truncations**.

| Target | Exact R72=R73 | R72 → R73 s | R73 Cold / Warm s | V34 Bytes (R72 → R73) | `unm_here` | `unm_trans` | MXCSR | Added ex. / Ret Δ / Fail/Trunc Δ |
| --- | --- | ---: | ---: | ---: | --- | --- | --- | --- |
| `c_sys_easy` | True | 0.009957 → 0.009599 | 0.011852 / 0.008521 | 6,991 | 0 → 0 | 0 → 0 | 0 → 0 | 0 / +0 / +0/+0 |
| `c_sys_medium` | True | 0.014309 → 0.014652 | 0.017727 / 0.011573 | 8,364 | 0 → 0 | 0 → 0 | 0 → 0 | 0 / +0 / +0/+0 |
| `c_sys_hard` | True | 0.011465 → 0.011884 | 0.01337 / 0.009055 | 7,404 | 0 → 0 | 0 → 0 | 4 → 4 | 0 / +0 / +0/+0 |
| `cpp_hard` | True | 0.074303 → 0.080322 | 0.084758 / 0.042789 | 27,440 | 0 → 0 | 0 → 0 | 58 → 58 | 0 / +0 / +0/+0 |
| `abi_hard` | True | 0.013641 → 0.012482 | 0.015242 / 0.008826 | 7,426 | 0 → 0 | 0 → 0 | 8 → 8 | 0 / +0 / +0/+0 |
| `obf_easy` | True | 0.019163 → 0.019613 | 0.020602 / 0.009873 | 6,893 | 0 → 0 | 0 → 0 | 0 → 0 | 0 / +0 / +0/+0 |
| `obf_medium` | True | 0.026771 → 0.025919 | 0.027651 / 0.011387 | 6,773 | 0 → 0 | 0 → 0 | 0 → 0 | 0 / +0 / +0/+0 |
| `obf_hard` | True | 0.014619 → 0.014904 | 0.016186 / 0.010753 | 7,111 | 0 → 0 | 0 → 0 | 0 → 0 | 0 / +0 / +0/+0 |
| `rust_hard` | True | 7.82405 → 12.106508 | 7.757131 / 0.9285 | 360,964 | 0 → 0 | 0 → 0 | 7 → 7 | 0 / +0 / +0/+0 |
| `emerald` | True | 11.049525 → 14.684054 | 14.685631 / 5.150108 | 7,768,921 | 0 → 0 | 0 → 0 | 0 → 0 | 0 / +0 / +0/+0 |
| `sm64-default` | True | 4.298493 → 6.502841 | 4.399433 / 1.332279 | 1,130,794 | 17 → 17 | 475 → 475 | 0 → 0 | 0 / +0 / +0/+0 |
| `zlib1.alone` | True | 1.469415 → 1.606446 | 1.57874 / 0.283763 | 268,606 | 4 → 4 | 56 → 56 | 0 → 0 | 0 / +0 / +0/+0 |
| `sqlite3.alone` | True | 15.945815 → 20.195482 | 16.133982 / 2.126692 | 2,752,364 | 4 → 4 | 1,024 → 1,024 | 491 → 491 | 0 / +0 / +0/+0 |
| `fmod.alone` | False | 24.608695 → 25.394125 | 25.69277 / 4.488871 | 4,220,514 → 4,264,517 | 73 → 43 | 2,403 → 2,297 | 19,698 → 20,530 | +4 / +74 / +0/-1 |
| `libcocos2d.alone` | False | 4.368453 → 5.571734 | 5.367339 / 3.568223 | 14,208,010 → 14,222,799 | 14 → 12 | 1,216 → 1,216 | 5,630 → 5,630 | 0 / +3 / +0/+0 |
| `libExtensions.alone` | False | 0.442822 → 0.473261 | 0.50076 / 0.399363 | 942,795 → 943,939 | 5 → 5 | 47 → 47 | 521 → 521 | 0 / +1 / +0/+0 |
| `libcocos2d.linked` | False | 4.532225 → 4.403357 | 5.342358 / 3.550822 | 14,171,778 → 14,186,489 | 14 → 12 | 1,220 → 1,220 | 5,630 → 5,630 | 0 / +3 / +0/+0 |
| `libExtensions.linked` | False | 2.080599 → 2.232956 | 2.208116 / 2.063053 | 651,247 → 651,509 | 5 → 5 | 163 → 163 | 521 → 521 | 0 / +1 / +0/+0 |
| `GeometryDash.linked` | False | 45.471559 → 71.40187 | 46.480986 / 17.217963 | 11,892,237 → 11,900,104 | 26 → 19 | 4,549 → 4,535 | 31,215 → 31,215 | 0 / +8 / +0/+0 |
| `libExtensions.linked+optin` | False | 2.092521 → 2.240507 | 2.197564 / 2.049637 | 651,387 → 651,609 | 5 → 5 | 163 → 163 | 521 → 521 | 0 / +1 / +0/+0 |
| `GeometryDash.linked+optin` | False | 45.123948 → 71.182025 | 46.225934 / 17.161958 | 11,993,626 → 11,999,005 | 26 → 19 | 4,549 → 4,535 | 31,215 → 31,215 | 0 / +8 / +0/+0 |

- **Emerald QIDX v15:** `ac68dff0e2767b1eaad9766b2f1cb6db7bb6ce602f94a1dba15eaaea9870186a` (bit-identical to R64–R72).
- **Live `trace-audit` v2 (`4/4`):** `c_sys_easy` 10 closed, `c_sys_medium` 18 corroborated, `cpp_hard` 8 newly observed open, `rust_hard` 239 corroborated + 2 newly observed open (`0` ambiguous, `0` discrepancies).
- **Portable release smoke:** `custom-ir-alpha-r73-linux-x86_64.tar.gz` (`37,236,812` B; SHA-256 `926f754f03d3ff12b677594510c31aa045a31a753266cb629fbfd70b912a12fa`; `status: passed`, `mcp: {opt_ir_ok: true, tools_count: 39}`, `ir-linux-adapter: ExactMatch`, `ir-gdb-adapter: Returned / return_boundary_only`, `ir-mgba-adapter: stub_honest`).
- **Candidate cache:** `/home/dennis/.cache/custom_ir-cert-baseline/r73-85e0cf01`.
- **Evidence archive:** `/home/dennis/.cache/custom_ir-round73-85e0cf01-evidence.tar.gz` (`16,766` B; SHA-256 `39c551e2b0f50a9f0a1271c62bc6b73908b5ee01274074d74c593e19bc56f41a`; `5/5` `sha256sum -c` OK, `0` forbidden files).
- **Timing note:** R73 `j12` column reflects reused B.1 wave runs (sharing CPU across wave workers), whereas `Cold` column runs serially (`rust_hard` `7.76s` cold vs `7.82s` R72; `GeometryDash.linked` `46.48s` cold vs `45.47s` R72; `fmod.alone` `25.69s` cold vs `24.61s` R72).
