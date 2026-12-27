# Round 63 — Schema V33 Plan

Synthesized from Astra High (`gpt-6.3-astra`, `high`) review of Round 62 (`c132b9a8`).

## Format Version Decisions
- **Index schema:** `V32 -> V33` (`versions.toml` `[schema].index_version = 33`, `crates/ir-index/src/lib.rs`).
- **QIDX:** keep `v15` (directory layout and cached statistics unchanged; `session/snapshot.rs` validates index schema independently).
- **Frozen:** IRPB v6, Trace v2, Receipts v5, Overlay v2, Pseudo JSON v1.

## Track 63.1 — Captured-Target Witness (Highest Priority)
Establishes that a specific pre-call vtable load survives to the virtual transfer without requiring `observed_vptr_stability` (no claim about receiver preservation after the call).

- Extend `InstalledLoad` with a mutually exclusive tagged mode:
  - `LiveEpoch` (existing V32 semantics: `observed_vptr_stability == !crossings.is_empty()`).
  - `CapturedTarget` (distinct `IndirectReason::InstalledTargetCaptured`, never sets `observed_vptr_stability`, binds slot-load coordinate, transfer coordinate, capture-path witness, and modeled direct crossing evidence).
- Producer invariants (`crates/ir-index/src/whole/codeptr/flow/installed.rs`):
  1. Require exact `Base::Load(At)` feeding the dispatch demand (never block order or `clobber.is_none()` alone).
  2. Before capture, enforce existing store/null-edge/generation/retirement checks.
  3. After capture, permit only independently modeled direct crossings (no virtual/opaque/retiring calls in v1).
  4. Preserve `d.value.conditions`, receiver conditions, stack-frame, and ABI preservation premises.
  5. Validate local slots via immutable prefixes and linked slots via `links.tables`.
  6. Publish strictly `Corroborated` with `observed_vptr_stability = false`.
- Replay invariants (`crates/ir-index/src/installed.rs`):
  - Independently reconstruct complete crossing inventory for both modes.
  - Require captured load to precede every post-capture crossing (including terminating calls in the capture block).
  - Verify helper identity and modeled-effect authority directly against `links`/facts (never a self-reported Boolean).
  - Seal only pre-join inputs in SCC reuse records; recompute captured evidence post-join.

## Track 63.2 — Additive Secondary RTTI Corroboration (Non-Excluding)
- `crates/ir-analysis/src/codeptr.rs`: add sorted `secondary_receiver_stores` with exact store site, positive displacement, and conditions (same incoming receiver root).
- `crates/ir-index/src/whole/codeptr.rs`: validate uniqueness, instruction-site identity, alignment, corresponding table store, and displacement consistency; include in ordinary V33 SCC serialization and summary digest.
- `crates/ir-index/src/whole/rtti.rs` & `whole/codeptr/receiver.rs`: retain exact COL offset + PMD validation; require identical complete type/hierarchy, zero construction displacement, `pdisp == -1`, positive `mdisp == COL.offset == store displacement`, and coexisting sourced primary+secondary installation stores on the same receiver.
- **Hard invariant:** `family_bases` keeps rejecting every secondary membership; never feed secondary relations into `Scope::Family`, `ReceiverScan::Scoped`, completeness promotion, or negative trace-audit conclusions. Corroboration runs outside `whole/codeptr/join/slots/scan.rs`.

## Track 63.3 — Optional High-Value Follow-Ups
- **Structured `pseudo-json` semantics / O(1) receipt indexing** (additive v1-compatible where safe).
- **Receipt replay regression corpus** in `crates/ir-sat/src/spec/native.rs` (nested calls, repeated choices, missing tapes, mismatched resumes, conditional premises).
