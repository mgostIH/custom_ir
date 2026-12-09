mod common;

use std::fmt::Write as _;

fn check_audited(
    source: &str,
    assertions: &str,
    namespace: &str,
    theorems: &[&str],
    valid_axioms: impl Fn(&str, &[&str]) -> bool,
) {
    let mut audit = String::from(assertions);
    for theorem in theorems {
        writeln!(audit, "#print axioms {namespace}.{theorem}").expect("write axiom command");
    }
    let output = common::check(source, &audit);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut reports = stdout.lines();
    for theorem in theorems {
        let prefix = format!("'{namespace}.{theorem}' ");
        let report = reports.next().expect("missing Lean axiom report");
        let dependencies = report
            .strip_prefix(&prefix)
            .unwrap_or_else(|| panic!("expected a report for {theorem}: {report}"));
        let axioms = if dependencies == "does not depend on any axioms" {
            Vec::new()
        } else {
            dependencies
                .strip_prefix("depends on axioms: [")
                .and_then(|s| s.strip_suffix(']'))
                .unwrap_or_else(|| panic!("unexpected Lean axiom report: {report}"))
                .split(',')
                .map(str::trim)
                .collect()
        };
        assert!(valid_axioms(theorem, &axioms), "unexpected axioms: {report}");
    }
    assert_eq!(reports.next(), None, "unexpected Lean output: {stdout}");
}

fn foundational_axioms(_: &str, axioms: &[&str]) -> bool {
    axioms
        .iter()
        .all(|axiom| matches!(*axiom, "propext" | "Classical.choice" | "Quot.sound"))
}

#[test]
#[ignore = "requires Lean 4"]
fn lean_checks_guarded_return_discharge() {
    check_audited(
        include_str!("../src/abstract_domain.lean"),
        r#"
open IRAbstract
example {result : BitVec 32} (post : 4 ≤ (25 : BitVec 32).toNat →
    result.toNat < (25 : BitVec 32).toNat) : result.toNat ≤ 24 :=
  guarded_return_bound post (by decide) (by decide : (25 : BitVec 32).toNat ≤ 25)

example : (4 ≤ (0 : BitVec 32).toNat → (255 : BitVec 32).toNat < (0 : BitVec 32).toNat) ∧
    ¬ ((255 : BitVec 32).toNat ≤ 24) := by decide
"#,
        "IRAbstract",
        &["guarded_return_bound"],
        foundational_axioms,
    );
}

/// Opt-in: `cargo test -p ir-lean --test abstract_domain -- --ignored`.
#[test]
#[ignore = "requires Lean 4"]
fn lean_proves_stack_alignment_and_arm7_rotate() {
    check_audited(
        include_str!("../src/abstract_domain.lean"),
        r#"
open IRAbstract

-- A negative displacement wraps the 32-bit address from 0 to 0xfffffffc.
example : arm7WordRotate 0x11223344 ((0 : BitVec 32) + (-4)) = 0x11223344 := by
  exact arm7_stack_word_rotate_identity (j := 2) (k := 3) _
    (by rfl) (by decide) (by decide) (by decide)

-- This sum crosses 2^8; only the two low bits shared by SP and the delta remain fixed.
example : LowZero ((248 : BitVec 8) + 12) 2 :=
  stack_add_low_zero (k := 3) rfl (by decide) (by decide)

-- The requested alignment can also exceed the width of the machine word.
example : LowZero ((0 : BitVec 1) + 0) 3 :=
  stack_add_low_zero (k := 4) rfl (by decide) (by decide)

-- Missing offset alignment: even though SP has three low zeros, SP+2 does not.
example : ¬ LowZero ((8 : BitVec 32) + 2) 2 := by unfold LowZero; decide

-- Missing j ≤ k: even a zero delta cannot promise more alignment than SP had.
example : LowZero (4 : BitVec 32) 2 ∧ ¬ LowZero ((4 : BitVec 32) + 0) 3 := by
  unfold LowZero
  decide

-- One known low zero does not justify removing the actual ARM7 rotate.
example : LowZero (10 : BitVec 32) 1 ∧ arm7WordRotate 0x11223344 10 ≠ 0x11223344 := by
  unfold LowZero
  decide
"#,
        "IRAbstract",
        &[
            "low_zero_iff_dvd",
            "stack_add_low_zero",
            "arm7_aligned_word_rotate_identity",
            "arm7_stack_word_rotate_identity",
        ],
        foundational_axioms,
    );
}

/// Opt-in: `cargo test -p ir-lean --test abstract_domain -- --ignored`.
#[test]
#[ignore = "requires Lean 4"]
fn lean_proves_dead_register_write_elimination() {
    check_audited(
        include_str!("../src/register_transfers.lean"),
        r#"
open IRRegisters

private abbrev TestStep := Step Bool Nat Nat Nat
private abbrev TestState := State Bool Nat Nat
private def seed : TestState := ⟨fun r => if r then 7 else 4, 10⟩

private def inputStep (kind : Kind) (r : Bool) : TestStep :=
  ⟨kind, [r], fun _ _ => True, fun _ => none,
    fun world inputs => (world + inputs.headD 0, inputs.headD 0)⟩

private def overwrite : TestStep :=
  ⟨.event, [], fun _ _ => True, fun r => if r then some (fun _ _ => 2) else none,
    fun world _ => (world, 0)⟩

private inductive Edge : Nat → TestStep → Nat → Prop
  | memory : Edge 0 (inputStep .memory false) 1
  | write : Edge 1 overwrite 2
  | call : Edge 2 (inputStep .call true) 3

private def graph : CFG Nat Bool Nat Nat Nat := ⟨Edge⟩

private theorem dead_at_cut : ¬ graph.Live true 0 := by
  intro live
  cases live with
  | read edge hr => cases edge; simp [inputStep] at hr
  | later edge _ hl =>
    cases edge
    cases hl with
    | read edge hr => cases edge; simp [overwrite] at hr
    | later edge hn _ => cases edge; simp [overwrite] at hn

private def samples : List (Observation Nat Nat Nat) :=
  [⟨.memory, [4], 4, 14⟩, ⟨.event, [], 0, 14⟩, ⟨.call, [2], 2, 16⟩]

private def sampleSteps : List TestStep :=
  [inputStep .memory false, overwrite, inputStep .call true]

-- Non-vacuous reachable execution: another register drives memory before the
-- overwrite, then a later call sees the overwritten value, not 99 or 7.
example : ∃ last, graph.Run 0 seed 3 last sampleSteps samples ∧ last.world = 16 := by
  have original : graph.Run 0 (seed.write true 99) 3
      ((inputStep .call true).run (overwrite.run ((inputStep .memory false).run
        (seed.write true 99)))) sampleSteps samples := by
    exact .cons Edge.memory trivial (.cons Edge.write trivial (.cons Edge.call trivial .nil))
  obtain ⟨last, run, agree⟩ := dead_write_elimination dead_at_cut original
  exact ⟨last, run, agree.1.symm.trans rfl⟩

private def single (step : TestStep) : CFG Nat Bool Nat Nat Nat :=
  ⟨fun p s q => p = 0 ∧ s = step ∧ q = 1⟩

-- Read/transfer/call/exit and memory/event observers all reject deletion if
-- they inspect the value before it is overwritten. The emitted payload
-- itself changes, not merely the internal register projection.
example (kind : Kind) :
    (single (inputStep kind true)).Live true 0 ∧
      ((inputStep kind true).observe (seed.write true 99)).event ≠
        ((inputStep kind true).observe seed).event := by
  refine ⟨.read ⟨rfl, rfl, rfl⟩ (by simp [inputStep]), ?_⟩
  change (99 : Nat) ≠ 7
  decide

-- A call/transfer that reads then overwrites the same register still observes
-- the old value. Checking the write before the reads would erase this guard.
private def readWrite : TestStep :=
  { overwrite with kind := .transfer, reads := [true], enabled := fun _ xs => xs = [99] }

example : (single readWrite).Live true 0 ∧
    readWrite.Enabled (seed.write true 99) ∧ ¬ readWrite.Enabled seed := by
  refine ⟨.read ⟨rfl, rfl, rfl⟩ (by simp [readWrite]), rfl, ?_⟩
  change ¬[7] = ([99] : List Nat)
  decide

-- The guard is used by actual execution: removing this live update loses a
-- reachable transfer even though the transfer would overwrite the register.
example :
    (∃ last steps obs, (single readWrite).Run 0 (seed.write true 99) 1 last steps obs) ∧
      ¬ (∃ last steps obs, (single readWrite).Run 0 seed 1 last steps obs) := by
  constructor
  · exact ⟨_, _, _, .cons (step := readWrite) ⟨rfl, rfl, rfl⟩ rfl .nil⟩
  · rintro ⟨last, steps, obs, run⟩
    cases run with
    | cons edge enabled _ =>
      rw [edge.2.1] at enabled
      change ([7] : List Nat) = [99] at enabled
      contradiction
"#,
        "IRRegisters",
        &[
            "run_preserves_dead_register_observations",
            "dead_write_elimination",
            "dead_write_trace_iff",
        ],
        |_, axioms| axioms == ["propext", "Quot.sound"],
    );
}

/// Opt-in: `cargo test -p ir-lean --test abstract_domain -- --ignored`.
#[test]
#[ignore = "requires Lean 4"]
fn lean_proves_call_summary_transfers() {
    check_audited(
        include_str!("../src/register_transfers.lean"),
        include_str!("register_transfers.lean"),
        "IRRegisters",
        &[
            "must_overwrite_liveness_transfer",
            "CFG.GuardedPruning.replay",
            "constant_argument_specialization",
        ],
        |theorem, axioms| match theorem {
            "must_overwrite_liveness_transfer" => axioms == ["propext", "Quot.sound"],
            "CFG.GuardedPruning.replay" | "constant_argument_specialization" => axioms.is_empty(),
            _ => false,
        },
    );
}

/// Opt-in: `cargo test -p ir-lean --test abstract_domain -- --ignored`.
#[test]
#[ignore = "requires Lean 4"]
fn lean_proves_abstract_domain_soundness() {
    const THEOREMS: &[&str] = &[
        "masks_holds_iff",
        "and_sound",
        "or_sound",
        "xor_sound",
        "not_sound",
        "shl_sound",
        "lshr_sound",
        "ashr_sound",
        "shift_clamp_sound",
        "rol_sound",
        "ror_sound",
        "zext_sound",
        "sext_sound",
        "extract_sound",
        "trunc_sound",
        "adc_sound",
        "add_sound",
        "join_sound",
        "meet_iff",
        "restrict_u_iff",
        "restrict_s_iff",
        "comparison_flag_sound",
        "ordered_project_sound",
        "branch_sound",
        "reduce_half_sound",
        "reduce_half_descends",
        "ascending_covers",
        "narrow_preserves",
    ];
    check_audited(
        include_str!("../src/abstract_domain.lean"),
        "\n",
        "IRAbstract",
        THEOREMS,
        foundational_axioms,
    );
}

/// Opt-in: `cargo test -p ir-lean --test abstract_domain lean_proves_retypd_closure -- --ignored`.
#[test]
#[ignore = "requires Lean 4"]
fn lean_proves_retypd_closure() {
    check_audited(
        include_str!("../src/retypd_closure.lean"),
        "\n",
        "RetypdHorn",
        &[
            "horn_closed",
            "horn_least",
            "mutual_observations",
            "base_invariance",
            "scc_quotient_invariance",
            "key_locality",
            "super_iff_keywise",
            "variance_iff_keywise",
            "solved_super_key_locality",
            "one_way_merge_counterexample",
        ],
        |theorem, axioms| match theorem {
            "scc_quotient_invariance" | "one_way_merge_counterexample" => {
                axioms.iter().all(|axiom| *axiom == "propext")
            }
            _ => axioms.is_empty(),
        },
    );
}
