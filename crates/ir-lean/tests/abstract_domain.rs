mod common;

use std::fmt::Write as _;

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
    let mut audit = String::new();
    for theorem in THEOREMS {
        writeln!(audit, "#print axioms IRAbstract.{theorem}").expect("write axiom command");
    }
    let output = common::check(include_str!("../src/abstract_domain.lean"), &audit);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut reports = stdout.lines();
    for theorem in THEOREMS {
        let prefix = format!("'IRAbstract.{theorem}' ");
        let report = reports.next().expect("missing Lean axiom report");
        let dependencies = report
            .strip_prefix(&prefix)
            .unwrap_or_else(|| panic!("expected a report for {theorem}: {report}"));
        if dependencies != "does not depend on any axioms" {
            let axioms = dependencies
                .strip_prefix("depends on axioms: [")
                .and_then(|s| s.strip_suffix(']'))
                .unwrap_or_else(|| panic!("unexpected Lean axiom report: {report}"));
            for axiom in axioms.split(',').map(str::trim) {
                assert!(
                    matches!(axiom, "propext" | "Classical.choice" | "Quot.sound"),
                    "{report}"
                );
            }
        }
    }
    assert_eq!(reports.next(), None, "unexpected Lean output: {stdout}");
}
