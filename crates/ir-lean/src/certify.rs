//! Export a candidate invariant, not a Rust assertion that it is sound. Only
//! successful elaboration of `exportedCertificate_valid` by Lean certifies it.
use std::fmt::Write;

use ir_analysis::value::{Relation, ValueAnalysis};
use ir_core::ast::{BlockId, Function, Term};

fn order(rel: Relation) -> &'static str {
    match rel {
        Relation::Ult => ".ult",
        Relation::Ule => ".ule",
        Relation::Slt => ".slt",
        Relation::Sle => ".sle",
        Relation::Eq => ".eq",
        Relation::Ne => ".ne",
    }
}

/// Serialize each non-Top scalar and the public Pentagon relations at every
/// terminator, including facts on dominating values.
/// Signed intervals use mathematical integers, not zero-padded machine words.
/// The trusted checker consumes the embedded function, not an external CFG or
/// Rust worklist trace. A rejected or unfinished kernel check is not a proof.
/// Control outside the block-step fragment is an explicit export error.
pub fn export(f: &Function, analysis: &ValueAnalysis) -> Result<String, String> {
    for (i, block) in f.blocks.iter().enumerate() {
        match block.term {
            Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) => {}
            Term::Call { .. } | Term::IndirectJump { .. } | Term::TrapExit(_) => {
                return Err(format!("bb{i}: certificate checker supports Jump, BranchIf and Return"));
            }
        }
    }
    if f.blocks.len() != analysis.snapshots().len() {
        return Err("certificate and function have different block counts".into());
    }
    let mut lean = crate::export(f)?;
    lean.push_str(include_str!("semantics.lean"));
    lean.push('\n');
    lean.push_str(include_str!("certify.lean"));
    lean.push_str("\nnamespace CustomIR\n\ndef exportedCertificate : Certificate := [\n");
    let mut scalars = Vec::new();
    let mut relations = Vec::new();
    for (i, state) in analysis.snapshots().enumerate() {
        if i != 0 {
            lean.push_str(",\n");
        }
        write!(lean, "  {{ reachable := {}, facts := [", state.is_some()).expect("string");
        scalars.clear();
        scalars.extend(state.into_iter().flatten());
        scalars.sort_unstable_by_key(|&(id, _)| id);
        for (j, &(id, fact)) in scalars.iter().enumerate() {
            let (Some((zero, one)), Some((lo, hi)), Some((slo, shi))) =
                (fact.known_bits(), fact.unsigned(), fact.signed()) else {
                return Err("non-Top certificate fact on an unsupported scalar width".into());
            };
            if j != 0 {
                lean.push(',');
            }
            write!(lean, "\n    {{ id := {}, width := {}, zero := {zero}, one := {one}, lo := {lo}, hi := {hi}, slo := {slo}, shi := {shi} }}", id.0, fact.width().bits()).expect("string");
        }
        lean.push_str("], relations := [");
        relations.clear();
        relations.extend(analysis.relations(BlockId(i as u32)));
        relations.sort_unstable();
        for (j, &(lhs, rhs, rel)) in relations.iter().enumerate() {
            if j != 0 {
                lean.push(',');
            }
            write!(lean, "\n    {{ lhs := {}, rhs := {}, rel := {} }}", lhs.0, rhs.0, order(rel)).expect("string");
        }
        lean.push_str("] }");
    }
    lean.push_str("\n]\n\nset_option maxRecDepth 8192 in\nset_option maxHeartbeats 2000000 in\ntheorem exportedCertificate_valid : checkCertificate exportedFunction exportedCertificate = true := by decide\n\ntheorem exportedCertificate_sound : Covers exportedFunction exportedCertificate :=\n  checkCertificate_sound exportedCertificate_valid\n\nend CustomIR\n");
    Ok(lean)
}
