//! Export a candidate invariant, not a Rust assertion that it is sound. Only
//! successful elaboration of `exportedCertificate_valid` by Lean certifies it.
use std::collections::HashSet;
use std::fmt::Write;

use ir_analysis::value::{Relation, ValueAnalysis};
use ir_core::ast::{BlockId, Function, Operand, Term, ValueId};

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
/// terminator, including facts on dominating values, except where the
/// checker could not confirm them and nothing later reads them (see
/// [`Exported`]).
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
    lean.push_str(crate::SEMANTICS);
    lean.push('\n');
    lean.push_str(include_str!("certify.lean"));
    lean.push_str("\nnamespace CustomIR\n\ndef exportedCertificate : Certificate := [\n");
    let exported = Exported::new(f);
    let mut scalars = Vec::new();
    let mut relations = Vec::new();
    for (i, state) in analysis.snapshots().enumerate() {
        if i != 0 {
            lean.push_str(",\n");
        }
        write!(lean, "  {{ reachable := {}, facts := [", state.is_some()).expect("string");
        scalars.clear();
        scalars.extend(state.into_iter().flatten().filter(|&(id, _)| exported.keeps(i, id)));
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
        relations.extend(analysis.relations(BlockId(i as u32)).filter(|&(lhs, rhs, _)| exported.keeps(i, lhs) && exported.keeps(i, rhs)));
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

/// The checker replays a loop from the claims at its header (the target of a
/// backward edge, in block order) and follows increasing block indices from
/// there. Values computed before the loop are related to each other inside it
/// only through the header's listed facts and relations, so a fact the
/// analysis derived from how one was computed from another (a source refined
/// through its extension) cannot be confirmed past the header. Such a value's
/// facts are left out at a block after a loop header that does not read it and
/// after which no block reads it: they constrain nothing there.
struct Exported {
    /// Per block: the values it reads (instructions, terminator, edge
    /// arguments) or a block after it reads.
    in_play: Vec<HashSet<ValueId>>,
    /// Per block: the values each loop replay reaching it past its header computes.
    replays: Vec<Vec<usize>>,
    computed: Vec<HashSet<ValueId>>,
}

impl Exported {
    fn new(f: &Function) -> Self {
        let n = f.blocks.len();
        let value = |arg: &Operand| match arg {
            Operand::Value(id) => Some(*id),
            Operand::Imm(_) => None,
        };
        let defined: Vec<HashSet<ValueId>> = f.blocks.iter().map(|b| {
            b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results)).map(|r| r.id).collect()
        }).collect();
        let reads: Vec<HashSet<ValueId>> = f.blocks.iter().map(|b| {
            let mut reads: HashSet<ValueId> = b.insts.iter().flat_map(|i| &i.args).filter_map(value).collect();
            b.term.visit_operands(|arg| reads.extend(value(arg)));
            reads
        }).collect();
        let successors = |b: usize| f.blocks[b].term.edges().map(|e| e.block.0 as usize).filter(|&s| s < n);
        let mut live_in = reads.clone();
        let mut changed = true;
        while changed {
            changed = false;
            for b in (0..n).rev() {
                let after: Vec<ValueId> = successors(b).flat_map(|s| live_in[s].iter().copied()).collect();
                for id in after {
                    if !defined[b].contains(&id) && live_in[b].insert(id) {
                        changed = true;
                    }
                }
            }
        }
        let in_play = (0..n).map(|b| reads[b].iter().chain(successors(b).flat_map(|s| &live_in[s])).copied().collect()).collect();
        let headers: HashSet<usize> = (0..n).flat_map(|b| successors(b).filter(move |&s| s <= b)).collect();
        let mut replays = vec![Vec::new(); n];
        let mut computed = Vec::new();
        for header in headers {
            let mut reached = vec![false; n];
            reached[header] = true;
            let mut values = HashSet::new();
            for b in header..n {
                if !reached[b] {
                    continue;
                }
                values.extend(defined[b].iter().copied());
                if b != header {
                    replays[b].push(computed.len());
                }
                for s in successors(b).filter(|&s| s > b) {
                    reached[s] = true;
                }
            }
            computed.push(values);
        }
        Self { in_play, replays, computed }
    }

    fn keeps(&self, block: usize, id: ValueId) -> bool {
        self.in_play[block].contains(&id) || self.replays[block].iter().all(|&replay| self.computed[replay].contains(&id))
    }
}
