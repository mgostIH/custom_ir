//! Untrusted loop-shape hints. The executor always runs the original guards;
//! neither stride recovery nor the choice of a candidate supplies a premise.
use super::*;
use ir_analysis::{stride, value};
use ir_core::ast::Binary;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) struct Distance {
    pub side: usize,
    pub end: ValueId,
    pub cur: ValueId,
}

#[derive(Clone, Copy)]
pub(super) struct Pair {
    pub scalar: Distance,
    pub unrolled: Distance,
}

impl Pair {
    pub(super) fn discover(fs: [&Function; 2], headers: [usize; 2]) -> Option<Self> {
        let (left, l) = cursor(fs[0], headers[0], 0)?;
        let (right, r) = cursor(fs[1], headers[1], 1)?;
        match (l, r) {
            (1, 2) => Some(Self { scalar: left, unrolled: right }),
            (2, 1) => Some(Self { scalar: right, unrolled: left }),
            _ => None,
        }
    }

    pub(super) fn schedule(self) -> [usize; 2] {
        if self.scalar.side == 0 { [2, 1] } else { [1, 2] }
    }
}

/// A bottom test compares the next value of an induction variable with an
/// endpoint. The actual backedge can be in a separate register-flush block.
/// Index its arguments, not all pairs of live slots or matching register IDs.
fn cursor(f: &Function, header: usize, side: usize) -> Option<(Distance, i64)> {
    let head = &f.blocks[header];
    let ast::Term::BranchIf { cond: Operand::Value(cond), .. } = head.term else { return None };
    let test = head.insts.iter().rev().find(|i| i.results.first().is_some_and(|r| r.id == cond))?;
    if !matches!(test.op, Op::Binary(Binary::Eq | Binary::Ne | Binary::ULt | Binary::ULe)) {
        return None;
    }
    let [Operand::Value(x), Operand::Value(y)] = test.args.as_slice() else { return None };
    let mut compared = HashMap::new();
    for edge in f.blocks.iter().flat_map(|b| b.term.edges()).filter(|e| e.block.0 as usize == header) {
        for (param, arg) in head.params.iter().zip(&edge.args) {
            let Operand::Value(next) = arg else { continue };
            if next != &param.id && (next == x || next == y) {
                compared.insert(param.id, if next == x { *y } else { *x });
            }
        }
    }
    if compared.is_empty() { return None; }
    let values = value::analyze(f).ok()?;
    stride::inductions(f, &values).ok()?.into_iter().find_map(|iv| {
        if iv.header.0 as usize != header || !matches!(iv.step, 1 | 2) { return None; }
        let end = *compared.get(&iv.variable)?;
        Some((Distance { side, end, cur: iv.variable }, iv.step))
    })
}
