//! A finite control expression is a function of one observed SSA predicate.
//! Keep that predicate through width changes and arithmetic, so residual
//! branches need not recompute the encoded state number.
use std::collections::HashSet;
use super::*;

pub(super) fn selectors(block: &Block, live: &BTreeMap<ValueId, Width>) -> Vec<usize> {
    let Term::BranchIf { cond: Operand::Value(id), .. } = &block.term else { return Vec::new() };
    let mut used = HashSet::from([*id]);
    for inst in block.insts.iter().rev() {
        if inst.results.iter().any(|b| used.contains(&b.id)) {
            for arg in &inst.args {
                if let Operand::Value(id) = arg { used.insert(*id); }
            }
        }
    }
    block.params.iter().map(|b| &b.id).chain(live.keys()).enumerate()
        .filter_map(|(i, id)| used.contains(id).then_some(i)).collect()
}

struct Choice {
    source: Binding,
    // Indexed by whether source is nonzero.
    values: [Bits; 2],
}

#[derive(Default)]
pub(super) struct Choices(HashMap<ValueId, Choice>);

impl Choices {
    fn get(&self, arg: &Operand) -> Option<&Choice> {
        if let Operand::Value(id) = arg { self.0.get(id) } else { None }
    }

    pub fn record(&mut self, inst: &Inst, scratch: &mut Vec<Bits>) -> Result<(), String> {
        for b in &inst.results {
            if b.width == Width::B1 {
                self.0.insert(b.id, Choice { source: *b, values: [Bits::from_u64(b.width, 0), Bits::from_u64(b.width, 1)] });
            }
        }
        // The data lane of x - x - borrow is a predicate mask even
        // when the flags are live at a precise observation boundary.
        if let (Op::Sbb, [x, y, Operand::Value(id)]) = (&inst.op, inst.args.as_slice())
            && x == y && inst.results[0].width.bits() <= 64
        {
            let result = inst.results[0];
            self.0.insert(result.id, Choice {
                source: Binding { id: *id, width: Width::B1 },
                values: [Bits::from_u64(result.width, 0), Bits::from_u64(result.width, u64::MAX)],
            });
            return Ok(());
        }
        let [result] = inst.results.as_slice() else { return Ok(()) };
        if result.width == Width::B1 || result.width.bits() > 64 || !inst.op.is_total_pure() { return Ok(()); }
        if let (Op::Select, [Operand::Value(id), Operand::Imm(a), Operand::Imm(b)]) = (&inst.op, inst.args.as_slice()) {
            let source = Binding { id: *id, width: Width::B1 };
            self.0.insert(result.id, Choice { source, values: [b.clone(), a.clone()] });
            return Ok(());
        }
        if inst.op == Op::Binary(Binary::And)
            && let Some(mask) = inst.args.iter().find_map(imm).filter(|m| m.low_u64().is_power_of_two())
        {
            self.0.insert(result.id, Choice { source: *result, values: [Bits::from_u64(result.width, 0), mask.clone()] });
            return Ok(());
        }
        let mut dynamic = inst.args.iter().enumerate().filter(|(_, arg)| matches!(arg, Operand::Value(_)));
        let Some((index, arg)) = dynamic.next() else { return Ok(()) };
        if dynamic.next().is_some() || inst.args.len() > 3 { return Ok(()); }
        let Some(Choice { source, values: pair }) = self.get(arg) else { return Ok(()) };
        let mut args = [&pair[0]; 3];
        for (dst, arg) in args.iter_mut().zip(&inst.args) {
            if let Some(bits) = imm(arg) { *dst = bits; }
        }
        let mut eval = |value| {
            args[index] = value;
            eval_pure(&inst.op, &args[..inst.args.len()], scratch).map_err(String::from)?;
            Ok::<_, String>(scratch.pop().expect("one pure result"))
        };
        let values = [eval(&pair[0])?, eval(&pair[1])?];
        self.0.insert(result.id, Choice { source: *source, values });
        Ok(())
    }

    pub fn split(&self, edge: &mut Edge, selectors: &[usize]) -> Option<(Binding, Edge)> {
        for &i in selectors {
            let Some(Choice { source, values: [a, b] }) = edge.args.get(i).and_then(|arg| self.get(arg)) else { continue };
            if a == b {
                edge.args[i] = Operand::Imm(a.clone());
                continue;
            }
            let mut other = edge.clone();
            edge.args[i] = Operand::Imm(b.clone());
            other.args[i] = Operand::Imm(a.clone());
            return Some((*source, other));
        }
        None
    }
}

// The first alignment check remains executable. Only its equality edge
// establishes the congruence, including when SP does not meet the ABI.
pub(super) fn alignment(term: &Term, insts: &[Inst], scope: &Scope) -> Option<(bool, (u16, u64))> {
    let Term::BranchIf { cond: Operand::Value(id), .. } = term else { return None };
    let def = |id| insts.iter().rev().find(|i| matches!(i.results.as_slice(), [b] if b.id == id));
    let test = def(*id)?;
    let Op::Binary(cmp @ (Binary::Eq | Binary::Ne)) = test.op else { return None };
    let [Operand::Value(low), Operand::Imm(bits)] = test.args.as_slice() else { return None };
    let extract = def(*low)?;
    let Op::Extract { lo: 0, width } = extract.op else { return None };
    let offset = scope.frame(&extract.args[0])?;
    if width.bits() > offset.low_bits() { return None; }
    Some((cmp == Binary::Eq, (width.bits(), bits.low_u64().wrapping_sub(offset.offset))))
}
