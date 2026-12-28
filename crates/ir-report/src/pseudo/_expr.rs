use super::super::status::{FpUpdate, SseComplete, SseDenormal, SseStatus};
use super::super::facts::{Def, Values};
use ir_core::ast::*;

pub(in crate::pseudo) enum Rewrite<'a> {
    Slice { base: &'a Operand, lo: u16, take: u16, signed: bool },
    Binary(Binary, &'a Operand, &'a Operand),
    Broadcast(&'a Operand),
    EqMask(&'a Operand, &'a Operand, u16),
    HighBits(&'a Operand, u16),
    Multiply(&'a Operand, Bits),
    BorrowMask { condition: &'a Operand, nonzero: bool },
    SignedZero(&'a Operand, &'static str),
    Extend { base: &'a Operand, bits: u16, signed: bool },
    Offset { base: &'a Operand, sext: bool, delta: Bits },
    Literal(Bits),
    Rounding(&'a Operand),
    FpStatus(FpUpdate<'a>),
    SseStatus(SseStatus<'a>),
    SseComplete(SseComplete<'a>),
    InsertLow { base: &'a Operand, value: &'a Operand, bits: u16 },
    EntryStack(i64),
}

impl<'a> Rewrite<'a> {
    pub(in crate::pseudo) fn operands(&self) -> impl Iterator<Item = &'a Operand> + use<'a> {
        let operands = match self {
            Self::Binary(_, x, y) | Self::EqMask(x, y, _) => [Some(*x), Some(*y), None, None],
            Self::Slice { base, .. } | Self::Broadcast(base) | Self::HighBits(base, _)
            | Self::Multiply(base, _) | Self::Rounding(base) | Self::SignedZero(base, _)
            | Self::Extend { base, .. } | Self::Offset { base, .. }
            | Self::BorrowMask { condition: base, .. } => [Some(*base), None, None, None],
            Self::EntryStack(_) | Self::Literal(_) => [None; 4],
            Self::InsertLow { base, value, .. } => [Some(*base), Some(*value), None, None],
            Self::FpStatus(u) => [Some(u.base), Some(u.flags), Some(u.trap), u.condition],
            Self::SseStatus(s) => match s.denormal {
                SseDenormal::None | SseDenormal::Always => [Some(s.flags), None, None, None],
                SseDenormal::One(_, a) | SseDenormal::Other(a) => [Some(s.flags), Some(a), None, None],
                SseDenormal::Two(_, a, b) => [Some(s.flags), Some(a), Some(b), None],
            },
            Self::SseComplete(c) => match c.status.denormal {
                SseDenormal::None | SseDenormal::Always => [Some(c.base), Some(c.status.flags), None, None],
                SseDenormal::One(_, a) | SseDenormal::Other(a) => [Some(c.base), Some(c.status.flags), Some(a), None],
                SseDenormal::Two(_, a, b) => [Some(c.base), Some(c.status.flags), Some(a), Some(b)],
            },
        };
        operands.into_iter().flatten()
    }
}

/// Exact low-part preserving insertion into `bv64` (low 8 bits) or `bv128` (low 32 bits).
/// Never matches zero-extending `Op::ZExt` or upper-clearing vector moves.
pub(super) fn insert_low<'a>(values: &Values<'a>, root: &'a Inst) -> Option<Rewrite<'a>> {
    let (Op::Concat, [high, low], [out]) = (&root.op, root.args.as_slice(), root.results.as_slice()) else {
        return None;
    };
    let (low_bits, hi_bits) = match (out.width.bits(), values.width(low).bits()) {
        (64, 8) => (8u16, 56u16),
        (128, 32) => (32u16, 96u16),
        _ => return None,
    };
    let def = values.def(high)?;
    let [base] = def.inst.args.as_slice() else { return None; };
    if def.lane != 0
        || values.width(base) != out.width
        || !matches!(def.inst.op, Op::Extract { lo, width } if lo == low_bits && width.bits() == hi_bits)
    {
        return None;
    }
    Some(Rewrite::InsertLow { base, value: low, bits: low_bits })
}

fn zero(values: &Values<'_>, arg: &Operand) -> bool {
    values.bits(arg).is_some_and(|bits| bits.low_u64() == 0 && bits.as_biguint().is_none_or(|v| v.bits() == 0))
}

/// Only lane zero is being replaced. The producing subtract's borrow,
/// unlike its signed overflow, tests y != 0 iff its input borrow was zero.
pub(super) fn borrow_mask<'a>(values: &Values<'a>, root: &'a Inst) -> Option<Rewrite<'a>> {
    let (Op::Sbb, [x, other, carry]) = (&root.op, root.args.as_slice()) else { return None; };
    if x != other { return None; }
    if let Some(Def { inst, lane: 1, .. }) = values.def(carry)
        && let (Op::Sbb, [a, y, c]) = (&inst.op, inst.args.as_slice())
        && zero(values, a) && zero(values, c)
    {
        return Some(Rewrite::BorrowMask { condition: y, nonzero: true });
    }
    Some(Rewrite::BorrowMask { condition: carry, nonzero: false })
}

pub(super) fn signed_zero<'a>(values: &Values<'a>, root: &'a Inst) -> Option<Rewrite<'a>> {
    let sign = |inst: &'a Inst| {
        let (Op::Extract { lo, width: Width::B1 }, [x]) = (&inst.op, inst.args.as_slice()) else { return None; };
        (*lo == values.width(x).bits() - 1).then_some(x)
    };
    let (inst, negated) = match (&root.op, root.args.as_slice()) {
        (Op::Unary(Unary::Not), [arg]) => (values.def(arg)?.inst, true),
        _ => (root, false),
    };
    if let Some(x) = sign(inst) {
        return Some(Rewrite::SignedZero(x, if negated { ">=" } else { "<" }));
    }
    let (Op::Binary(Binary::Or), [a, b]) = (&inst.op, inst.args.as_slice()) else { return None; };
    for (bit, eq) in [(a, b), (b, a)] {
        if let Some(x) = values.def(bit).and_then(|d| sign(d.inst))
            && let Some(test) = values.def(eq)
            && let (Op::Binary(Binary::Eq), [lhs, rhs]) = (&test.inst.op, test.inst.args.as_slice())
            && (lhs == x && zero(values, rhs) || rhs == x && zero(values, lhs))
        {
            return Some(Rewrite::SignedZero(x, if negated { ">" } else { "<=" }));
        }
    }
    None
}

pub(super) fn shift_mask<'a>(values: &Values<'a>, root: &'a Inst) -> Option<Rewrite<'a>> {
    let (Op::Binary(op @ (Binary::LShr | Binary::AShr)), [left, count]) = (&root.op, root.args.as_slice()) else {
        return None;
    };
    let inner = values.def(left)?.inst;
    let (Op::Binary(Binary::Shl), [base, shift]) = (&inner.op, inner.args.as_slice()) else { return None; };
    let n = values.bits(count)?;
    if values.bits(shift)? != n || n.as_biguint().is_some_and(|v| v.bits() > 16) { return None; }
    let shift = u16::try_from(n.low_u64()).ok()?;
    let bits = values.width(base).bits().checked_sub(shift)?;
    (shift != 0 && matches!(bits, 8 | 16 | 32))
        .then_some(Rewrite::Extend { base, bits, signed: *op == Binary::AShr })
}

/// Reassociate modulo one address width. Across sext we need a proof
/// about the *inner* signed addition, not just a word-pointer ABI: an
/// effective address is still a full-width L1 add, even on a word ABI.
pub(super) fn split_constant<'a>(values: &Values<'a>, root: &Inst) -> Option<Rewrite<'a>> {
    let out = root.results.first()?;
    let width = out.width;
    if width.bits() > 64 { return None; }
    let result = Operand::Value(out.id);
    let (inner, outer) = values.base_offset(&result)?;
    let delta = |k: i64| Bits::from_u64(width, k.wrapping_add(outer) as u64);
    let def = values.def(inner)?;
    if let (Op::SExt(_), [word]) = (&def.inst.op, def.inst.args.as_slice()) {
        let bits = values.width(word).bits();
        let as_signed = |x: u64| ((x << (64 - bits)) as i64) >> (64 - bits);
        if let Some(k) = values.small(word) {
            return Some(Rewrite::Literal(delta(as_signed(k))));
        }
        let (base, k) = values.base_offset(word)?;
        let k = as_signed(k as u64);
        // zext of a narrower word lies in [0, 2^n-1]. Check both
        // endpoints before moving the displacement across the extension.
        let source = values.def(base)?.inst;
        let (Op::ZExt(_), [narrow]) = (&source.op, source.args.as_slice()) else { return None; };
        let src_bits = values.width(narrow).bits();
        if src_bits >= bits { return None; }
        let max = (1i128 << src_bits) - 1;
        if max + i128::from(k) >= 1i128 << (bits - 1) { return None; }
        return Some(Rewrite::Offset { base, sext: true, delta: delta(k) });
    }
    let (mut base, mut k) = values.base_offset(inner)?;
    for _ in 0..30 {
        let Some((next, offset)) = values.base_offset(base) else { break; };
        k = k.wrapping_add(offset);
        base = next;
    }
    Some(Rewrite::Offset { base, sext: false, delta: delta(k) })
}

/// Count leaves as well as operations. A depth limit alone still allows a
/// balanced tree to grow exponentially before it gets its own binding.
#[derive(Clone, Copy)]
pub(in crate::pseudo) struct Size {
    depth: u8,
    nodes: u8,
}

impl Size {
    pub(super) const ATOM: Self = Self { depth: 1, nodes: 1 };

    pub(super) fn expression(children: impl Iterator<Item = Self>) -> Option<Self> {
        let mut size = Self::ATOM;
        for child in children {
            size.depth = size.depth.max(child.depth + 1);
            size.nodes += child.nodes;
            if size.depth > 8 || size.nodes > 31 { return None; }
        }
        Some(size)
    }
}

/// Shift-add or shift-subtract in one bitvector ring, with an unshifted x
/// contributing 2^0. Do not infer identity between different captures.
pub(super) fn shift_add<'a>(values: &Values<'a>, root: &'a Inst) -> Option<Rewrite<'a>> {
    let (Op::Binary(op @ (Binary::Add | Binary::Sub)), [a, b], [out]) = (&root.op, root.args.as_slice(), root.results.as_slice()) else {
        return None;
    };
    let width = out.width;
    let shift = |arg: &'a Operand| {
        if values.width(arg) != width { return None; }
        let Some(Def { inst, lane: 0, .. }) = values.def(arg).filter(|def| def.inst.op == Op::Binary(Binary::Shl)) else {
            return Some((arg, 0));
        };
        let [base, count] = inst.args.as_slice() else { return None; };
        if values.width(base) != width || values.width(count) != width { return None; }
        let count = values.bits(count)?;
        if count.as_biguint().is_some_and(|n| n.bits() > u64::from(u16::BITS)) { return None; }
        let count = u16::try_from(count.low_u64()).ok()?;
        (count != 0 && count < width.bits()).then_some((base, count))
    };
    let (x, a) = shift(a)?;
    let (y, b) = shift(b)?;
    if x != y || a == 0 && b == 0 { return None; }
    if *op == Binary::Sub {
        if a == 0 || b != 0 { return None; }
        let factor = if let Some(hot) = 1u64.checked_shl(a.into()) {
            Bits::from_u64(width, hot - 1)
        } else {
            let hot = Bits::one_hot(width, a)?;
            Bits::from_biguint(width, hot.as_biguint()? - 1u8)
        };
        return Some(Rewrite::Multiply(x, factor));
    }
    let inline = 1u64.checked_shl(a.into()).zip(1u64.checked_shl(b.into())).and_then(|(a, b)| {
        if width.bits() <= 64 { Some(a.wrapping_add(b)) } else { a.checked_add(b) }
    });
    let factor = if let Some(inline) = inline {
        Bits::from_u64(width, inline)
    } else {
        let a = Bits::one_hot(width, a)?;
        let b = Bits::one_hot(width, b)?;
        Bits::from_biguint(width, a.as_biguint()? + b.as_biguint()?)
    };
    Some(Rewrite::Multiply(x, factor))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn val(id: u32) -> Operand { Operand::Value(ValueId(id)) }

    fn imm(width: Width, value: u64) -> Operand { Operand::Imm(Bits::from_u64(width, value)) }

    fn bits(n: u16) -> Width { Width::new(n).expect("fixture bit width") }

    fn inst(id: u32, width: Width, op: Op, args: Vec<Operand>) -> Inst {
        Inst { results: vec![Binding { id: ValueId(id), width }], op, args }
    }

    fn body(params: &[Width], insts: Vec<Inst>) -> Function {
        Function {
            name: String::new(),
            params: params.iter().enumerate().map(|(i, &width)| Binding { id: ValueId(i as u32), width }).collect(),
            returns: Vec::new(),
            blocks: vec![Block { params: Vec::new(), insts, term: Term::Return(Vec::new()) }],
        }
    }

    fn factor(body: &Function) -> Option<(&Operand, Bits)> {
        let values = Values::new(body);
        let Rewrite::Multiply(base, factor) = shift_add(&values, body.blocks[0].insts.last()?)? else { unreachable!() };
        Some((base, factor))
    }

    #[test]
    fn shift_add_preserves_full_width_and_modular_factor() {
        let width = bits(128);
        let bin = |id, op, args| inst(id, width, Op::Binary(op), args);
        let wide = body(&[width], vec![
            bin(1, Binary::Shl, vec![val(0), imm(width, 70)]),
            bin(2, Binary::Add, vec![val(0), val(1)]),
        ]);
        let (base, multiplier) = factor(&wide).expect("exact wide multiplier");
        assert_eq!(*base, val(0));
        assert_eq!(multiplier, Bits::parse(width, "0x400000000000000001").expect("fixture multiplier"));

        let width = Width::B8;
        let wrapping = body(&[width], vec![
            inst(1, width, Op::Binary(Binary::Shl), vec![val(0), imm(width, 7)]),
            inst(2, width, Op::Binary(Binary::Add), vec![val(1), val(1)]),
        ]);
        assert_eq!(factor(&wrapping).expect("exact wrapping multiplier").1, Bits::from_u64(width, 0));
    }

    #[test]
    fn shift_add_rejects_wrong_widths_counts_and_captures() {
        let width = bits(128);
        let mut f = body(&[width, width], vec![
            inst(2, width, Op::Binary(Binary::Shl), vec![val(0), imm(width, 3)]),
            inst(3, width, Op::Binary(Binary::Add), vec![val(2), val(0)]),
        ]);
        assert_eq!(factor(&f).expect("exact multiplier").1, Bits::from_u64(width, 9));
        for bad in [
            imm(Width::B64, 3), imm(width, 0), imm(width, u64::from(width.bits())),
            Operand::Imm(Bits::parse(width, "0x10000000000000003").expect("wide shift count")), val(1),
        ] {
            f.blocks[0].insts[0].args[1] = bad;
            assert!(factor(&f).is_none());
        }
        f.blocks[0].insts[0].args[1] = imm(width, 3);
        f.blocks[0].insts[1].args[1] = val(1);
        assert!(factor(&f).is_none());
        f.blocks[0].insts[1].args[1] = val(0);
        f.blocks[0].insts[0].op = Op::Binary(Binary::LShr);
        assert!(factor(&f).is_none());
    }

    #[test]
    fn rounding_requires_the_exact_permutation_of_one_mxcsr_capture() {
        let reg = RegId(23);
        let matches = |f: &Function| {
            let values = Values::new(f);
            matches!(super::super::StatusRegisterModel::MXCSR.rounding(&values, &f.blocks[0].insts[6]),
                Some(base) if *base == val(0))
        };
        let extract = |id, lo, from| inst(id, Width::B1, Op::Extract { lo, width: Width::B1 }, vec![val(from)]);
        let mut f = body(&[], vec![
            inst(0, Width::B32, Op::ReadReg(reg, Width::B32), vec![]),
            inst(1, Width::B32, Op::ReadReg(reg, Width::B32), vec![]),
            extract(2, 13, 0),
            extract(3, 14, 0),
            inst(4, Width::B1, Op::Binary(Binary::Xor), vec![val(3), val(2)]),
            inst(5, bits(2), Op::Concat, vec![val(4), val(3)]),
            inst(6, Width::B3, Op::Concat, vec![imm(Width::B1, 0), val(5)]),
        ]);
        assert!(matches(&f));
        f.blocks[0].insts[6] = inst(6, Width::B3, Op::ZExt(Width::B3), vec![val(5)]);
        assert!(matches(&f));
        f.blocks[0].insts[2] = extract(2, 13, 1);
        assert!(!matches(&f));
        f.blocks[0].insts[2] = extract(2, 12, 0);
        assert!(!matches(&f));
        f.blocks[0].insts[2] = extract(2, 13, 0);
        f.blocks[0].insts[0].op = Op::ReadReg(RegId(24), Width::B32);
        assert!(!matches(&f));
    }

    #[test]
    fn folding_limits_both_balanced_and_deep_expressions() {
        let mut tree = Size::ATOM;
        for _ in 0..4 {
            tree = Size::expression([tree, tree].into_iter()).expect("within the node cap");
        }
        assert_eq!(tree.nodes, 31);
        assert!(Size::expression([tree].into_iter()).is_none());

        let mut chain = Size::ATOM;
        for _ in 0..7 {
            chain = Size::expression([chain].into_iter()).expect("within the depth cap");
        }
        assert_eq!(chain.depth, 8);
        assert!(Size::expression([chain].into_iter()).is_none());
    }
}
