use ir_core::ast::{Binary, Binding, Op, Unary, Width};

use super::{AbsVal, as_signed, low_mask, signed_limits};

mod arithmetic;

/// Transfer a verified operation. State, floating point, and bitvectors wider
/// than 64 bits have no value semantics in this domain.
pub fn transfer(op: &Op, args: &[AbsVal], results: &[Binding]) -> Vec<AbsVal> {
    let mut out = Vec::with_capacity(results.len());
    transfer_into(op, args, results, &mut out);
    out
}

/// Reuse the caller's result buffer during fixed-point iteration.
pub(crate) fn transfer_into(op: &Op, args: &[AbsVal], results: &[Binding], out: &mut Vec<AbsVal>) {
    out.clear();
    if args.iter().any(|a| a.width.bits() > 64) || results.iter().any(|r| r.width.bits() > 64) {
        out.extend(results.iter().map(|r| AbsVal::top(r.width)));
        return;
    }
    let value = match op {
        Op::Const(bits) => AbsVal::constant(bits.width(), bits.low_u64()),
        Op::Unary(op) => unary(*op, args[0]),
        Op::Binary(op) => binary(*op, args[0], args[1]),
        Op::Adc | Op::Sbb => {
            out.extend(arithmetic::flagged(
                args[0],
                args[1],
                args[2],
                matches!(op, Op::Sbb),
            ));
            return;
        }
        Op::Select => match args[0].u {
            (1, 1) => args[1],
            (0, 0) => args[2],
            _ => args[1].join(args[2]),
        },
        Op::Extract { lo, width } => extract(args[0], *lo, *width),
        Op::Concat => concat(args[0], args[1], results[0].width),
        Op::ZExt(width) | Op::SExt(width) => extend(args[0], *width, matches!(op, Op::SExt(_))),
        Op::Trunc(width) => extract(args[0], 0, *width),
        Op::LaneMap { lane, op } => lane_map(*op, *lane, args[0], args[1]),
        Op::ByteSelect => byte_select(args[0], args[1]),
        Op::Fp(_)
        | Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(..)
        | Op::WriteMem(..)
        | Op::ReadInput(..)
        | Op::Havoc(_) | Op::Observe(_)
        | Op::Trap(..)
        | Op::Barrier(..)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => {
            out.extend(results.iter().map(|r| AbsVal::top(r.width)));
            return;
        }
    };
    out.push(value);
}

/// A pair of interval hulls, before reduction with the known-bit component.
#[derive(Clone, Copy)]
struct Bounds {
    u: (u64, u64),
    s: (i64, i64),
}

impl Bounds {
    fn unsigned(width: Width, lo: u128, hi: u128) -> Self {
        Self::wrapping(width, lo as u64, hi - lo)
    }

    fn signed(width: Width, lo: i128, hi: i128) -> Self {
        Self::wrapping(width, lo as u64, hi.abs_diff(lo))
    }

    fn wrapping(width: Width, start: u64, span: u128) -> Self {
        let bits = width.bits();
        let mask = low_mask(bits);
        let start = start & mask;
        let sign_bit = 1u64 << (bits - 1);
        // Both orderings advance one bit pattern at a time; signed order starts
        // at the sign bit rather than zero. A crossing takes the full hull in
        // that ordering, not necessarily also in the other one.
        let hull = |first| {
            let end = u128::from(first) + span.min(u128::from(mask));
            if end > u128::from(mask) {
                (0, mask)
            } else {
                (first, end as u64)
            }
        };
        let (slo, shi) = hull(start ^ sign_bit);
        Self {
            u: hull(start),
            s: (
                as_signed(slo ^ sign_bit, bits),
                as_signed(shi ^ sign_bit, bits),
            ),
        }
    }

    fn intersect(self, other: Self) -> Self {
        Self {
            u: (self.u.0.max(other.u.0), self.u.1.min(other.u.1)),
            s: (self.s.0.max(other.s.0), self.s.1.min(other.s.1)),
        }
    }

    fn value(self, width: Width, zero: u64, one: u64) -> AbsVal {
        let mask = low_mask(width.bits());
        AbsVal {
            width,
            u: self.u,
            s: self.s,
            zero: zero & mask,
            one: one & mask,
        }
        .reduce()
        .expect("transfer must include concrete results")
    }
}

fn u_range(width: Width, lo: u64, hi: u64) -> AbsVal {
    Bounds::unsigned(width, u128::from(lo), u128::from(hi)).value(width, 0, 0)
}

fn flag(value: bool) -> AbsVal {
    AbsVal::constant(Width::B1, u64::from(value))
}

fn join_into(result: &mut Option<AbsVal>, value: AbsVal) {
    *result = Some(result.map_or(value, |old| old.join(value)));
}

fn unary(op: Unary, a: AbsVal) -> AbsVal {
    let width = a.width;
    let bits = width.bits();
    let mask = low_mask(bits);
    match op {
        Unary::Not => Bounds {
            u: (mask ^ a.u.1, mask ^ a.u.0),
            s: (!a.s.1, !a.s.0),
        }
        .value(width, a.one, a.zero),
        Unary::Neg => arithmetic::add_sub(AbsVal::constant(width, 0), a, true),
        Unary::Clz => {
            let clz = |u: u64| u64::from(u.leading_zeros() - u32::from(64 - bits));
            u_range(width, clz(a.u.1), clz(a.u.0))
        }
        Unary::Ctz => u_range(
            width,
            u64::from(a.zero.trailing_ones()),
            u64::from(a.one.trailing_zeros().min(u32::from(bits))),
        ),
        Unary::Popcnt => u_range(
            width,
            u64::from(a.one.count_ones()),
            u64::from(u32::from(bits) - a.zero.count_ones()),
        ),
    }
}

fn binary(op: Binary, a: AbsVal, b: AbsVal) -> AbsVal {
    use Binary::*;

    let width = a.width;
    let bits = width.bits();
    let mask = low_mask(bits);
    let full = Bounds {
        u: (0, mask),
        s: signed_limits(bits),
    };
    match op {
        Add | Sub => arithmetic::add_sub(a, b, op == Sub),
        Mul => arithmetic::multiply(a, b),
        UDiv | URem => arithmetic::unsigned_div_rem(a, b, op == UDiv),
        SDiv | SRem => arithmetic::signed_div_rem(a, b, op == SDiv),
        And => {
            let bounds = Bounds {
                u: (0, a.u.1.min(b.u.1)),
                ..full
            };
            bounds.value(width, a.zero | b.zero, a.one & b.one)
        }
        Or => {
            let bounds = Bounds {
                u: (a.u.0.max(b.u.0), mask),
                ..full
            };
            bounds.value(width, a.zero & b.zero, a.one | b.one)
        }
        Xor => full.value(
            width,
            (a.one & b.one) | (a.zero & b.zero),
            (a.one & b.zero) | (a.zero & b.one),
        ),
        Shl => shift(Shift::Shl, a, b),
        LShr => shift(Shift::LShr, a, b),
        AShr => shift(Shift::AShr, a, b),
        Rol => shift(Shift::Rol, a, b),
        Ror => shift(Shift::Ror, a, b),
        Eq | Ne => {
            if a.u.0 == a.u.1 && a.u == b.u {
                flag(op == Eq)
            } else if a.intersect(b).is_none() {
                flag(op == Ne)
            } else {
                AbsVal::top(Width::B1)
            }
        }
        ULt => order(a.u, b.u, false),
        ULe => order(a.u, b.u, true),
        SLt => order(a.s, b.s, false),
        SLe => order(a.s, b.s, true),
    }
}

fn order<T: Ord>((alo, ahi): (T, T), (blo, bhi): (T, T), equal: bool) -> AbsVal {
    let less = |a: T, b: T| if equal { a <= b } else { a < b };
    if less(ahi, blo) {
        flag(true)
    } else if !less(alo, bhi) {
        flag(false)
    } else {
        AbsVal::top(Width::B1)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shift { Shl, LShr, AShr, Rol, Ror }

fn shift(op: Shift, a: AbsVal, mut b: AbsVal) -> AbsVal {
    let bits = u64::from(a.width.bits());
    let (rotates, limit) = match op {
        Shift::Rol | Shift::Ror => (true, bits),
        Shift::AShr => (false, bits - 1),
        Shift::Shl | Shift::LShr => (false, bits),
    };
    if bits == 1 && (rotates || op == Shift::AShr) {
        return a;
    }
    if b.u.0 == b.u.1 {
        let amount = if rotates {
            b.u.0 % bits
        } else {
            b.u.0.min(bits)
        };
        return shift_at(op, a, amount as u16);
    }
    if rotates {
        b = arithmetic::unsigned_div_rem(b, AbsVal::constant(a.width, bits), false);
    }
    // Only the effective counts are bounded and visited, never the data
    // operands. Out-of-range counts are one class under the IR semantics.
    let mut result = None;
    if !rotates && b.u.1 >= limit {
        join_into(&mut result, shift_at(op, a, limit as u16));
    }
    for count in b.u.0..=b.u.1.min(limit.saturating_sub(1)) {
        if b.contains(count) {
            join_into(&mut result, shift_at(op, a, count as u16));
        }
    }
    result.expect("the shift count has a witness")
}

fn shift_at(op: Shift, a: AbsVal, amount: u16) -> AbsVal {
    use Shift::*;

    let width = a.width;
    let bits = width.bits();
    if amount == 0 {
        return a;
    }
    match op {
        Shl | LShr if amount >= bits => AbsVal::constant(width, 0),
        Shl => Bounds::unsigned(
            width,
            u128::from(a.u.0) << amount,
            u128::from(a.u.1) << amount,
        )
        .intersect(Bounds::signed(
            width,
            i128::from(a.s.0) << amount,
            i128::from(a.s.1) << amount,
        ))
        .value(
            width,
            (a.zero << amount) | low_mask(amount),
            a.one << amount,
        ),
        LShr => Bounds::unsigned(
            width,
            u128::from(a.u.0 >> amount),
            u128::from(a.u.1 >> amount),
        )
        .value(
            width,
            (a.zero >> amount) | (low_mask(bits) ^ low_mask(bits - amount)),
            a.one >> amount,
        ),
        AShr => {
            let amount = amount.min(bits - 1);
            let shift_bits = |v| (as_signed(v, bits) >> amount) as u64;
            Bounds::signed(
                width,
                i128::from(a.s.0 >> amount),
                i128::from(a.s.1 >> amount),
            )
            .value(width, shift_bits(a.zero), shift_bits(a.one))
        }
        Rol | Ror => {
            let cut = if op == Rol { bits - amount } else { amount };
            let low = extract(a, 0, Width::new(cut).expect("nonzero rotate split"));
            let high = extract(
                a,
                cut,
                Width::new(bits - cut).expect("nonzero rotate split"),
            );
            concat(low, high, width)
        }
    }
}

fn extract(a: AbsVal, lo: u16, width: Width) -> AbsVal {
    if lo == 0 && width == a.width {
        return a;
    }
    Bounds::unsigned(width, u128::from(a.u.0 >> lo), u128::from(a.u.1 >> lo))
        .intersect(Bounds::signed(
            width,
            i128::from(a.s.0 >> lo),
            i128::from(a.s.1 >> lo),
        ))
        .value(width, a.zero >> lo, a.one >> lo)
}

fn concat(high: AbsVal, low: AbsVal, width: Width) -> AbsVal {
    let shift = low.width.bits();
    Bounds {
        u: ((high.u.0 << shift) | low.u.0, (high.u.1 << shift) | low.u.1),
        s: (
            (high.s.0 << shift) | low.u.0 as i64,
            (high.s.1 << shift) | low.u.1 as i64,
        ),
    }
    .value(
        width,
        (high.zero << shift) | low.zero,
        (high.one << shift) | low.one,
    )
}

fn extend(a: AbsVal, width: Width, signed: bool) -> AbsVal {
    if a.width == width {
        return a;
    }
    let mask = low_mask(width.bits());
    let bits = a.width.bits();
    if signed {
        let extended = |v| as_signed(v, bits) as u64 & mask;
        Bounds {
            u: (extended(a.u.0), extended(a.u.1)),
            s: a.s,
        }
        .value(width, extended(a.zero), extended(a.one))
    } else {
        Bounds {
            u: a.u,
            s: (a.u.0 as i64, a.u.1 as i64),
        }
        .value(width, a.zero | (mask ^ low_mask(bits)), a.one)
    }
}

fn lane_map(op: Binary, lane: Width, a: AbsVal, b: AbsVal) -> AbsVal {
    let at = |offset| binary(op, extract(a, offset, lane), extract(b, offset, lane));
    let mut result = at(0);
    for offset in (lane.bits()..a.width.bits()).step_by(usize::from(lane.bits())) {
        let width = Width::new(offset + lane.bits()).expect("nonzero lane concatenation");
        result = concat(at(offset), result, width);
    }
    result
}

fn byte_select(source: AbsVal, indices: AbsVal) -> AbsVal {
    let bytes = u64::from(source.width.bits() / 8);
    let mut sources = [None; 8];
    let mut result = None;
    for i in 0..bytes as u16 {
        let index = extract(indices, 8 * i, Width::B8);
        let mut selected = (index.u.1 >= bytes).then(|| AbsVal::constant(Width::B8, 0));
        for j in index.u.0..=index.u.1.min(bytes - 1) {
            if index.contains(j) {
                let byte = *sources[j as usize]
                    .get_or_insert_with(|| extract(source, 8 * j as u16, Width::B8));
                join_into(&mut selected, byte);
            }
        }
        let byte = selected.expect("the byte index has a witness");
        result = Some(match result {
            Some(low) => concat(
                byte,
                low,
                Width::new(8 * (i + 1)).expect("nonzero byte width"),
            ),
            None => byte,
        });
    }
    result.expect("the vector has at least one byte")
}
