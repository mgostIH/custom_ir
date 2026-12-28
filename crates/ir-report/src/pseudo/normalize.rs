//! Exact bitvector identities. Match the typed SSA graph, not its spelling.
//! Each replacement describes only lane zero; flags are accounted separately.
use super::{expr::Rewrite, *};

fn binary<'a>(v: &Values<'a>, x: &Operand, op: Binary) -> Option<(&'a Operand, &'a Operand)> {
    let def = v.def(x)?;
    let [a, b] = def.inst.args.as_slice() else {
        return None;
    };
    (def.lane == 0 && def.inst.op == Op::Binary(op)).then_some((a, b))
}

/// x xor y = x + y - 2*(x & y); ~x & y = y - (x & y) in Z/(2^n).
pub(super) fn difference<'a>(v: &Values<'a>, lhs: &Operand, rhs: &Operand) -> Option<Rewrite<'a>> {
    let (a, b) = binary(v, lhs, Binary::Xor)?;
    let (u, w) = binary(v, rhs, Binary::Add)?;
    if u != w {
        return None;
    }
    let (l, r) = binary(v, u, Binary::And)?;
    for (not_x, y) in [(l, r), (r, l)] {
        if let Some(def) = v.def(not_x)
            && def.inst.op == Op::Unary(Unary::Not)
        {
            let x = &def.inst.args[0];
            if (x == a && y == b) || (x == b && y == a) {
                return Some(Rewrite::Binary(Binary::Sub, x, y));
            }
        }
    }
    None
}

/// A lower bound in the original bitvector width. Limit total visits, not
/// just depth: a self-doubling DAG must not expand exponentially.
fn low_zeros(v: &Values<'_>, arg: &Operand, fuel: &mut u8) -> u16 {
    if *fuel == 0 { return 0; }
    *fuel -= 1;
    let width = v.width(arg).bits();
    if let Some(k) = v.small(arg) { return (k.trailing_zeros() as u16).min(width); }
    let Some(Def { inst, lane: 0, .. }) = v.def(arg) else { return 0 };
    match (&inst.op, inst.args.as_slice()) {
        (Op::Binary(op @ (Binary::Shl | Binary::LShr | Binary::AShr)), [x, count]) => {
            let Some(n) = v.small(count).filter(|&n| n < u64::from(width)) else { return 0 };
            if *op == Binary::Shl { n as u16 } else { low_zeros(v, x, fuel).saturating_sub(n as u16) }
        }
        (Op::Binary(Binary::Add | Binary::Sub), [a, b]) =>
            low_zeros(v, a, fuel).min(low_zeros(v, b, fuel)),
        (Op::Adc | Op::Sbb, [a, b, c]) if v.small(c) == Some(0) =>
            low_zeros(v, a, fuel).min(low_zeros(v, b, fuel)),
        _ => 0,
    }
}

/// Alias only leaves already present in L1. Consumers (including later
/// masks) see the selected operand before dead-code and fold budgeting.
pub(super) fn identity<'a>(
    v: &Values<'a>, aliases: &HashMap<ValueId, &'a Operand>, inst: &'a Inst,
) -> Option<&'a Operand> {
    let get = |x| resolve_alias(aliases, x);
    match (&inst.op, inst.args.as_slice()) {
        (Op::Select, [c, yes, no]) => {
            let bit = v.small(v.boolean(get(c)))?;
            Some(get(if bit == 0 { no } else { yes }))
        }
        (Op::Binary(Binary::And), [a, b]) if v.width(a) == Width::B1 => {
            let (a, b) = (get(a), get(b));
            if v.small(a) == Some(1) { Some(b) }
            else if v.small(b) == Some(1) { Some(a) }
            else { None }
        }
        (Op::Binary(Binary::Or), [a, b]) => v.zero_side(get(a), get(b)),
        _ => None,
    }
}

/// Walk a contiguous interval back through exact projections. Never cross an
/// insert boundary or substitute a sign bit for zero padding.
fn slice<'a>(
    v: &Values<'a>,
    mut base: &'a Operand,
    mut lo: u16,
    mut take: u16,
    out: Width,
) -> Option<Rewrite<'a>> {
    let mut changed = false;
    for _ in 0..32 {
        let Some(Def { inst, lane: 0, .. }) = v.def(base) else {
            break;
        };
        let end = lo.checked_add(take)?;
        match (&inst.op, inst.args.as_slice()) {
            (Op::ZExt(_) | Op::SExt(_), [x]) if end <= v.width(x).bits() => base = x,
            (Op::ZExt(_), [x]) => {
                let available = v.width(x).bits().saturating_sub(lo);
                if available == 0 {
                    return Some(Rewrite::Literal(Bits::from_u64(out, 0)));
                }
                take = available;
                base = x;
            }
            (Op::Extract { lo: start, .. }, [x]) => {
                lo = lo.checked_add(*start)?;
                base = x;
            }
            (Op::Trunc(_), [x]) => base = x,
            (Op::Concat, [_, low]) if end <= v.width(low).bits() => base = low,
            (Op::Concat, [high, low]) if lo >= v.width(low).bits() => {
                lo -= v.width(low).bits();
                base = high;
            }
            _ => break,
        }
        changed = true;
    }
    changed.then_some(Rewrite::Slice {
        base,
        lo,
        take,
        signed: false,
    })
}

fn projection<'a>(v: &Values<'a>, x: &Operand) -> Option<(&'a Operand, u16)> {
    let def = v.def(x)?;
    let [base] = def.inst.args.as_slice() else {
        return None;
    };
    if let Op::Extract { lo, .. } = def.inst.op {
        Some((base, lo))
    } else {
        matches!(def.inst.op, Op::Trunc(_)).then_some((base, 0))
    }
}

/// The low lane is bit zero of a packed mask. Insist on a complete,
/// contiguous walk of one capture (or the same two captures for pcmpeq).
fn packed<'a>(
    v: &Values<'a>,
    high: &'a Operand,
    low: &'a Operand,
    out: Width,
) -> Option<Rewrite<'a>> {
    let n = out.bits();
    if !matches!(n, 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512) {
        return None;
    }
    let mut first = low;
    while let Some(d) = v.def(first).filter(|d| d.inst.op == Op::Concat) {
        first = &d.inst.args[1];
    }
    let lane = v.width(first).bits();
    if !matches!(lane, 1 | 8 | 16 | 32 | 64 | 128) || n / lane < 2 {
        return None;
    }
    fn lanes<'a>(
        v: &Values<'a>,
        arg: &'a Operand,
        lane: u16,
        start: u16,
        check: &impl Fn(&'a Operand, u16) -> bool,
    ) -> bool {
        if v.width(arg).bits() == lane {
            return check(arg, start);
        }
        let Some(d) = v.def(arg).filter(|d| d.inst.op == Op::Concat) else {
            return false;
        };
        let [hi, lo] = d.inst.args.as_slice() else {
            return false;
        };
        lanes(v, lo, lane, start, check) && lanes(v, hi, lane, start + v.width(lo).bits(), check)
    }
    let all = |check: &dyn Fn(&'a Operand, u16) -> bool| {
        lanes(v, low, lane, 0, &check) && lanes(v, high, lane, v.width(low).bits(), &check)
    };
    if lane == 1 {
        let (base, pos) = projection(v, first)?;
        let step = pos.checked_add(1)?;
        if matches!(step, 8 | 16 | 32 | 64)
            && n.checked_mul(step)? == v.width(base).bits()
            && all(&|x, i| projection(v, x) == Some((base, (i + 1) * step - 1)))
        {
            return Some(Rewrite::HighBits(base, step));
        }
        return None;
    }
    if n < 64 {
        return None;
    }
    if all(&|x, _| x == first) {
        return Some(Rewrite::Broadcast(first));
    }
    let eq = |arg: &'a Operand| {
        let d = v.def(arg)?;
        let test = match (&d.inst.op, d.inst.args.as_slice()) {
            (Op::SExt(_), [test]) => test,
            (Op::Select, [test, yes, no])
                if v.bits(yes)? == &Bits::low_ones(v.width(arg), lane)
                    && v.small(no) == Some(0) =>
            {
                test
            }
            _ => return None,
        };
        binary(v, test, Binary::Eq)
    };
    let (a, b) = eq(first)?;
    let source = |x: &'a Operand| {
        let (base, offset) = projection(v, x)?;
        (offset == 0 && v.width(base) == out && v.width(x).bits() == lane).then_some(base)
    };
    let (left, right) = (source(a)?, source(b)?);
    if all(&|x, offset| {
        eq(x).is_some_and(|(a, b)| {
            v.width(a).bits() == lane
                && projection(v, a) == Some((left, offset))
                && projection(v, b) == Some((right, offset))
        })
    }) {
        Some(Rewrite::EqMask(left, right, lane))
    } else {
        None
    }
}

pub(super) fn exact<'a>(
    v: &Values<'a>,
    aliases: &HashMap<ValueId, &'a Operand>,
    inst: &'a Inst,
) -> Option<Rewrite<'a>> {
    let out = inst.results.first()?.width;
    let same = |base: &'a Operand| Rewrite::Slice {
        base,
        lo: 0,
        take: out.bits(),
        signed: false,
    };
    match (&inst.op, inst.args.as_slice()) {
        (Op::ZExt(_) | Op::SExt(_), [x]) => {
            let mut signed = matches!(inst.op, Op::SExt(_));
            let mut base = x;
            for _ in 0..32 {
                let Some(d) = v.def(base) else { break };
                if matches!(d.inst.op, Op::ZExt(_)) {
                    // A same-width zext does not clear the sign bit.
                    if v.width(&d.inst.args[0]) != v.width(base) {
                        signed = false;
                    }
                } else if !(signed && matches!(d.inst.op, Op::SExt(_))) {
                    break;
                }
                base = &d.inst.args[0];
            }
            (base != x).then_some(Rewrite::Slice {
                base,
                lo: 0,
                take: v.width(base).bits(),
                signed,
            })
        }
        (Op::Extract { lo: 0, width: Width::B1 }, [x]) if low_zeros(v, x, &mut 32) != 0 =>
            Some(Rewrite::Literal(Bits::from_u64(out, 0))),
        (Op::Extract { lo, .. }, [x]) => slice(v, x, *lo, out.bits(), out),
        (Op::Trunc(_), [x]) => slice(v, x, 0, out.bits(), out),
        (Op::Concat, [high, low]) => {
            if let Some((base, 0)) = projection(v, low)
                && v.width(base) == out
                && projection(v, high) == Some((base, v.width(low).bits()))
            {
                return Some(same(base));
            }
            packed(v, high, low, out)
        }
        (Op::Binary(Binary::Sub), [a, b]) => difference(v, a, b),
        (Op::Binary(Binary::And), [a, b]) if v.zero_side(a, b).is_some() => {
            Some(Rewrite::Literal(Bits::from_u64(out, 0)))
        }
        (Op::Binary(Binary::Or), [a, b]) => {
            // Status projection can replace an entire sticky OR with its
            // control capture. Its original operands may already be dead.
            let resolve = |x| resolve_alias(aliases, x);
            let (left, right) = (resolve(a), resolve(b));
            if left == right {
                return Some(same(left));
            }
            let lhs = binary(v, left, Binary::Or);
            let rhs = binary(v, right, Binary::Or);
            let contains = |(x, y), z| resolve(x) == z || resolve(y) == z;
            if lhs.is_some_and(|pair| contains(pair, right)) {
                return Some(same(left));
            }
            if rhs.is_some_and(|pair| contains(pair, left)) {
                return Some(same(right));
            }
            let pair = lhs?;
            let (p, q) = rhs?;
            let (p, q) = (resolve(p), resolve(q));
            let rest = if contains(pair, p) {
                q
            } else if contains(pair, q) {
                p
            } else {
                return None;
            };
            Some(if contains(pair, rest) {
                same(left)
            } else {
                Rewrite::Binary(Binary::Or, left, rest)
            })
        }
        _ => None,
    }
}

/// A unique incoming edge establishes equality for its dominated subtree,
/// never the sibling, a parallel arm, or a later join. Facts name SSA values,
/// not registers. A result computed there is constant wherever it is used.
pub(super) fn dominated_constants<'a>(plan: &mut PseudoPlan<'a>) {
    let mut zeros = HashMap::<ValueId, Vec<usize>>::new();
    for (n, pred) in plan.comparisons.iter().enumerate() {
        let Some(p) = pred else { continue };
        let Some(eq) = p.equality() else { continue };
        let Some(x) = plan.values.zero_side(p.lhs, p.rhs) else {
            continue;
        };
        let Some(id) = value(resolve_alias(&plan.aliases, x)) else {
            continue;
        };
        let arm = index(
            plan.body.blocks[n]
                .term
                .edges()
                .nth(usize::from(!eq))
                .expect("predicate arm")
                .block,
        );
        if arm != 0
            && arm != n
            && plan.cfg.pred[arm].as_slice() == [n]
            && plan.cfg.dominates(n, arm)
            && plan.body.blocks[n]
                .term
                .edges()
                .filter(|e| index(e.block) == arm)
                .count()
                == 1
        {
            zeros.entry(id).or_default().push(arm);
        }
    }
    if zeros.is_empty() {
        return;
    }
    let mut constants = HashMap::new();
    for (n, block) in plan.body.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            if plan.dead[n][i] || !inst.op.is_total_pure() || inst.results.len() != 1 {
                continue;
            }
            let out = inst.results[0];
            if out.width.bits() > 64 {
                continue;
            }
            let mut dependent = false;
            let mut get = |x: &'a Operand| {
                let x = resolve_alias(&plan.aliases, x);
                if let Some(k) = plan.values.small(x) {
                    return Some(k);
                }
                let id = value(x)?;
                dependent = true;
                if zeros
                    .get(&id)
                    .is_some_and(|arms| arms.iter().any(|&a| plan.cfg.dominates(a, n)))
                {
                    Some(0)
                } else {
                    constants.get(&id).copied()
                }
            };
            let Some(k) = eval(&plan.values, inst, &mut get) else {
                continue;
            };
            if dependent {
                let bits = Bits::from_u64(out.width, k);
                constants.insert(out.id, bits.low_u64());
                plan.rewrites
                    .insert(Site::Inst(BlockId(n as u32), i), Rewrite::Literal(bits));
            }
        }
    }
}

fn eval<'a>(
    v: &Values<'a>,
    i: &'a Inst,
    get: &mut impl FnMut(&'a Operand) -> Option<u64>,
) -> Option<u64> {
    let signed = |n: u64, x| {
        let shift = 64 - v.width(x).bits();
        ((n << shift) as i64) >> shift
    };
    match (&i.op, i.args.as_slice()) {
        (Op::Trunc(_) | Op::ZExt(_), [x]) => get(x),
        (Op::SExt(_), [x]) => Some(signed(get(x)?, x) as u64),
        (Op::Extract { lo, .. }, [x]) => get(x)?.checked_shr((*lo).into()),
        (Op::Unary(Unary::Not), [x]) => Some(!get(x)?),
        (Op::Unary(Unary::Neg), [x]) => Some(get(x)?.wrapping_neg()),
        (Op::Select, [c, x, y]) => {
            let yes = get(c)? != 0;
            get(if yes { x } else { y })
        }
        (Op::Binary(op), [a, b]) if v.width(a).bits() <= 64 => {
            let (x, y) = (get(a)?, get(b)?);
            Some(match op {
                Binary::Add => x.wrapping_add(y),
                Binary::Sub => x.wrapping_sub(y),
                Binary::Mul => x.wrapping_mul(y),
                Binary::And => x & y,
                Binary::Or => x | y,
                Binary::Xor => x ^ y,
                Binary::Eq => u64::from(x == y),
                Binary::Ne => u64::from(x != y),
                Binary::ULt => u64::from(x < y),
                Binary::ULe => u64::from(x <= y),
                Binary::SLt => u64::from(signed(x, a) < signed(y, b)),
                Binary::SLe => u64::from(signed(x, a) <= signed(y, b)),
                Binary::UDiv
                | Binary::SDiv
                | Binary::URem
                | Binary::SRem
                | Binary::Shl
                | Binary::LShr
                | Binary::AShr
                | Binary::Rol
                | Binary::Ror => return None,
            })
        }
        _ => None,
    }
}
