//! Local normal forms with no assumptions. Two cheap equivalences avoid
//! bit blasting a vector of re-associated partial sums: projection of wires
//! and re-association of additions modulo 2^w (w <= 64). Never distribute
//! multiplication, assume no overflow, or change the address width.
use super::*;

fn width(e: &Expr) -> u16 {
    if let Sort::Bv(w) = e.sort { w.get() } else { 0 }
}

/// `(sources, constant)` denotes the low `width(root)` bits of a sum. The
/// low bits of a wide sum do not depend on discarded high bits or carry out.
/// Expansion is bounded independently of DAG sharing. An unhandled operator
/// stays opaque, and is compared by exact original node identity.
/// Requires a well-sorted, child-first DAG. Returns `None` for non-words,
/// widths above 64 or expansion beyond 256 visits.
pub fn sum(nodes: &[Expr], root: ExprId) -> Option<(Vec<ExprId>, u64)> {
    let w = width(nodes.get(root.0 as usize)?);
    if !(1..=64).contains(&w) {
        return None;
    }
    let mut pending = vec![root];
    let mut words = vec![];
    let mut constant = 0u64;
    let mut fuel = 256usize;
    while let Some(x) = pending.pop() {
        fuel = fuel.checked_sub(1)?;
        let e = nodes.get(x.0 as usize)?;
        if width(e) < w {
            return None;
        }
        if e.op == Op::Add {
            let [a, b] = e.args.as_slice() else {
                return None;
            };
            pending.extend([*a, *b]);
        } else if e.op == Op::Sub
            && let [a, b] = e.args.as_slice()
            && let Op::Bits(k) = &nodes.get(b.0 as usize)?.op
        {
            let mut bytes = [0u8; 8];
            let n = k.little_endian().len().min(8);
            bytes[..n].copy_from_slice(&k.little_endian()[..n]);
            constant = constant.wrapping_sub(u64::from_le_bytes(bytes));
            pending.push(*a);
        } else if let Op::Bits(k) = &e.op {
            let mut bytes = [0u8; 8];
            let n = k.little_endian().len().min(8);
            bytes[..n].copy_from_slice(&k.little_endian()[..n]);
            constant = constant.wrapping_add(u64::from_le_bytes(bytes));
        } else if matches!(
            e.op,
            Op::Extract { low: 0, .. } | Op::ZeroExtend(_) | Op::SignExtend(_) | Op::Concat
        ) && let Some(&next) = e.args.last()
            && width(nodes.get(next.0 as usize)?) >= w
        {
            pending.push(next);
        } else if width(e) == w {
            words.push(x)
        } else {
            return None;
        }
    }
    words.sort_unstable();
    Some((words, constant & (u64::MAX >> (64 - w))))
}

/// Project a subword to its contiguous input runs, from least significant
/// to most significant. A fixed logical shift is wiring, including the zero
/// padding. Adjacent runs of one source are coalesced, not equated by value.
/// Requires a well-sorted, child-first DAG. Returns `None` if the projection
/// exceeds 4096 visits or traverses a word wider than 1024 bits.
pub fn wiring(nodes: &[Expr], root: ExprId) -> Option<Vec<(Option<ExprId>, u16, u16)>> {
    let w = width(nodes.get(root.0 as usize)?);
    if w == 0 || w > 1024 {
        return None;
    }
    let mut result: Vec<(Option<ExprId>, u16, u16)> = vec![];
    let mut todo = vec![(Some(root), 0u16, w)];
    let mut fuel = 4096usize;
    while let Some((mut source, mut low, len)) = todo.pop() {
        fuel = fuel.checked_sub(1)?;
        if let Some(x) = source {
            let e = nodes.get(x.0 as usize)?;
            if width(e) > 1024 || low.checked_add(len)? > width(e) {
                return None;
            }
            if let Op::Extract { low: start, .. } = e.op {
                todo.push((Some(*e.args.first()?), low.checked_add(start)?, len));
                continue;
            }
            if matches!(e.op, Op::Concat | Op::ZeroExtend(_)) {
                let a = *e.args.last()?;
                let n = width(nodes.get(a.0 as usize)?);
                let below = n.saturating_sub(low).min(len);
                if below < len {
                    let high = if e.op == Op::Concat {
                        Some(*e.args.first()?)
                    } else {
                        None
                    };
                    todo.push((high, low.saturating_sub(n), len - below));
                }
                if below != 0 {
                    todo.push((Some(a), low, below));
                }
                continue;
            }
            if matches!(e.op, Op::Lshr | Op::Shl)
                && let [a, b] = e.args.as_slice()
                && let Op::Bits(k) = &nodes.get(b.0 as usize)?.op
            {
                let bytes = k.little_endian();
                let n = if bytes.iter().skip(2).any(|&v| v != 0) {
                    u16::MAX
                } else {
                    u16::from_le_bytes([bytes[0], bytes.get(1).copied().unwrap_or(0)])
                };
                let (pad, offset) = if e.op == Op::Shl {
                    (n.saturating_sub(low).min(len), low.saturating_sub(n))
                } else {
                    (
                        len.saturating_sub(width(e).saturating_sub(low.saturating_add(n))),
                        low.saturating_add(n),
                    )
                };
                if e.op == Op::Lshr && pad != 0 {
                    todo.push((None, 0, pad));
                }
                if pad < len {
                    todo.push((Some(*a), offset, len - pad));
                }
                if e.op == Op::Shl && pad != 0 {
                    todo.push((None, 0, pad));
                }
                continue;
            }
            if let Op::Bits(k) = &e.op
                && k.little_endian().iter().all(|v| *v == 0)
            {
                source = None;
                low = 0;
            }
        }
        if let Some((s, lo, n)) = result.last_mut()
            && *s == source
            && (source.is_none() || lo.checked_add(*n) == Some(low))
        {
            *n = n.checked_add(len)?;
        } else {
            result.push((source, if source.is_none() { 0 } else { low }, len));
        }
    }
    Some(result)
}
