use ir_core::ast::{Binary, Binding, Inst, Op, Operand, ValueId};

use super::{AbsVal, analysis::is_top, branches::singleton};

/// An ordering or equality between equally sized SSA bitvectors.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Relation {
    Ult,
    Ule,
    Slt,
    Sle,
    Eq,
    Ne,
}

impl Relation {
    const fn mask(self) -> u8 {
        1 << (self as u8)
    }
}

const ULT: u8 = Relation::Ult.mask();
const ULE: u8 = Relation::Ule.mask();
const SLT: u8 = Relation::Slt.mask();
const SLE: u8 = Relation::Sle.mask();
const EQ: u8 = Relation::Eq.mask();
const NE: u8 = Relation::Ne.mask();
// A unit edge means rhs = lhs + 1 in the indicated non-wrapping ordering.
const USTEP: u8 = ULT << 6;
const SSTEP: u8 = SLT << 5;
const STEPS: u8 = USTEP | SSTEP;
const WEAK: u8 = ULE | SLE;
const STRICT: u8 = ULT | SLT;
const REFLEXIVE: u8 = WEAK | EQ;
const MAX_IDS: usize = 32;
const MAX_PAIRS: usize = MAX_IDS * (MAX_IDS - 1);
const MAX_WORK: usize = 2_000_000;
// Literal guards augment the sparse order; they must not consume the work
// reserved for projecting existing relations or for closing arithmetic edges.
const MAX_PHI_WORK: usize = 250_000;
const MAX_PHI_PROBES: usize = 64;
const MAX_PHI_IDS: usize = MAX_IDS / 2;

pub(super) type Comparison = (ValueId, ValueId, Relation);

/// Classify the producer, not its result width: any bitwise operation on
/// `bv1` also makes a perfectly valid branch condition.
pub(super) fn comparison(op: Binary) -> Option<Relation> {
    Some(match op {
        Binary::ULt => Relation::Ult,
        Binary::ULe => Relation::Ule,
        Binary::SLt => Relation::Slt,
        Binary::SLe => Relation::Sle,
        Binary::Eq => Relation::Eq,
        Binary::Ne => Relation::Ne,
        Binary::Add | Binary::Sub | Binary::Mul | Binary::UDiv | Binary::SDiv
        | Binary::URem | Binary::SRem | Binary::And | Binary::Or | Binary::Xor
        | Binary::Shl | Binary::LShr | Binary::AShr | Binary::Rol | Binary::Ror => return None,
    })
}

pub(super) fn negate<T>((lhs, rhs, rel): (T, T, Relation)) -> (T, T, Relation) {
    match rel {
        Relation::Ult => (rhs, lhs, Relation::Ule),
        Relation::Ule => (rhs, lhs, Relation::Ult),
        Relation::Slt => (rhs, lhs, Relation::Sle),
        Relation::Sle => (rhs, lhs, Relation::Slt),
        Relation::Eq => (lhs, rhs, Relation::Ne),
        Relation::Ne => (lhs, rhs, Relation::Eq),
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct Relations(Vec<((ValueId, ValueId), u8)>);

pub(super) struct Phi<'a> {
    pub(super) args: &'a [Operand],
    pub(super) params: &'a [Binding],
    pub(super) guarded: [Option<ValueId>; 4],
}

pub(super) struct Work {
    remaining: usize,
    phi_remaining: usize,
    aliases: Vec<(ValueId, ValueId)>,
}

impl Default for Work {
    fn default() -> Self {
        Self {
            remaining: MAX_WORK,
            phi_remaining: MAX_PHI_WORK,
            aliases: Vec::new(),
        }
    }
}

impl Work {
    pub(super) fn exhausted(&self) -> bool {
        self.remaining == 0
    }

    pub(super) fn spend(&mut self, work: usize) -> bool {
        spend(&mut self.remaining, work)
    }
}

fn spend(remaining: &mut usize, work: usize) -> bool {
    *remaining = remaining.saturating_sub(work);
    *remaining != 0
}

impl Relations {
    fn mask(&self, lhs: ValueId, rhs: ValueId) -> u8 {
        if lhs == rhs {
            return REFLEXIVE;
        }
        self.0
            .binary_search_by_key(&(lhs, rhs), |&(pair, _)| pair)
            .map_or(0, |i| self.0[i].1)
    }

    pub(super) fn contains(&self, (lhs, rhs, rel): Comparison) -> bool {
        self.mask(lhs, rhs) & rel.mask() != 0
    }

    pub(super) fn differs_from(&self, id: ValueId, known: impl Fn(ValueId) -> bool) -> bool {
        let start = self.0.partition_point(|&((lhs, _), _)| lhs < id);
        self.0[start..].iter().take_while(|&((lhs, _), _)| *lhs == id)
            .any(|&((_, rhs), mask)| mask & NE != 0 && known(rhs))
    }

    pub(super) fn assert(&mut self, fact @ (lhs, rhs, rel): Comparison) -> Option<bool> {
        if self.contains(fact) {
            return Some(false);
        }
        self.insert(lhs, rhs, rel.mask()).then_some(true)
    }

    fn insert(&mut self, lhs: ValueId, rhs: ValueId, mask: u8) -> bool {
        if lhs == rhs {
            return mask & !REFLEXIVE == 0;
        }
        let pair = (lhs, rhs);
        match self.0.binary_search_by_key(&pair, |&(key, _)| key) {
            Ok(i) => self.0[i].1 |= mask,
            Err(i) if self.0.len() < MAX_PAIRS => self.0.insert(i, (pair, mask)),
            Err(_) => return false,
        }
        true
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn clear(&mut self) -> bool {
        let changed = !self.is_empty();
        self.0.clear();
        changed
    }

    /// Every predecessor must guarantee a fact. The closure stores weaker
    /// implications too, so strict and non-strict edges can agree on the latter.
    pub(super) fn join(&mut self, other: &Self, work: &mut Work) -> bool {
        if !work.spend(self.0.len()) {
            return self.clear();
        }
        let mut next = other.0.as_slice();
        let mut changed = false;
        self.0.retain_mut(|(pair, mask)| {
            while next.first().is_some_and(|(key, _)| *key < *pair) {
                next = &next[1..];
            }
            let known = next.first().filter(|(key, _)| *key == *pair).map_or(0, |p| p.1);
            let before = *mask;
            *mask &= known;
            changed |= *mask != before;
            *mask != 0
        });
        changed
    }

    pub(super) fn meet(&mut self, old: &Self, work: &mut Work) {
        if self.0 == old.0 {
            return;
        }
        if self.is_empty() {
            if work.spend(old.0.len()) {
                self.0.clone_from(&old.0);
            }
        } else if !old.is_empty() {
            if !work.spend(old.0.len())
                || !old.0.iter().all(|&((a, b), mask)| self.insert(a, b, mask))
            {
                self.clear();
                return;
            }
            self.close(work);
        }
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = Comparison> + '_ {
        self.0.iter().flat_map(move |&((a, b), mask)| {
            [Relation::Ult, Relation::Slt, Relation::Ule, Relation::Sle, Relation::Eq, Relation::Ne]
                .into_iter()
                .filter(move |&rel| {
                    if mask & EQ != 0 {
                        rel == Relation::Eq && a < b
                    } else if rel == Relation::Ne {
                        a < b && mask & NE != 0 && (mask | self.mask(b, a)) & STRICT == 0
                    } else {
                        Self::has_order(mask, rel)
                    }
                })
                .map(move |rel| (a, b, rel))
        })
    }

    fn has_order(mask: u8, rel: Relation) -> bool {
        mask & (WEAK | STRICT) & rel.mask() != 0
            && !(rel == Relation::Ule && mask & ULT != 0)
            && !(rel == Relation::Sle && mask & SLT != 0)
    }

    pub(super) fn upper_bounds(&self, id: ValueId) -> impl Iterator<Item = (Relation, ValueId)> + '_ {
        let start = self.0.partition_point(|&((lhs, _), _)| lhs < id);
        let row = &self.0[start..];
        [Relation::Ult, Relation::Slt, Relation::Ule, Relation::Sle]
            .into_iter()
            .flat_map(move |rel| {
                row.iter()
                    .take_while(move |&((lhs, _), _)| *lhs == id)
                    .filter_map(move |&((_, rhs), mask)| {
                        Self::has_order(mask, rel).then_some((rel, rhs))
                    })
            })
    }

    /// Add the exact, signedness-specific effect of a positive offset. Bounds
    /// must rule out overflow in that ordering, not merely in the other one.
    pub(super) fn arithmetic(&mut self, inst: &Inst, args: &[AbsVal]) -> Option<bool> {
        let Op::Binary(op @ (Binary::Add | Binary::Sub)) = inst.op else {
            return Some(false);
        };
        let operands = inst.args.as_slice();
        let subtract = op == Binary::Sub;
        let mut added = false;
        for (base, offset) in [(0, 1), (1, 0)] {
            if subtract && base == 1 {
                break;
            }
            let (Operand::Value(id), Some(c)) = (&operands[base], singleton(args[offset])) else {
                continue;
            };
            if c == 0 {
                continue;
            }
            let value = args[base];
            let bits = value.width().bits();
            let max = u64::MAX >> (64 - bits);
            let smax = i64::MAX >> (64 - bits);
            let smin = i64::MIN >> (64 - bits);
            let (lo, hi) = value.unsigned().expect("equal widths, no wider than 64");
            let (slo, shi) = value.signed().expect("equal widths, no wider than 64");
            let unsigned = if subtract { lo >= c } else { hi <= max - c };
            let signed = c <= smax as u64 && {
                let c = c as i64;
                if subtract { slo >= smin + c } else { shi <= smax - c }
            };
            let (u, s) = if c == 1 { (USTEP, SSTEP) } else { (ULT, SLT) };
            let mask = (if unsigned { u } else { 0 }) | (if signed { s } else { 0 });
            let result = inst.results[0].id;
            let (a, b) = if subtract { (result, *id) } else { (*id, result) };
            if mask != 0 {
                if !self.insert(a, b, mask) {
                    return None;
                }
                added = true;
            }
        }
        Some(added)
    }

    /// Apply an edge assertion before projecting away non-dominating IDs, then
    /// bind all destination parameters to their old source values in parallel.
    pub(super) fn on_edge(
        &self,
        fact: Option<Comparison>,
        phi: Phi<'_>,
        live_in: impl Fn(ValueId) -> bool,
        refined_value: impl Fn(&Operand) -> AbsVal,
        work: &mut Work,
    ) -> Self {
        let Phi { args, params, .. } = phi;
        if self.is_empty() && args.is_empty() && fact.is_none() {
            return Self::default();
        }
        let alias_work = args.len().saturating_mul(1 + args.len().max(1).ilog2() as usize);
        if !work.spend(1usize.saturating_add(alias_work).saturating_add(self.0.len())) {
            return Self::default();
        }
        let refined = if let Some((a, b, rel)) = fact.filter(|&fact| !self.contains(fact)) {
            let mut refined = self.clone();
            if !refined.insert(a, b, rel.mask()) || !refined.close(work) {
                return Self::default();
            }
            Some(refined)
        } else {
            None
        };
        if args.is_empty() {
            let visible = |&((lhs, rhs), _): &((ValueId, ValueId), u8)| live_in(lhs) && live_in(rhs);
            return if let Some(mut refined) = refined {
                refined.0.retain(visible);
                refined
            } else {
                Self(self.0.iter().copied().filter(visible).collect())
            };
        }
        let source = refined.as_ref().unwrap_or(self);
        let aliases = &mut work.aliases;
        aliases.clear();
        aliases.extend(args.iter().zip(params).filter_map(|(arg, param)| match arg {
            Operand::Value(id) => Some((*id, param.id)),
            Operand::Imm(_) => None,
        }));
        aliases.sort_unstable();
        let mut remaining = work.remaining;
        let mut result = Self::default();
        let mut insert = |a, b, mask| {
            remaining = remaining.saturating_sub(1);
            remaining != 0 && result.insert(a, b, mask)
        };
        for &(src, dest) in aliases.iter() {
            for id in aliases_for(aliases, src, &live_in) {
                if !insert(dest, id, REFLEXIVE) || !insert(id, dest, REFLEXIVE) {
                    work.remaining = remaining;
                    return Self::default();
                }
            }
        }
        for &((lhs, rhs), mask) in &source.0 {
            for a in aliases_for(aliases, lhs, &live_in) {
                for b in aliases_for(aliases, rhs, &live_in) {
                    if !insert(a, b, mask) {
                        work.remaining = remaining;
                        return Self::default();
                    }
                }
            }
        }
        work.remaining = remaining;
        if aliases.len() != args.len() {
            result.add_phi_bounds(phi, live_in, refined_value, &mut work.phi_remaining);
        }
        result
    }

    fn add_phi_bounds(
        &mut self,
        Phi { args, params, guarded }: Phi<'_>,
        live_in: impl Fn(ValueId) -> bool,
        refined_value: impl Fn(&Operand) -> AbsVal,
        remaining: &mut usize,
    ) {
        if args.len() > MAX_IDS || !spend(remaining, self.0.len() + args.len()) {
            return;
        }
        let mut ids = [ValueId(0); MAX_IDS];
        let Some(mut n) = self.collect_ids(&mut ids) else { return };
        // Index in destination parameter order, but always read from the
        // guard-refined *source* state, even on a self edge.
        let mut indices = [0; MAX_IDS];
        let mut front = 0;
        let mut back = args.len();
        for (i, arg) in args.iter().enumerate() {
            if matches!(arg, Operand::Imm(_)) {
                indices[front] = i;
                front += 1;
            } else {
                back -= 1;
                indices[back] = i;
            }
        }
        let (literals, values) = indices[..args.len()].split_at(front);
        let guarded = guarded.map(|id| {
            let id = id.filter(|&id| live_in(id))?;
            Some((id, refined_value(&Operand::Value(id))))
        });
        let guarded_pairs = literals.iter().flat_map(|&i| {
            guarded.iter().flatten().map(move |&(id, value)| (i, id, value))
        });
        let refined_value = &refined_value;
        let param_pair = |i, j: usize| (i, params[j].id, refined_value(&args[j]));
        let variable_pairs = literals.iter().flat_map(|&i| {
            values.iter().rev().map(move |&j| param_pair(i, j))
        });
        let literal_pairs = literals.iter().enumerate().flat_map(|(p, &i)| {
            literals[p + 1..].iter().map(move |&j| param_pair(i, j))
        });
        let mut candidate = None;
        let probes = MAX_PHI_PROBES.min(remaining.saturating_sub(1));
        for (i, b, rhs) in guarded_pairs.chain(variable_pairs).chain(literal_pairs).take(probes) {
            *remaining -= 1;
            let a = params[i].id;
            // In particular, do not add `0 ≤ x` for every unconstrained
            // register carried on an edge.
            if a == b || is_top(rhs) {
                continue;
            }
            let (ab, ba) = separated(refined_value(&args[i]), rhs);
            let known = candidate.as_ref().unwrap_or(self);
            if ab & !known.mask(a, b) == 0 && ba & !known.mask(b, a) == 0 {
                continue;
            }
            let new_ids = [a, b].into_iter().filter(|id| ids[..n].binary_search(id).is_err()).count();
            if new_ids != 0 && n + new_ids > MAX_PHI_IDS {
                continue;
            }
            remember_id(&mut ids, &mut n, a);
            remember_id(&mut ids, &mut n, b);
            let candidate = candidate.get_or_insert_with(|| self.clone());
            if (ab != 0 && !candidate.insert(a, b, ab)) || (ba != 0 && !candidate.insert(b, a, ba)) {
                return;
            }
        }
        // A failed optional closure is Top for the synthesized facts only;
        // preserve the already-transferred guard, aliases, and arithmetic.
        if let Some(mut candidate) = candidate
            && candidate.close_with(remaining)
        {
            *self = candidate;
        }
    }

    fn collect_ids(&self, ids: &mut [ValueId; MAX_IDS]) -> Option<usize> {
        let mut n = 0;
        for &((a, b), _) in &self.0 {
            if !remember_id(ids, &mut n, a) || !remember_id(ids, &mut n, b) {
                return None;
            }
        }
        Some(n)
    }

    /// Saturate two separate orders with shared equality and disequality.
    /// A sparse sorted representation keeps environments small; dense closure
    /// is bounded independently of the size of the function.
    pub(super) fn close(&mut self, work: &mut Work) -> bool {
        self.close_with(&mut work.remaining)
    }

    fn close_with(&mut self, remaining: &mut usize) -> bool {
        if self.is_empty() {
            return true;
        }
        if !spend(remaining, self.0.len()) {
            self.clear();
            return false;
        }
        let mut ids = [ValueId(0); MAX_IDS];
        let Some(n) = self.collect_ids(&mut ids) else {
            self.clear();
            return false;
        };
        let ids = &ids[..n];
        let mut matrix = [[0u8; MAX_IDS]; MAX_IDS];
        for (i, row) in matrix.iter_mut().take(n).enumerate() {
            row[i] = REFLEXIVE;
        }
        for &((a, b), mask) in &self.0 {
            let i = ids.binary_search(&a).expect("collected lhs");
            let j = ids.binary_search(&b).expect("collected rhs");
            matrix[i][j] = mask;
        }
        loop {
            if !spend(remaining, n * n) {
                self.clear();
                return false;
            }
            let mut changed = false;
            for i in 0..n {
                if matrix[i][i] & (STRICT | NE | STEPS) != 0 {
                    self.clear();
                    return false;
                }
                for j in i + 1..n {
                    let (a, b) = (matrix[i][j], matrix[j][i]);
                    let (a, b) = (a | step_order(a), b | step_order(b));
                    let equal = (a | b) & EQ != 0 || a & b & WEAK != 0;
                    let different = (a | b) & (STRICT | NE) != 0;
                    if equal && different {
                        self.clear();
                        return false;
                    }
                    let common = if equal { REFLEXIVE } else if different { NE } else { 0 };
                    let normalize = |mask: u8| {
                        let strict = if different { (mask & WEAK) >> 1 } else { 0 };
                        mask | common | ((mask & STRICT) << 1) | strict
                    };
                    let (ab, ba) = (normalize(a), normalize(b));
                    changed |= ab != matrix[i][j] || ba != matrix[j][i];
                    matrix[i][j] = ab;
                    matrix[j][i] = ba;
                }
            }
            for k in 0..n {
                for i in 0..n {
                    let left = matrix[i][k];
                    let left_step = step_order(matrix[k][i]);
                    if i == k || (left == 0 && left_step == 0) {
                        continue;
                    }
                    if !spend(remaining, n) {
                        self.clear();
                        return false;
                    }
                    for j in 0..n {
                        if j == k {
                            continue;
                        }
                        let right = matrix[k][j];
                        let both = left & right & REFLEXIVE;
                        let strict = ((both & WEAK) >> 1) & (left | right);
                        let ne = if (left & EQ != 0 && right & NE != 0)
                            || (left & NE != 0 && right & EQ != 0)
                        {
                            NE
                        } else {
                            0
                        };
                        let units = ((if left & EQ != 0 { right } else { 0 })
                            | (if right & EQ != 0 { left } else { 0 })) & STEPS;
                        // k + 1 = i and k < j implies i <= j. Dually,
                        // j + 1 = k and i < k implies i <= j.
                        let adjacent =
                            ((left_step & right) | (left & step_order(matrix[j][k]))) << 1;
                        let prev = matrix[i][j];
                        matrix[i][j] |= both | strict | ne | units | adjacent;
                        changed |= matrix[i][j] != prev;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        self.0.clear();
        for (i, &lhs) in ids.iter().enumerate() {
            for (j, &rhs) in ids.iter().enumerate() {
                let mask = matrix[i][j];
                if i != j && mask != 0 {
                    self.0.push(((lhs, rhs), mask));
                }
            }
        }
        true
    }
}

fn remember_id(ids: &mut [ValueId; MAX_IDS], n: &mut usize, id: ValueId) -> bool {
    if let Err(i) = ids[..*n].binary_search(&id) {
        if *n == MAX_IDS {
            return false;
        }
        ids.copy_within(i..*n, i + 1);
        ids[i] = id;
        *n += 1;
    }
    true
}

fn separated(lhs: AbsVal, rhs: AbsVal) -> (u8, u8) {
    fn order<T: Ord>(x: T, y: T, strict: u8, weak: u8) -> u8 {
        match x.cmp(&y) {
            std::cmp::Ordering::Less => strict | weak,
            std::cmp::Ordering::Equal => weak,
            std::cmp::Ordering::Greater => 0,
        }
    }
    if lhs.width() != rhs.width() {
        return (0, 0);
    }
    let (Some((a, b)), Some((c, d))) = (lhs.unsigned(), rhs.unsigned()) else { return (0, 0) };
    let (Some((sa, sb)), Some((sc, sd))) = (lhs.signed(), rhs.signed()) else { return (0, 0) };
    (order(b, c, ULT, ULE) | order(sb, sc, SLT, SLE), order(d, a, ULT, ULE) | order(sd, sa, SLT, SLE))
}

fn step_order(mask: u8) -> u8 {
    ((mask & USTEP) >> 6) | ((mask & SSTEP) >> 5)
}

fn aliases_for<'a>(
    aliases: &'a [(ValueId, ValueId)],
    id: ValueId,
    live_in: &impl Fn(ValueId) -> bool,
) -> impl Iterator<Item = ValueId> + 'a {
    let start = aliases.partition_point(|&(src, _)| src < id);
    live_in(id).then_some(id).into_iter().chain(
        aliases[start..]
            .iter()
            .take_while(move |&&(src, _)| src == id)
            .map(|&(_, dst)| dst),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausted_closure_discards_the_candidate_facts() {
        let mut work = Work {
            remaining: 3,
            ..Work::default()
        };
        let mut relations = Relations::default();
        assert!(relations.insert(ValueId(0), ValueId(1), USTEP));
        assert!(!relations.close(&mut work));
        assert!(work.exhausted());
        assert!(relations.is_empty());
    }

    #[test]
    fn edge_projection_uses_source_names_before_rebinding() {
        let [a, b, stale] = [ValueId(0), ValueId(1), ValueId(2)];
        let mut work = Work::default();
        let mut relations = Relations::default();
        assert!(relations.insert(a, b, USTEP));
        assert!(relations.insert(b, stale, ULT));
        assert!(relations.close(&mut work));
        let renaming = relations.on_edge(
            None,
            Phi {
                args: &[Operand::Value(b), Operand::Value(a)],
                params: &[
                    Binding { id: a, width: ir_core::ast::Width::B8 },
                    Binding { id: b, width: ir_core::ast::Width::B8 },
                ],
                guarded: [None; 4],
            },
            |_| false,
            |_| unreachable!("no immediate operands"),
            &mut work,
        );
        assert!(renaming.contains((b, a, Relation::Ult)));
        assert!(!renaming.contains((a, b, Relation::Ult)));
        assert_eq!(renaming.iter().collect::<Vec<_>>(), vec![(b, a, Relation::Ult)]);
    }

    #[test]
    fn exhausted_phi_closure_keeps_projected_relations() {
        use ir_core::ast::{Bits, Width};

        let [a, b, literal, bound] = [ValueId(0), ValueId(1), ValueId(2), ValueId(3)];
        let mut work = Work { phi_remaining: 12, ..Work::default() };
        let projected = Relations::default().on_edge(
            Some((a, b, Relation::Ult)),
            Phi {
                args: &[Operand::Imm(Bits::from_u64(Width::B8, 0)), Operand::Value(b)],
                params: &[Binding { id: literal, width: Width::B8 }, Binding { id: bound, width: Width::B8 }],
                guarded: [None; 4],
            },
            |_| true,
            |arg| AbsVal::constant(Width::B8, u64::from(matches!(arg, Operand::Value(_)))),
            &mut work,
        );
        assert_eq!(work.phi_remaining, 0);
        assert!(!work.exhausted());
        assert!(projected.contains((a, bound, Relation::Ult)));
        assert!(!projected.contains((literal, bound, Relation::Ult)));
    }
}
