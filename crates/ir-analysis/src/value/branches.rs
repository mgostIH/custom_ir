//! Branch tests and propagation of facts along CFG edges.

use super::analysis::{Env, Site, State, ValueAnalysis};
use super::relations::{self, Comparison};
use super::{AbsVal, Relation, transfer_into};
use ir_core::ast::{Binary, Edge, Function, Inst, Op, Operand, Term, ValueId, Width};

/// Edge facts: the tested condition, both compared operands, a widened flag
/// test, then the facts [`ValueAnalysis::derive`] infers from them.
pub(super) type Refinements = [Option<(ValueId, AbsVal)>; FACT_SLOTS];
const FACT_SLOTS: usize = 16;
pub(super) const NO_FACTS: Refinements = [None; FACT_SLOTS];
/// Recomputed definitions per edge, for its facts' users and for its arguments.
const DERIVE_STEPS: usize = 32;
/// Definitions recomputed below an edge argument.
const PULL_DEPTH: usize = 6;
/// A projection's source operand, the known-zero and known-one bits the
/// projected value fixes in it, and the unsigned bounds it gives it.
type Projection<'a> = (&'a Operand, u64, u64, Option<(u64, u64)>);

#[derive(Default)]
pub(super) struct Guard {
    pub(super) values: Refinements,
    pub(super) relation: Option<Comparison>,
    pub(super) tested: [Option<ValueId>; 4],
}

/// Record `value` for `id` on an edge, replacing an earlier fact for it. A
/// fact with no free slot left is dropped, which only loses precision.
fn set_fact(facts: &mut Refinements, id: ValueId, value: AbsVal) {
    if let Some(slot) = facts.iter_mut().flatten().find(|(key, _)| *key == id) {
        slot.1 = value;
    } else if let Some(slot) = facts.iter_mut().find(|slot| slot.is_none()) {
        *slot = Some((id, value));
    }
}

/// Bits `0..width` set (all for a width of 64 bits or more).
fn width_mask(width: Width) -> u64 {
    match width.bits() {
        64.. => u64::MAX,
        bits => (1 << bits) - 1,
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Arm { pub(super) feasible: bool, strict: bool, work: usize }

#[derive(Debug)]
pub(super) struct LocalGuard {
    from: usize,
    successor: usize,
    index: ValueId,
    upper: u64,
}

impl ValueAnalysis {
    /// An exact machine-flag idiom: `eq/ne (zext bv1), 0/1`.
    fn widened_test<'a>(
        &self,
        f: &'a Function,
        test: &'a Inst,
        truth: bool,
    ) -> Option<(&'a Operand, &'a Operand, bool)> {
        let Op::Binary(op @ (Binary::Eq | Binary::Ne)) = test.op else {
            return None;
        };
        let (widened, bits) = match test.args.as_slice() {
            [widened @ Operand::Value(_), Operand::Imm(bits)]
            | [Operand::Imm(bits), widened @ Operand::Value(_)] => (widened, bits),
            _ => return None,
        };
        let literal = bits.low_u64();
        if literal > 1 || bits.as_biguint().is_some_and(|wide| wide.bits() > 1) {
            return None;
        }
        let ext = self.instruction(f, widened)?;
        let [flag @ Operand::Value(id)] = ext.args.as_slice() else {
            return None;
        };
        if !matches!(ext.op, Op::ZExt(_)) || self.definitions[id].0 != Width::B1 {
            return None;
        }
        let equal = (op == Binary::Eq) == truth;
        Some((widened, flag, equal == (literal == 1)))
    }

    /// What the branch out of `from` establishes on the edge where `cond`
    /// is `truth` (passing `args`), and what follows from it; `None` if the
    /// edge is infeasible.
    fn branch(&self, f: &Function, from: usize, env: &State, cond: &Operand, truth: bool, args: &[Operand]) -> Option<Guard> {
        let mut guard = self.tested(f, env, cond, truth)?;
        if guard.values.iter().any(Option::is_some) {
            self.derive(f, from, &env.values, &mut guard.values, args, || true)?;
        }
        Some(guard)
    }

    /// Upper bound actually tightened by a local branch on every path to
    /// this use. A mask, input range or incidental branch is not a guard.
    pub fn local_guard_upper(&self, use_block: ir_core::ast::BlockId, mut index: ValueId) -> Option<u64> {
        let at = use_block.0 as usize;
        self.dominance.get(at)?;
        // Extension preserves the unsigned value; truncation can only decrease it.
        while let Some(&source) = self.casts.get(&index) { index = source; }
        self.guards.iter().filter(|guard| guard.index == index && guard.from != at
            && self.dominates(guard.from, at) && self.dominates(guard.successor, at))
            .map(|guard| guard.upper).min()
    }

    pub(super) fn bind_edges(&mut self, f: &Function, cfg: ir_core::verified::VerifiedCfg<'_>,
        budget: &mut super::driver::Budget,
    ) -> Result<(), super::ValueError> {
        self.edges.reserve(f.blocks.len());
        for (from, block) in f.blocks.iter().enumerate() {
            let mut row = [Arm::default(); 2];
            for (index, edge) in block.term.edges().enumerate() {
                // Debit each arm and its arguments before traversing any use list.
                budget.spend(1 + edge.args.len())?;
                let arm = &mut row[index];
                arm.work = edge.args.len();
                if self.ended[from] { continue; }
                let Some(env) = &self.exits[from] else { continue };
                let Term::BranchIf { cond, .. } = &block.term else { arm.feasible = true; continue };
                let Some(mut guard) = self.tested(f, env, cond, index == 0) else { continue };
                arm.strict = true;
                let mut charged = Ok(());
                arm.feasible = !guard.values.iter().any(Option::is_some)
                    || self.derive(f, from, &env.values, &mut guard.values, &edge.args, || {
                        charged = budget.spend(1);
                        arm.work += 1;
                        charged.is_ok()
                    }).is_some();
                charged?;
                // A successor with another incoming edge does not establish a guard,
                // even if the successor itself dominates a later use.
                if !arm.feasible || edge.block.0 == 0 || !cfg.has_single_predecessor(edge.block) { continue; }
                for &(id, value) in guard.values.iter().flatten() {
                    let Some((_, upper)) = value.unsigned() else { continue };
                    let Some((_, prior)) = self.operand(ir_core::ast::BlockId(from as u32), &Operand::Value(id))
                        .and_then(AbsVal::unsigned) else { continue };
                    if upper < prior {
                        self.guards.push(LocalGuard { from, successor: edge.block.0 as usize, index: id, upper });
                    }
                }
            }
            self.edges.push(row);
        }
        Ok(())
    }

    /// Charge the same argument and use-list visits as the original query.
    pub(crate) fn reachable_edge_metered(
        &self, from: ir_core::ast::BlockId, index: usize, steps: &mut usize,
    ) -> Option<bool> {
        let arm = self.edges.get(from.0 as usize)?.get(index)?;
        *steps = steps.checked_sub(arm.work)?;
        (!arm.strict || *steps != 0).then_some(arm.feasible)
    }

    /// Facts implied by an edge's tested facts. A masked, extended or
    /// truncated operand's known bits and bounds go back to its source; the
    /// total pure definitions available where `from` ends (in a block that
    /// dominates it) are recomputed from refined operands; and each edge
    /// argument computed before the branch (a `cmov`) is recomputed from its
    /// operands, a few definitions deep. Each fact is a sound value on the
    /// edge, so an empty intersection with the source state proves the edge
    /// infeasible: `None`. Facts are visited once in order; a later
    /// tightening of a visited one is kept but not propagated again.
    fn derive(&self, f: &Function, from: usize, env: &Env, facts: &mut Refinements, edge: &[Operand],
        mut visit: impl FnMut() -> bool,
    ) -> Option<()> {
        let current = |facts: &Refinements, arg: &Operand| self.refined(env, arg, facts);
        // Tested facts can leave holes; new facts fill the first free slot, after every visited one.
        facts.sort_unstable_by_key(Option::is_none);
        // Slots are few: the sources of tested operands first, then the edge's
        // own arguments, then whatever else the users of those facts compute.
        let mut next = 0;
        while next < FACT_SLOTS {
            let Some((id, value)) = facts[next] else { break };
            next += 1;
            if let Some(inst) = self.instruction(f, &Operand::Value(id))
                && let Some((source, zero, one, bounds)) = self.projected(inst, value, |arg| singleton(current(facts, arg)))
            {
                let prior = current(facts, source);
                let mut refined = prior.restrict_known_bits(zero, one)?;
                if let Some((low, high)) = bounds {
                    refined = refined.restrict_unsigned(low, high)?;
                }
                if refined != prior && let Operand::Value(source) = source {
                    set_fact(facts, *source, refined);
                }
            }
        }
        let mut steps = DERIVE_STEPS;
        let mut results = Vec::new();
        for arg in edge {
            if let Operand::Value(id) = arg
                && overridden(*id, facts).is_none()
            {
                let prior = current(facts, arg);
                let pulled = self.pulled(f, from, env, facts, arg, PULL_DEPTH, &mut steps, &mut results)?;
                if pulled != prior {
                    set_fact(facts, *id, pulled);
                }
            }
        }
        let mut steps = DERIVE_STEPS;
        let mut args = Vec::new();
        let mut next = 0;
        'facts: while next < FACT_SLOTS {
            let Some((id, _)) = facts[next] else { break };
            next += 1;
            for &(block, index) in self.users.of(id) {
                if steps == 0 {
                    break 'facts;
                }
                if !visit() { return None; }
                if !self.dominates(block, from) {
                    continue;
                }
                steps -= 1;
                let inst = &f.blocks[block].insts[index];
                args.clear();
                args.extend(inst.args.iter().map(|arg| current(facts, arg)));
                transfer_into(&inst.op, &args, &inst.results, &mut results);
                for (result, &computed) in inst.results.iter().zip(&results) {
                    let prior = current(facts, &Operand::Value(result.id));
                    let refined = prior.intersect(computed)?;
                    if refined != prior {
                        set_fact(facts, result.id, refined);
                    }
                }
            }
        }
        Some(())
    }

    /// `arg` on an edge out of `from` under `facts`: a total pure definition
    /// in a block dominating `from` is recomputed from its operands, `depth`
    /// definitions deep, and intersected with its value there. `None` if the
    /// two are disjoint (the edge is infeasible).
    #[expect(clippy::too_many_arguments, reason = "one recursive evaluation and its shared budget and buffer")]
    fn pulled(
        &self, f: &Function, from: usize, env: &Env, facts: &Refinements, arg: &Operand, depth: usize,
        steps: &mut usize, results: &mut Vec<AbsVal>,
    ) -> Option<AbsVal> {
        let prior = self.refined(env, arg, facts);
        let Operand::Value(id) = arg else { return Some(prior) };
        let Site::Instruction(block, index) = self.definitions[id].1 else { return Some(prior) };
        let inst = &f.blocks[block].insts[index];
        if depth == 0 || *steps == 0 || overridden(*id, facts).is_some() || !inst.op.is_total_pure()
            || inst.args.len() > 3 || !self.dominates(block, from)
        {
            return Some(prior);
        }
        *steps -= 1;
        let mut args = [prior; 3];
        for (slot, arg) in args.iter_mut().zip(&inst.args) {
            *slot = self.pulled(f, from, env, facts, arg, depth - 1, steps, results)?;
        }
        transfer_into(&inst.op, &args[..inst.args.len()], &inst.results, results);
        let output = inst.results.iter().position(|r| r.id == *id).expect("the defining instruction binds the value");
        prior.intersect(results[output])
    }

    /// For a result `value` of an `and` with a mask known on the edge
    /// (`constant`), a zero extension, or a bit-field projection (`extract` at
    /// any offset, `trunc`) of a value of at most 64 bits: the source operand,
    /// the known-zero and known-one bits that value fixes in it, and unsigned bounds.
    fn projected<'a>(&self, inst: &'a Inst, value: AbsVal, constant: impl Fn(&Operand) -> Option<u64>) -> Option<Projection<'a>> {
        let (zero, one) = value.known_bits()?;
        let width = |arg: &Operand| match arg {
            Operand::Value(id) => self.definitions[id].0,
            Operand::Imm(bits) => bits.width(),
        };
        match (&inst.op, inst.args.as_slice()) {
            (Op::Binary(Binary::And), [a, b]) if width(a).bits() <= 64 => {
                let (source, mask) = match (constant(a), constant(b)) {
                    (_, Some(mask)) if matches!(a, Operand::Value(_)) => (a, mask),
                    (Some(mask), _) if matches!(b, Operand::Value(_)) => (b, mask),
                    _ => return None,
                };
                Some((source, zero & mask, one & mask, None))
            }
            (Op::SExt(_), [source @ Operand::Value(id)]) => {
                let mask = width_mask(self.definitions[id].0);
                let (lo, hi) = value.unsigned()?;
                // Across the sign boundary the low word wraps: only transfer
                // interval endpoints within one copy of the source domain.
                let bounds = (lo & !mask == hi & !mask).then_some((lo & mask, hi & mask));
                Some((source, zero & mask, one & mask, bounds))
            }
            (Op::ZExt(_), [source @ Operand::Value(id)]) => {
                let (low, high) = value.unsigned()?;
                let wide = width_mask(self.definitions[id].0);
                Some((source, zero & wide, one & wide, Some((low, high.min(wide)))))
            }
            (Op::Trunc(_) | Op::Extract { .. }, [source @ Operand::Value(_)]) if width(source).bits() <= 64 => {
                let lo = if let Op::Extract { lo, .. } = inst.op { u32::from(lo) } else { 0 };
                let field = width_mask(value.width());
                Some((source, (zero & field) << lo, (one & field) << lo, None))
            }
            _ => None,
        }
    }

    fn tested(&self, f: &Function, env: &State, cond: &Operand, truth: bool) -> Option<Guard> {
        let State { values, relations, .. } = env;
        let id = |operand: &Operand| match operand {
            Operand::Value(id) => Some(*id),
            Operand::Imm(_) => None,
        };
        let bit = u64::from(truth);
        let prior = self.value(values, cond);
        let value = prior.restrict_unsigned(bit, bit)?;
        let mut guard = Guard { relation: None, tested: [None, None, id(cond), None], ..Guard::default() };
        guard.values[0] = fact(cond, prior, value);
        let Some(test) = self.instruction(f, cond) else {
            return Some(guard);
        };
        let (test, truth) = if let Some((widened, flag, set)) = self.widened_test(f, test, truth) {
            let prior = self.value(values, widened);
            let bit = u64::from(set);
            guard.values[3] = fact(widened, prior, prior.restrict_unsigned(bit, bit)?);
            guard.tested[3] = id(widened);
            (self.instruction(f, flag), set)
        } else {
            (Some(test), truth)
        };
        if let Some(test) = test
            && let Op::Binary(op) = test.op
            && let Some(rel) = relations::comparison(op)
        {
            let [lhs, rhs] = test.args.as_slice() else {
                unreachable!("verified binary comparison");
            };
            let (lhs, rhs, rel) = if truth {
                (lhs, rhs, rel)
            } else {
                relations::negate((lhs, rhs, rel))
            };
            if lhs == rhs {
                return match rel {
                    Relation::Eq | Relation::Ule | Relation::Sle => Some(guard),
                    Relation::Ne | Relation::Ult | Relation::Slt => None,
                };
            }
            guard.tested[0] = id(lhs);
            guard.tested[1] = id(rhs);
            if let (Operand::Value(a), Operand::Value(b)) = (lhs, rhs) {
                guard.relation = Some((*a, *b, rel));
            }
            if guard
                .relation
                .is_some_and(|fact| relations.contains(relations::negate(fact)))
            {
                return None;
            }
            let (left, right) = (self.value(values, lhs), self.value(values, rhs));
            let (new_left, new_right) = match rel {
                Relation::Eq | Relation::Ne => {
                    let equal = rel == Relation::Eq;
                    if let (Operand::Imm(a), Operand::Imm(b)) = (lhs, rhs) {
                        return ((a == b) == equal).then_some(guard);
                    }
                    equality(left, right, equal)?
                }
                Relation::Ult => ordered(left, right, false, true)?,
                Relation::Ule => ordered(left, right, false, false)?,
                Relation::Slt => ordered(left, right, true, true)?,
                Relation::Sle => ordered(left, right, true, false)?,
            };
            guard.values[1] = fact(lhs, left, new_left);
            guard.values[2] = fact(rhs, right, new_right);
        }
        Some(guard)
    }

    pub(super) fn outgoing<'a>(
        &'a self,
        f: &'a Function,
        block: usize,
        env: &'a State,
    ) -> impl Iterator<Item = (&'a Edge, Option<Guard>)> {
        let body = &f.blocks[block];
        body.term.edges().enumerate().map(move |(index, edge)| {
            let facts = match &body.term {
                Term::BranchIf { cond, .. } => self.branch(f, block, env, cond, index == 0, &edge.args),
                Term::Jump(_) | Term::Call { .. } => Some(Guard::default()),
                Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => {
                    unreachable!("terminal exit has no CFG successors")
                }
            };
            (edge, facts)
        })
    }
}

fn fact(arg: &Operand, prior: AbsVal, value: AbsVal) -> Option<(ValueId, AbsVal)> {
    if let Operand::Value(id) = arg
        && prior != value
    {
        Some((*id, value))
    } else {
        None
    }
}

pub(super) fn overridden(id: ValueId, facts: &Refinements) -> Option<AbsVal> {
    facts
        .iter()
        .flatten()
        .find_map(|&(key, value)| (key == id).then_some(value))
}

// The caller rewrites the false arm by swapping the operands and toggling strictness.
fn ordered(lhs: AbsVal, rhs: AbsVal, signed: bool, strict: bool) -> Option<(AbsVal, AbsVal)> {
    if signed {
        if let (Some((a, b)), Some((c, d))) = (lhs.signed(), rhs.signed()) {
            let delta = i64::from(strict);
            return Some((
                lhs.restrict_signed(a, b.min(d.checked_sub(delta)?))?,
                rhs.restrict_signed(c.max(a.checked_add(delta)?), d)?,
            ));
        }
    } else if let (Some((a, b)), Some((c, d))) = (lhs.unsigned(), rhs.unsigned()) {
        let delta = u64::from(strict);
        return Some((
            lhs.restrict_unsigned(a, b.min(d.checked_sub(delta)?))?,
            rhs.restrict_unsigned(c.max(a.checked_add(delta)?), d)?,
        ));
    }
    Some((lhs, rhs))
}

pub(super) fn singleton(value: AbsVal) -> Option<u64> {
    let (a, b) = value.unsigned()?;
    (a == b).then_some(a)
}

fn exclude(value: AbsVal, point: u64) -> Option<AbsVal> {
    let Some((lo, hi)) = value.unsigned() else {
        return Some(value);
    };
    if point == lo {
        return value.restrict_unsigned(lo.checked_add(1)?, hi);
    }
    if point == hi {
        return value.restrict_unsigned(lo, hi.checked_sub(1)?);
    }
    if let Some((lo, hi)) = value.signed() {
        let shift = 64 - value.width().bits();
        let point = ((point << shift) as i64) >> shift;
        if point == lo {
            return value.restrict_signed(lo.checked_add(1)?, hi);
        }
        if point == hi {
            return value.restrict_signed(lo, hi.checked_sub(1)?);
        }
    }
    // An interior hole in both intervals is not representable here.
    Some(value)
}

fn equality(lhs: AbsVal, rhs: AbsVal, equal: bool) -> Option<(AbsVal, AbsVal)> {
    if equal {
        let both = lhs.intersect(rhs)?;
        Some((both, both))
    } else {
        let left = if let Some(point) = singleton(rhs) {
            exclude(lhs, point)?
        } else {
            lhs
        };
        let right = if let Some(point) = singleton(lhs) {
            exclude(rhs, point)?
        } else {
            rhs
        };
        Some((left, right))
    }
}
