//! Sparse abstract values at block terminators of a verified SSA CFG.
mod domain;

pub(crate) use domain::transfer_into;
pub use domain::{AbsVal, transfer};
use ir_core::{ast::*, verify::verify};
use std::{
    cmp::Reverse,
    collections::{BinaryHeap, HashMap},
    ops::Range,
};

const MAX_WORK: usize = 2_000_000;
const WIDEN_AFTER: u8 = 2;
type Env = HashMap<ValueId, AbsVal>;
type Refinements = [Option<(ValueId, AbsVal)>; 3];

struct Budget(usize);

impl Budget {
    fn spend(&mut self, work: usize) -> Result<(), String> {
        self.0 = self
            .0
            .checked_sub(work)
            .ok_or("value analysis exceeds work budget")?;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
enum Site {
    Function,
    Parameter(usize, usize),
    Instruction(usize, usize),
}

impl Site {
    fn block(self) -> Option<usize> {
        match self {
            Self::Function => None,
            Self::Parameter(block, _) | Self::Instruction(block, _) => Some(block),
        }
    }
}

#[derive(Debug)]
pub struct ValueAnalysis {
    definitions: HashMap<ValueId, (Width, Site)>,
    dominance: Vec<Range<usize>>,
    order: Vec<usize>,
    exits: Vec<Option<Env>>,
}

impl ValueAnalysis {
    /// False for an unknown block or a block proven unreachable.
    pub fn reachable(&self, block: BlockId) -> bool {
        self.exits.get(block.0 as usize).is_some_and(Option::is_some)
    }

    /// Abstract value at the block terminator. Unreachable blocks and operands that
    /// are not in scope have no value; unconstrained in-scope operands yield top.
    pub fn operand(&self, block: BlockId, arg: &Operand) -> Option<AbsVal> {
        let block = block.0 as usize;
        let env = self.exits.get(block)?.as_ref()?;
        match arg {
            Operand::Imm(bits) => Some(immediate(bits)),
            Operand::Value(id) => {
                let &(width, site) = self.definitions.get(id)?;
                site.block()
                    .is_none_or(|from| self.dominates(from, block))
                    .then(|| lookup(env, *id, width))
            }
        }
    }

    pub(crate) fn dominates(&self, from: usize, to: usize) -> bool {
        self.dominance[from].contains(&self.dominance[to].start)
    }

    pub(crate) fn rpo(&self) -> &[usize] {
        &self.order
    }

    fn live_in(&self, id: ValueId, to: usize) -> bool {
        self.definitions[&id]
            .1
            .block()
            .is_none_or(|from| from != to && self.dominates(from, to))
    }

    fn value(&self, env: &Env, arg: &Operand) -> AbsVal {
        match arg {
            Operand::Imm(bits) => immediate(bits),
            Operand::Value(id) => env
                .get(id)
                .copied()
                .unwrap_or_else(|| AbsVal::top(self.definitions[id].0)),
        }
    }

    fn refined(&self, env: &Env, arg: &Operand, facts: &Refinements) -> AbsVal {
        if let Operand::Value(id) = arg
            && let Some(value) = overridden(*id, facts)
        {
            return value;
        }
        self.value(env, arg)
    }

    fn branch(&self, f: &Function, env: &Env, cond: &Operand, truth: bool) -> Option<Refinements> {
        let bit = u64::from(truth);
        let prior = self.value(env, cond);
        let value = prior.restrict_unsigned(bit, bit)?;
        let mut facts = [fact(cond, prior, value), None, None];
        if let Operand::Value(id) = cond
            && let Site::Instruction(block, inst) = self.definitions[id].1
            && let Op::Binary(op) = f.blocks[block].insts[inst].op
            && op.is_comparison()
        {
            let [lhs, rhs] = f.blocks[block].insts[inst].args.as_slice() else {
                unreachable!("verified binary comparison");
            };
            if lhs == rhs {
                let equal = matches!(op, Binary::Eq | Binary::ULe | Binary::SLe);
                return (equal == truth).then_some(facts);
            }
            let (left, right) = (self.value(env, lhs), self.value(env, rhs));
            let (new_left, new_right) = if matches!(op, Binary::Eq | Binary::Ne) {
                let equal = (op == Binary::Eq) == truth;
                if let (Operand::Imm(a), Operand::Imm(b)) = (lhs, rhs) {
                    return ((a == b) == equal).then_some(facts);
                }
                equality(left, right, equal)?
            } else {
                let strict = matches!(op, Binary::ULt | Binary::SLt) == truth;
                let signed = matches!(op, Binary::SLt | Binary::SLe);
                if truth {
                    ordered(left, right, signed, strict)?
                } else {
                    let (right, left) = ordered(right, left, signed, strict)?;
                    (left, right)
                }
            };
            facts[1] = fact(lhs, left, new_left);
            facts[2] = fact(rhs, right, new_right);
        }
        Some(facts)
    }

    fn merge(
        &self,
        to: usize,
        entry: &mut Option<Env>,
        incoming: Incoming<'_>,
        budget: &mut Budget,
    ) -> Result<bool, String> {
        let Incoming {
            env,
            facts,
            args,
            params,
            widen,
        } = incoming;
        if let Some(old) = entry {
            // Top is absorbing for join, so only existing non-top facts can change.
            budget.spend(old.capacity())?;
            let mut changed = false;
            old.retain(|&id, previous| {
                let (width, site) = self.definitions[&id];
                let next = if let Site::Parameter(block, index) = site
                    && block == to
                {
                    self.refined(env, &args[index], facts)
                } else {
                    overridden(id, facts).unwrap_or_else(|| lookup(env, id, width))
                };
                let joined = previous.join(next);
                if *previous == joined {
                    return true;
                }
                let joined = if widen {
                    previous.widen(joined)
                } else {
                    joined
                };
                changed = true;
                *previous = joined;
                !is_top(joined)
            });
            Ok(changed)
        } else {
            budget.spend(env.capacity() + params.len())?;
            let mut first = Env::new();
            for (&id, &value) in env {
                if self.live_in(id, to) {
                    first.insert(id, value);
                }
            }
            for &(id, value) in facts.iter().flatten() {
                if self.live_in(id, to) && !is_top(value) {
                    first.insert(id, value);
                }
            }
            // Kill destination-local definitions and evaluate all phi arguments in
            // the source environment before binding any of the new parameters.
            for (param, arg) in params.iter().zip(args) {
                let value = self.refined(env, arg, facts);
                if !is_top(value) {
                    first.insert(param.id, value);
                }
            }
            *entry = Some(first);
            Ok(true)
        }
    }
}

struct Incoming<'a> {
    env: &'a Env,
    facts: &'a Refinements,
    args: &'a [Operand],
    params: &'a [Binding],
    widen: bool,
}

fn lookup(env: &Env, id: ValueId, width: Width) -> AbsVal {
    env.get(&id).copied().unwrap_or_else(|| AbsVal::top(width))
}

fn is_top(value: AbsVal) -> bool {
    value == AbsVal::top(value.width())
}

fn immediate(bits: &Bits) -> AbsVal {
    if bits.width().bits() <= 64 {
        AbsVal::constant(bits.width(), bits.low_u64())
    } else {
        AbsVal::top(bits.width())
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

fn overridden(id: ValueId, facts: &Refinements) -> Option<AbsVal> {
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

fn singleton(value: AbsVal) -> Option<u64> {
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

struct Cfg {
    order: Vec<usize>,
    rank: Vec<usize>,
    dominance: Vec<Range<usize>>,
}

fn cfg(f: &Function, budget: &mut Budget) -> Result<Cfg, String> {
    let n = f.blocks.len();
    budget.spend(n)?;
    let mut order = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    let mut heads = vec![None; n];
    let mut incoming = Vec::with_capacity(n - 1);
    let mut stack = vec![(0, f.blocks[0].term.edges())];
    seen[0] = true;
    while let Some((from, successors)) = stack.last_mut() {
        if let Some(edge) = successors.next() {
            let to = edge.block.0 as usize;
            incoming.push((*from, heads[to]));
            heads[to] = Some(incoming.len() - 1);
            if !seen[to] {
                seen[to] = true;
                stack.push((to, f.blocks[to].term.edges()));
            }
        } else {
            order.push(*from);
            stack.pop();
        }
    }
    order.reverse();
    let mut rank = vec![0; n];
    for (index, &block) in order.iter().enumerate() {
        rank[block] = index;
    }

    // Immediate dominators, indexed by reverse postorder rank. Every parent has
    // a lower rank, so predecessor-chain intersections converge by walking up.
    let mut idom = vec![n; n];
    idom[0] = 0;
    loop {
        let mut changed = false;
        budget.spend(n - 1)?;
        for (index, &block) in order.iter().enumerate().skip(1) {
            let mut parent = n;
            let mut pred = heads[block];
            while let Some(i) = pred {
                budget.spend(1)?;
                let (from, next) = incoming[i];
                pred = next;
                let mut from = rank[from];
                if idom[from] == n {
                    continue;
                }
                if parent == n {
                    parent = from;
                    continue;
                }
                while parent != from {
                    budget.spend(1)?;
                    if parent > from {
                        parent = idom[parent];
                    } else {
                        from = idom[from];
                    }
                }
            }
            changed |= parent != idom[index];
            idom[index] = parent;
        }
        if !changed {
            break;
        }
    }

    let mut links = vec![[n; 2]; n]; // first child, next sibling
    for (child, &parent) in idom.iter().enumerate().skip(1) {
        links[child][1] = links[parent][0];
        links[parent][0] = child;
    }
    let mut dominance = vec![0..0; n];
    let (mut current, mut next_index) = (0, 0);
    'walk: loop {
        dominance[order[current]].start = next_index;
        next_index += 1;
        let child = links[current][0];
        if child != n {
            current = child;
            continue;
        }
        loop {
            dominance[order[current]].end = next_index;
            if current == 0 {
                break 'walk;
            }
            let sibling = links[current][1];
            if sibling != n {
                current = sibling;
                break;
            }
            current = idom[current];
        }
    }
    Ok(Cfg {
        order,
        rank,
        dominance,
    })
}

/// Propagate abstract values through the CFG, widening repeated backedge updates.
/// A budget failure reports an error, not a partially converged result.
pub fn analyze(f: &Function) -> Result<ValueAnalysis, String> {
    verify(f)?;
    analyze_verified(f)
}

/// Analyze a function already checked by the IR verifier.
pub(crate) fn analyze_verified(f: &Function) -> Result<ValueAnalysis, String> {
    analyze_with_budget(f, Budget(MAX_WORK))
}

fn analyze_with_budget(f: &Function, mut budget: Budget) -> Result<ValueAnalysis, String> {
    let Cfg {
        order,
        rank,
        dominance,
    } = cfg(f, &mut budget)?;
    let mut definitions = HashMap::new();
    budget.spend(f.params.len())?;
    for param in &f.params {
        definitions.insert(param.id, (param.width, Site::Function));
    }
    for (block, body) in f.blocks.iter().enumerate() {
        budget.spend(body.params.len() + body.insts.len())?;
        for (index, param) in body.params.iter().enumerate() {
            definitions.insert(param.id, (param.width, Site::Parameter(block, index)));
        }
        for (index, inst) in body.insts.iter().enumerate() {
            budget.spend(inst.results.len())?;
            for result in &inst.results {
                definitions.insert(result.id, (result.width, Site::Instruction(block, index)));
            }
        }
    }

    let n = f.blocks.len();
    let mut analysis = ValueAnalysis {
        definitions,
        dominance,
        order: Vec::new(),
        exits: vec![None; n],
    };
    let mut entries = vec![None; n];
    entries[0] = Some(Env::new());
    let mut pending = BinaryHeap::from([Reverse(0)]);
    let mut queued = vec![false; n];
    let mut backedge_updates = vec![0; n];
    let mut args = Vec::new();
    let mut results = Vec::new();
    while let Some(Reverse(priority)) = pending.pop() {
        let block = order[priority];
        queued[block] = false;
        let entry = entries[block]
            .as_ref()
            .expect("only reached blocks are queued");
        budget.spend(1 + entry.capacity())?;
        let mut env = entry.clone();
        let body = &f.blocks[block];
        for inst in &body.insts {
            budget.spend(1 + inst.args.len() + inst.results.len())?;
            args.clear();
            args.extend(inst.args.iter().map(|arg| analysis.value(&env, arg)));
            transfer_into(&inst.op, &args, &inst.results, &mut results);
            for (result, &value) in inst.results.iter().zip(&results) {
                if !is_top(value) {
                    env.insert(result.id, value);
                }
            }
        }

        for (index, edge) in body.term.edges().enumerate() {
            let facts = if let Term::BranchIf { cond, .. } = &body.term {
                let Some(facts) = analysis.branch(f, &env, cond, index == 0) else {
                    continue;
                };
                facts
            } else {
                [None; 3]
            };
            let to = edge.block.0 as usize;
            // Removing edges backwards in DFS reverse postorder leaves an
            // acyclic graph. Give each target a few changing backedge joins
            // before widening, so small loops can converge without it.
            let backedge = rank[to] <= priority;
            let updates = &mut backedge_updates[to];
            let incoming = Incoming {
                env: &env,
                facts: &facts,
                args: &edge.args,
                params: &f.blocks[to].params,
                widen: backedge && *updates == WIDEN_AFTER,
            };
            if analysis.merge(to, &mut entries[to], incoming, &mut budget)? {
                if backedge && *updates < WIDEN_AFTER {
                    *updates += 1;
                }
                if !queued[to] {
                    queued[to] = true;
                    pending.push(Reverse(rank[to]));
                }
            }
        }
        analysis.exits[block] = Some(env);
    }
    analysis.order = order;
    Ok(analysis)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;

    fn at(values: &ValueAnalysis, block: u32, id: ValueId) -> AbsVal {
        values
            .operand(BlockId(block), &Operand::Value(id))
            .expect("reachable operand")
    }

    #[test]
    fn ordered_comparisons_refine_both_arms_against_ranges() -> Result<(), String> {
        // The known operand ranges over [8, 15] unsigned, or [-8, -1] signed.
        for (op, signed, reversed, yes, no) in [
            ("ult", false, false, (0, 14), (8, 255)),
            ("ult", false, true, (9, 255), (0, 15)),
            ("ule", false, false, (0, 15), (9, 255)),
            ("ule", false, true, (8, 255), (0, 14)),
            ("slt", true, false, (-128, -2), (-8, 127)),
            ("slt", true, true, (-7, 127), (-128, -1)),
            ("sle", true, false, (-128, -1), (-7, 127)),
            ("sle", true, true, (-8, 127), (-128, -2)),
        ] {
            let mask = if signed { 248 } else { 8 };
            let args = if reversed { "%known, %x" } else { "%x, %known" };
            let f = parse(&format!(
                "fn @range(%x: bv8, %raw: bv8) -> () {{
                entry:
                    %lo: bv8 = and %raw, 7:bv8
                    %known: bv8 = or %lo, {mask}:bv8
                    %cond: bv1 = {op} {args}
                    br_if %cond, yes, no
                yes:
                    ret
                no:
                    ret
                }}"
            ))?;
            let values = analyze(&f)?;
            let cond = f.blocks[0].insts[2].results[0].id;
            for (block, truth, want) in [(1, 1, yes), (2, 0, no)] {
                let value = at(&values, block, f.params[0].id);
                let got = if signed {
                    value.signed()
                } else {
                    value.unsigned().map(|(lo, hi)| (lo as i64, hi as i64))
                };
                assert_eq!(got, Some(want), "{op} (reversed={reversed}, arm={truth})");
                assert_eq!(at(&values, block, cond).unsigned(), Some((truth, truth)));
            }
        }
        Ok(())
    }

    #[test]
    fn a_join_merges_arm_arguments_and_dominating_facts() -> Result<(), String> {
        let f = parse(
            "fn @join(%x: bv8) -> () {
            entry:
                %valid: bv1 = ult %x, 20:bv8
                br_if %valid, split, reject
            split:
                %small: bv1 = ult %x, 6:bv8
                br_if %small, merge(%x), merge(%x)
            reject:
                ret
            merge(%phi: bv8):
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let x = f.params[0].id;
        let valid = f.blocks[0].insts[0].results[0].id;
        let small = f.blocks[1].insts[0].results[0].id;
        let phi = f.blocks[3].params[0].id;
        assert_eq!(at(&values, 2, x).unsigned(), Some((20, 255)));
        assert_eq!(at(&values, 3, x).unsigned(), Some((0, 19)));
        assert_eq!(at(&values, 3, phi).unsigned(), Some((0, 19)));
        assert_eq!(at(&values, 3, valid).unsigned(), Some((1, 1)));
        assert_eq!(at(&values, 3, small), AbsVal::top(Width::B1));
        assert!(
            !values.exits[3]
                .as_ref()
                .expect("reachable join")
                .contains_key(&small)
        );
        Ok(())
    }

    #[test]
    fn a_loop_widens_at_the_header_and_refines_both_exit_edges() -> Result<(), String> {
        let f = parse(
            "fn @loop() -> () {
            entry:
                jump header(0:bv64)
            header(%index: bv64):
                %more: bv1 = ult %index, 10:bv64
                br_if %more, body, done
            body:
                %next: bv64 = add %index, 1:bv64
                jump header(%next)
            done:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let index = f.blocks[1].params[0].id;
        let more = f.blocks[1].insts[0].results[0].id;
        let next = f.blocks[2].insts[0].results[0].id;
        assert_eq!(at(&values, 2, index).unsigned(), Some((0, 9)));
        assert_eq!(at(&values, 2, next).unsigned(), Some((1, 10)));
        assert_eq!(at(&values, 2, more).unsigned(), Some((1, 1)));
        assert_eq!(at(&values, 3, index).unsigned().map(|(lo, _)| lo), Some(10));
        assert_eq!(at(&values, 3, more).unsigned(), Some((0, 0)));
        assert_eq!(values.operand(BlockId(1), &Operand::Value(next)), None);
        assert!(
            !values.exits[1]
                .as_ref()
                .expect("reachable header")
                .contains_key(&next)
        );
        Ok(())
    }

    #[test]
    fn small_loop_converges_before_widening() -> Result<(), String> {
        let f = parse(
            "fn @small_loop() -> () {
            entry:
                jump header(0:bv64)
            header(%index: bv64):
                %more: bv1 = ult %index, 2:bv64
                br_if %more, body, done
            body:
                %next: bv64 = add %index, 1:bv64
                jump header(%next)
            done:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let index = f.blocks[1].params[0].id;
        assert_eq!(at(&values, 3, index).unsigned(), Some((2, 2)));
        Ok(())
    }

    #[test]
    fn a_self_edge_swaps_parameters_simultaneously() -> Result<(), String> {
        let f = parse(
            "fn @swap() -> () {
            entry:
                jump header(1:bv8, 2:bv8)
            header(%a: bv8, %b: bv8):
                %more: bv1 = ult %a, 2:bv8
                br_if %more, header(%b, %a), done
            done:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let b = f.blocks[1].params[1].id;
        let (lo, hi) = at(&values, 2, b).unsigned().expect("bv8 bounds");
        assert!(lo <= 1 && hi >= 1, "the concrete loop exits with %b == 1");
        Ok(())
    }

    #[test]
    fn equality_refines_ranges_and_bits_and_excludes_endpoint_constants() -> Result<(), String> {
        let f = parse(
            "fn @equals(%x: bv8, %raw: bv8) -> () {
            entry:
                %even: bv8 = and %raw, 14:bv8
                %same: bv1 = eq %x, %even
                jump branch
            branch:
                br_if %same, same, other
            same:
                %nonzero: bv1 = ne %x, 0:bv8
                br_if %nonzero, nonzero, zero
            other:
                ret
            nonzero:
                %odd: bv8 = or %raw, 1:bv8
                %impossible: bv1 = eq %x, %odd
                br_if %impossible, unreachable, exit
            zero:
                ret
            unreachable:
                ret
            exit:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let x = f.params[0].id;
        assert_eq!(at(&values, 2, x).unsigned(), Some((0, 14)));
        assert_eq!(at(&values, 2, x).known_bits(), Some((241, 0)));
        assert_eq!(at(&values, 3, x), AbsVal::top(Width::B8));
        assert_eq!(at(&values, 4, x).unsigned(), Some((2, 14)));
        assert_eq!(at(&values, 5, x).unsigned(), Some((0, 0)));
        assert_eq!(values.operand(BlockId(6), &Operand::Value(x)), None);
        assert_eq!(at(&values, 7, x).unsigned(), Some((2, 14)));
        Ok(())
    }

    #[test]
    fn comparisons_at_word_limits_prune_the_impossible_arm() -> Result<(), String> {
        for (cmp, args, truth) in [
            ("ult", "%x, 0:bv64", false),
            ("ult", "18446744073709551615:bv64, %x", false),
            ("ule", "%x, 18446744073709551615:bv64", true),
            ("slt", "%x, 9223372036854775808:bv64", false),
            ("slt", "9223372036854775807:bv64, %x", false),
            ("sle", "%x, 9223372036854775807:bv64", true),
            ("ne", "%x, %x", false),
        ] {
            let f = parse(&format!(
                "fn @limits(%x: bv64) -> () {{
                entry:
                    %cond: bv1 = {cmp} {args}
                    br_if %cond, yes, no
                yes:
                    ret
                no:
                    ret
                }}"
            ))?;
            let values = analyze(&f)?;
            let x = Operand::Value(f.params[0].id);
            assert_eq!(
                values.operand(BlockId(1), &x).is_some(),
                truth,
                "{cmp} {args}"
            );
            assert_eq!(
                values.operand(BlockId(2), &x).is_some(),
                !truth,
                "{cmp} {args}"
            );
        }
        Ok(())
    }

    #[test]
    fn infeasible_arms_do_not_contribute_values_to_a_join() -> Result<(), String> {
        let f = parse(
            "fn @one_arm(%x: bv8) -> () {
            entry:
                %cond: bv1 = ne %x, %x
                br_if %cond, join(1:bv8), join(3:bv8)
            join(%arg: bv8):
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let arg = f.blocks[1].params[0].id;
        assert_eq!(at(&values, 1, arg).unsigned(), Some((3, 3)));
        Ok(())
    }

    #[test]
    fn exhaustion_returns_an_error_instead_of_partial_facts() -> Result<(), String> {
        let f = parse(
            "fn @budget(%x: bv8) -> (bv8) {
            entry:
                %more: bv8 = add %x, 1:bv8
                ret %more
            }",
        )?;
        verify(&f)?;
        assert_eq!(
            analyze_with_budget(&f, Budget(5)).expect_err("insufficient work budget"),
            "value analysis exceeds work budget",
        );
        Ok(())
    }
}
