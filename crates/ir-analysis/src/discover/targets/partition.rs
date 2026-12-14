use std::collections::HashSet;

use super::{
    Address, Assumption, Backed, BlockId, Choice, ContextId, Evidence, HashMap, MAX_CONTEXTS, MAX_DEPTH,
    Op, Operand, Projection, Query, Rc, Retention, Scope, ScopeKey, Speculative, TargetSet, ValueId, Values, Width,
    BTreeSet, evaluation::projectable, insert_ranked,
};

enum Split {
    Incoming(BlockId),
    Value(ValueId, Rc<Values>),
}

struct Pairs {
    out: TargetSet,
    ranked: BTreeSet<(Evidence, Address)>,
    contexts: BTreeSet<(Evidence, ContextId)>,
}

impl Pairs {
    fn new() -> Self {
        Self {
            out: TargetSet { exhaustive: true, ..TargetSet::default() },
            ranked: BTreeSet::new(),
            contexts: BTreeSet::new(),
        }
    }

    fn merge_status(&mut self, values: &Values) {
        self.out.exhaustive &= values.exhaustive;
        self.out.missing_memory |= values.missing_memory;
        self.out.immutable_read |= values.depends_on_memory && !values.values.is_empty();
        self.out.truncated |= values.truncated;
    }

    fn truncate(&mut self) {
        self.out.exhaustive = false;
        self.out.truncated = true;
    }

    fn admit_context(&mut self, evidence: Evidence, context: ContextId) {
        if self.contexts.contains(&(Backed, context)) { return; }
        if self.contexts.contains(&(Speculative, context)) {
            if evidence == Backed {
                self.contexts.remove(&(Speculative, context));
                self.contexts.insert((Backed, context));
            }
            return;
        }
        let entry = (evidence, context);
        if self.contexts.len() == MAX_CONTEXTS {
            self.truncate();
            let Some(&last) = self.contexts.last().filter(|&&last| entry < last) else { return };
            self.contexts.pop_last();
            self.ranked.retain(|&(_, addr)| addr.context != last.1);
        }
        self.contexts.insert(entry);
    }

    fn has_context(&self, context: ContextId) -> bool {
        self.contexts.contains(&(Backed, context)) || self.contexts.contains(&(Speculative, context))
    }
}

impl<'f> Query<'_, 'f, '_> {
    pub(super) fn targets(&mut self, block: BlockId, context: &Operand, target: &Operand) -> TargetSet {
        let scope = Scope { block, key: ScopeKey::Plain(block), assumptions: None, evidence: Backed };
        let mut pairs = Pairs::new();
        self.partition(scope, context, target, 0, &mut pairs);
        pairs.out.targets = pairs.ranked.into_iter().map(|(_, address)| address).collect();
        pairs.out
    }

    fn partition(&mut self, scope: Scope<'_, 'f>, context: &Operand, target: &Operand, level: usize, pairs: &mut Pairs) -> bool {
        let split = (level < MAX_DEPTH).then(|| self.split(scope, context, target)).flatten();
        match split {
            Some(Split::Value(id, values)) => {
                pairs.merge_status(&values);
                for (evidence, value) in values.cases(self.defs.values[&id].width == Width::B1) {
                    let scope = Scope { evidence: scope.evidence.max(evidence), ..scope };
                    if !self.branch(scope, Choice::Value(id, value), context, target, level, pairs) {
                        return false;
                    }
                }
                true
            }
            Some(Split::Incoming(at)) => {
                for &edge in &self.defs.incoming[at.0 as usize] {
                    if !self.spend() {
                        pairs.truncate();
                        return false;
                    }
                    match self.facts.reachable_edge_metered(self.defs.function, edge.from, edge.index, &mut self.budget) {
                        Some(false) => continue,
                        Some(true) => {}
                        None => {
                            pairs.truncate();
                            return false;
                        }
                    }
                    if !self.branch(scope, Choice::Incoming(at, edge), context, target, level, pairs) {
                        return false;
                    }
                }
                true
            }
            None => self.pair(scope, context, target, pairs),
        }
    }

    fn branch(&mut self, scope: Scope<'_, 'f>, choice: Choice<'f>, context: &Operand, target: &Operand, level: usize, pairs: &mut Pairs) -> bool {
        if !self.spend() {
            pairs.truncate();
            return false;
        }
        let frame = Assumption { choice, prior: scope.assumptions };
        let key = ScopeKey::Case(self.next_case);
        self.next_case += 1;
        let scope = Scope { key, assumptions: Some(&frame), ..scope };
        self.partition(scope, context, target, level + 1, pairs)
    }

    fn pair(&mut self, scope: Scope<'_, 'f>, context: &Operand, target: &Operand, pairs: &mut Pairs) -> bool {
        let contexts = self.eval(context, 0, Projection::Target, scope);
        pairs.merge_status(&contexts);
        for &(evidence, ctx) in &contexts.values {
            // The verifier checks context width independently of pointer width.
            pairs.admit_context(scope.evidence.max(evidence), ContextId(ctx as u32));
        }
        if contexts.exhaustive && contexts.values.is_empty() { return true; }
        let targets = self.eval(target, 0, Projection::Target, scope);
        pairs.merge_status(&targets);
        let (backed_pcs, speculative_pcs) = targets.values.split_at(
            targets.values.partition_point(|&(evidence, _)| evidence == Backed),
        );
        // Separate the two PC runs so each inner loop is ordered by address,
        // even when a speculative context makes every pair speculative.
        for evidence in [Backed, Speculative] {
            for &(ctx_evidence, ctx) in &contexts.values {
                let context = ContextId(ctx as u32);
                if !pairs.has_context(context) { continue; }
                for pcs in [backed_pcs, speculative_pcs] {
                    let Some(&(pc_evidence, _)) = pcs.first() else { continue };
                    if scope.evidence.max(ctx_evidence).max(pc_evidence) != evidence { continue; }
                    for &(_, pc) in pcs {
                        // Charge emission to the shared budget, but finish this bounded
                        // batch even if evaluation used the last of it.
                        self.budget = self.budget.saturating_sub(1);
                        let address = Address { context, pc };
                        match insert_ranked(&mut pairs.ranked, (evidence, address)) {
                            Retention::Kept => {}
                            Retention::Replaced => pairs.truncate(),
                            Retention::Rejected => {
                                pairs.truncate();
                                break;
                            }
                        }
                    }
                }
            }
        }
        true
    }

    fn split(&mut self, scope: Scope<'_, 'f>, context: &Operand, target: &Operand) -> Option<Split> {
        let (Operand::Value(ctx), Operand::Value(pc)) = (context, target) else { return None };
        if self.constant(scope, context).is_some() || self.constant(scope, target).is_some() {
            return None;
        }
        let (left, left_arms) = self.sources(scope, *ctx, false);
        let (right, right_arms) = self.sources(scope, *pc, false);
        self.common_source(scope, &left, &right, true).or_else(|| {
            if !left_arms && !right_arms { return None; }
            let left = if left_arms { self.sources(scope, *ctx, true).0 } else { left };
            let right = if right_arms { self.sources(scope, *pc, true).0 } else { right };
            // An unchosen arm need not supply bytes. Speculative sources
            // behind a Select are usable only if their domain is complete.
            self.common_source(scope, &left, &right, false)
        })
    }

    fn common_source(
        &mut self,
        scope: Scope<'_, 'f>,
        context: &[(ValueId, usize)],
        target: &[(ValueId, usize)],
        allow_partial: bool,
    ) -> Option<Split> {
        let joins: HashSet<_> = context.iter().filter_map(|(id, _)| self.defs.values[id].param.map(|(at, _)| at)).collect();
        if let Some(at) = target.iter().find_map(|(id, _)| {
            let (at, _) = self.defs.values[id].param?;
            joins.contains(&at).then_some(at)
        }) {
            return Some(Split::Incoming(at));
        }
        let depths: HashMap<_, _> = context.iter().copied().collect();
        let mut common: Vec<_> = target.iter().copied().filter_map(|(id, depth)| {
            Some((depth.max(*depths.get(&id)?), id))
        }).collect();
        common.sort_unstable();
        let mut partial = None;
        for (depth, id) in common {
            let values = self.eval(&Operand::Value(id), depth, Projection::Target, scope);
            if values.exhaustive {
                return Some(Split::Value(id, values));
            }
            if allow_partial && partial.is_none()
                && (!values.values.is_empty() || (self.defs.values[&id].width == Width::B1 && values.missing_memory))
            {
                partial = Some(Split::Value(id, values));
            }
        }
        partial
    }

    fn sources(&mut self, scope: Scope<'_, 'f>, root: ValueId, include_arms: bool) -> (Vec<(ValueId, usize)>, bool) {
        if scope.binding(root, self.defs.values[&root].param).is_some() {
            return (Vec::new(), false);
        }
        let mut queue = vec![(root, 0)];
        let mut seen = HashSet::from([root]);
        let mut next = 0;
        let mut has_arms = false;
        while let Some(&(id, depth)) = queue.get(next) {
            if depth >= MAX_DEPTH || !self.spend() { break; }
            next += 1;
            if self.constant(scope, &Operand::Value(id)).is_some() { continue; }
            let Some((inst, _)) = self.defs.values[&id].producer else { continue };
            if !matches!(inst.op, Op::ReadMem(access) if access.width.bits() <= 64) && !projectable(&inst.op) {
                continue;
            }
            // Until the condition is known, neither arm is a required source.
            let args = if inst.op == Op::Select {
                let condition = self.eval(&inst.args[0], depth + 1, Projection::Target, scope);
                match condition.values.as_slice() {
                    [(_, bit)] if condition.exhaustive => &inst.args[if *bit == 0 { 2..3 } else { 1..2 }],
                    _ if include_arms => &inst.args,
                    _ => {
                        has_arms |= inst.args[1..].iter().any(|arg| matches!(arg, Operand::Value(_)));
                        &inst.args[..1]
                    }
                }
            } else {
                &inst.args
            };
            for arg in args {
                if let Operand::Value(id) = arg && seen.insert(*id) && scope.binding(*id, self.defs.values[id].param).is_none() {
                    queue.push((*id, depth + 1));
                }
            }
        }
        queue.truncate(next);
        (queue, has_arms)
    }

    fn constant(&self, scope: Scope<'_, 'f>, operand: &Operand) -> Option<u64> {
        let (lo, hi) = self.facts.operand(scope.block, operand)?.unsigned()?;
        (lo == hi).then_some(lo)
    }
}
