//! Independent schedule/semantic relation. The only layout authority is the
//! borrowed plan's original order and edge choices, not a second display tree.
use std::collections::BTreeSet;

use ir_analysis::discover::DiagnosticKind;
use ir_core::{
    ast::{BlockId, Edge, Op, Operand, Term, TrapReason},
    provenance::Site,
    verified::DefSite,
};

use crate::pseudo::{
    DecompFunc, ExprId, ExprKind, NodeKind, PlanDisposition, ProofCompleteness, SummaryKind, TransferKind,
    Zoom,
    plan::{PseudoPlan, Step},
    schedule::{
        self, DisplayId, DisplayKind as D, EdgeAction, EdgeId, LoopForm, Recovery, Sequence,
        TransferStyle as T,
    },
};

/// The region planner chooses a legal *listing* order, which need not be block
/// number order. Keep its non-derivable control events, not an instruction log.
/// Instructions and hidden fault blocks are checked directly against L1.
#[derive(Debug, Eq, PartialEq)]
enum Mark {
    Label(BlockId),
    Term(BlockId, T),
    Guard(BlockId, bool),
    Conditional(EdgeId),
    Else(bool),
    Switch(Option<ExprId>, ExprId),
    Case(BlockId),
    Default,
    While(EdgeId),
    Loop(bool),
    Test(EdgeId, bool),
    Edge(EdgeId, EdgeAction),
    Join(BlockId),
    Break,
    Continue,
    Close,
    ReturnJoin(BlockId, BlockId),
}

#[derive(Debug)]
pub(in crate::pseudo) struct LayoutWitness {
    order: Vec<Mark>,
    strict: bool,
    fp_status: Option<ir_core::ast::RegId>,
    effects_error: Option<Box<str>>,
    completeness: ProofCompleteness,
}

impl LayoutWitness {
    pub(in crate::pseudo) fn capture(
        plan: &PseudoPlan<'_>,
        edge: impl Fn(&Edge) -> EdgeId,
        expr: impl Fn(&Operand) -> ExprId,
    ) -> Self {
        let mut order = Vec::with_capacity(plan.layout.len());
        let b = |n: usize| BlockId(n as u32);
        let branch = |n, inverted: bool| EdgeId { source: b(n), ordinal: usize::from(inverted) };
        for &step in &plan.layout {
            let event = match step {
                Step::Label(n, _) | Step::Block(n, _) => Mark::Label(b(n)),
                Step::Instructions(..) => continue,
                Step::Term(n, _) if plan.guards[n].is_some() => Mark::Guard(b(n), true),
                Step::Term(n, _) => Mark::Term(b(n), T::Explicit),
                Step::Guard(n, _) => Mark::Guard(b(n), false),
                Step::Call(n, _) => Mark::Term(b(n), T::Call),
                Step::Linear { n, bind, .. } => Mark::Term(b(n), if bind { T::Bind } else { T::Fallthrough }),
                Step::Preheader(n, _) => Mark::Term(b(n), T::Preheader),
                Step::Bind(e, _, site) | Step::Goto(e, _, site) => {
                    if let Some(Site::Term(block)) = site {
                        order.push(Mark::Term(block, T::Fallthrough));
                    }
                    Mark::Edge(
                        edge(e),
                        if matches!(step, Step::Bind(..)) { EdgeAction::Bind } else { EdgeAction::Goto },
                    )
                }
                Step::Join(n) => Mark::Join(b(n)),
                Step::If(n, _, inverted, _) => Mark::Conditional(branch(n, inverted)),
                Step::ElseIf(_) => Mark::Else(true),
                Step::Else(_) => Mark::Else(false),
                Step::Close(_) | Step::Continue(_) => Mark::Close,
                Step::Switch((ctx, selector), _) => Mark::Switch(ctx.map(&expr), expr(selector)),
                Step::Case(n, ..) => Mark::Case(b(n)),
                Step::Default(_) => Mark::Default,
                Step::Break(_) => Mark::Break,
                Step::While(n, _, inverted) => Mark::While(branch(n, inverted)),
                Step::Loop | Step::Do => Mark::Loop(matches!(step, Step::Do)),
                Step::LoopTest(_, n, _, inverted) => Mark::Test(branch(n, inverted), true),
                Step::DoWhile(n, _, inverted, jump) => {
                    order.push(Mark::Test(branch(n, inverted), false));
                    if let Some(j) = jump {
                        order.push(Mark::Term(b(j), T::SplitBackedge));
                    }
                    Mark::Close
                }
                Step::Backedge(_) => Mark::Continue,
            };
            order.push(event);
        }
        for start in 0..plan.body.blocks.len() {
            if let Some(&exit) = plan.return_joins.get(&start) {
                order.push(Mark::ReturnJoin(b(start), b(exit)));
            }
        }
        Self {
            order,
            strict: plan.opts.strict,
            fp_status: plan.status_model.map(|m| m.reg),
            effects_error: plan.effects_error.map(Into::into),
            completeness: plan
                .sat_proofs()
                .map_or(ProofCompleteness::Unknown, |p| p.effective_authority().completeness),
        }
    }
}

pub(super) fn schedule(f: &DecompFunc, witness: &LayoutWitness) -> Result<(), String> {
    let p = f.display_program();
    let policy = p.policy();
    if f.strict != witness.strict
        || policy.strict != f.strict
        || policy.memory != f.body().observation().memory()
        || policy.frame != f.witnesses.frame
        || policy.mxcsr != f.subject.mxcsr
        || policy.aligned_loads != f.subject.assume_aligned_loads
        || policy.fp_status != witness.fp_status
        || p.effects_error != witness.effects_error
        || policy.proof_completeness != witness.completeness
        || f.facts.as_ref().map_or(ProofCompleteness::Unknown, |p| p.effective_authority().completeness)
            != witness.completeness
    {
        return Err("display policy or proof completeness mismatch".into());
    }
    let blocks = &f.body().function().blocks;
    if p.blocks.len() != blocks.len() || p.recipes.len() != f.provenance.sites.len() {
        return Err("missing display block or recipe".into());
    }
    let mut recipe = 0;
    let mut edge = 0;
    let mut pc = 0;
    let mut diagnostics = p.diagnostics.iter();
    let mut unsupported = BTreeSet::new();
    for issue in f.diagnostics().iter().filter(|d| d.function == f.subject.entry) {
        if diagnostics.next() != Some(issue) {
            return Err("lost diagnostic PC, context, target or reason".into());
        }
        if issue.kind == DiagnosticKind::UnsupportedInstruction && issue.target.is_none() {
            unsupported.insert(issue.source);
        }
    }
    for (n, original) in blocks.iter().enumerate() {
        let source = BlockId(n as u32);
        let range = &p.blocks[n];
        if range.recipes != (recipe..recipe + original.insts.len() + 1)
            || range.edges != (edge..edge + original.term.edges().count())
        {
            return Err("invalid display block ranges".into());
        }
        for (ordinal, _) in original.term.edges().enumerate() {
            let id = EdgeId { source, ordinal };
            // verify_transfer has already checked every RHS, parameter and
            // width at this exact index. There is no second binding vector.
            if p.edges.get(edge) != Some(&id) || f.edge(id).is_none() {
                return Err("wrong display edge source or ordinal".into());
            }
            edge += 1;
        }
        for i in 0..=original.insts.len() {
            let inst = original.insts.get(i);
            let site = if inst.is_some() { Site::Inst(source, i) } else { Site::Term(source) };
            let r = &p.recipes[recipe];
            if f.provenance.statement(site) != Some(r.statement)
                || f.provenance.disposition(site) != Some(r.disposition)
            {
                return Err(format!("wrong semantic recipe or evidence at {site:?}"));
            }
            let origins = f.body().lookup_provenance(site).map_or(&[][..], |v| v.as_ref());
            if r.pcs != (pc..pc + origins.len())
                || !p
                    .addresses(site)
                    .is_some_and(|addresses| addresses.iter().copied().eq(origins.iter().map(|s| s.address)))
            {
                return Err(format!("lost display PC or context at {site:?}"));
            }
            pc += origins.len();
            let unmodeled = match inst {
                Some(i) => matches!(i.op, Op::Trap(TrapReason::Unimplemented)),
                None => matches!(original.term, Term::TrapExit(TrapReason::Unimplemented)),
            };
            if unmodeled {
                for address in
                    origins.iter().map(|s| s.address).chain(origins.is_empty().then_some(f.subject.entry))
                {
                    if unsupported.insert(address)
                        && !diagnostics.next().is_some_and(|d| {
                            d.function == f.subject.entry
                                && d.source == address
                                && d.target.is_none()
                                && d.kind == DiagnosticKind::UnsupportedInstruction
                        })
                    {
                        return Err(format!("missing UnsupportedInstruction diagnostic at {site:?}"));
                    }
                }
            }
            verify_recipe(f, site, r)?;
            recipe += 1;
        }
    }
    if edge != p.edges.len() || pc != p.pcs.len() || diagnostics.next().is_some() {
        return Err("extra display edge, address or diagnostic".into());
    }
    expressions(f)?;
    tree(f, witness)
}

fn verify_recipe(f: &DecompFunc, site: Site, r: &schedule::Recipe) -> Result<(), String> {
    use PlanDisposition as P;
    let valid = match &f.nodes[r.statement.0].kind {
        NodeKind::Statement { block, index, results, operands } => {
            let op = &f.body().function().blocks[block.0 as usize].insts[*index].op;
            let correct_results = r.result_count == results.len()
                || !f.strict && r.result_count == 1 && matches!(op, Op::Adc | Op::Sbb);
            let form = match &r.recovery {
                Recovery::Original => !matches!(op, Op::ReadMem(_) | Op::WriteMem(_) | Op::Fp(_)),
                Recovery::FloatingPoint(policy) => matches!(op, Op::Fp(inst) if inst.policy == *policy),
                Recovery::Capture { .. } => !f.strict && matches!(op, Op::ReadReg(..)),
                Recovery::Memory(m) => {
                    matches!(op, Op::ReadMem(a) | Op::WriteMem(a) if *a == m.access)
                        && operands.first() == Some(&m.address)
                }
                Recovery::Rewrite(rewrite) => {
                    !f.strict
                        && op.is_total_pure()
                        && (matches!(r.disposition, P::Elided(_))
                            || matches!(r.disposition, P::Summarized(SummaryKind::FpStatusUpdate))
                                == matches!(
                                    **rewrite,
                                    schedule::Rewrite::FpStatus { .. }
                                        | schedule::Rewrite::SseStatus { base: Some(_), .. }
                                ))
                }
                Recovery::Predicate(_) | Recovery::Guard(_) | Recovery::Call(_) | Recovery::Return(_) => {
                    false
                }
            };
            let evidence = match r.disposition {
                P::Summarized(SummaryKind::Frame) => {
                    matches!(op, Op::ReadMem(_) | Op::WriteMem(_) | Op::WriteReg(..))
                }
                P::Summarized(SummaryKind::FpStatusUpdate) => matches!(r.recovery, Recovery::Rewrite(_)),
                P::Summarized(SummaryKind::RetainedState) => {
                    let Some(Recovery::Call(call)) = f.display.site(Site::Term(*block)).map(|r| &r.recovery)
                    else {
                        return Err("retained state has no call recipe".into());
                    };
                    call.commits.contains(&site)
                        || call.push.as_ref().is_some_and(|p| site == p.store || site == p.sp_write)
                }
                P::Summarized(SummaryKind::ReturnJoin | SummaryKind::StructuredTransfer)
                | P::InlineGuard { .. } => false,
                P::Elided(_) => !matches!(op, Op::WriteMem(_) | Op::ReadMem(_)),
                P::Printed | P::PreservedFallback | P::FoldedInto(_) => true,
            };
            correct_results && form && evidence
        }
        NodeKind::Transfer { block, kind, operands, .. } => {
            let term = &f.body().function().blocks[block.0 as usize].term;
            let form = match &r.recovery {
                Recovery::Original => f.strict || !matches!(kind, TransferKind::Call | TransferKind::Guard),
                Recovery::Predicate(_) => {
                    !f.strict && matches!(term, Term::BranchIf { .. }) && *kind != TransferKind::Guard
                }
                Recovery::Guard(g) => *kind == TransferKind::Guard && guard(f, *block, operands, g),
                Recovery::Call(call) => !f.strict && call_recipe(f, *block, call),
                Recovery::Return(_) => {
                    !f.strict && matches!(term, Term::IndirectJump { .. } | Term::Return(_))
                }
                Recovery::FloatingPoint(_)
                | Recovery::Rewrite(_)
                | Recovery::Memory(_)
                | Recovery::Capture { .. } => false,
            };
            let evidence = match r.disposition {
                P::Summarized(SummaryKind::StructuredTransfer) => *kind == TransferKind::Jump,
                P::Summarized(SummaryKind::ReturnJoin) => {
                    matches!(term, Term::Return(_) | Term::IndirectJump { .. })
                }
                P::FoldedInto(guard) => {
                    matches!(f.provenance.disposition(guard), Some(P::InlineGuard { trap_block }) if trap_block == *block)
                }
                P::InlineGuard { .. } => *kind == TransferKind::Guard,
                P::Summarized(_) => false,
                P::Elided(_) | P::Printed | P::PreservedFallback => true,
            };
            r.result_count == 0 && form && evidence
        }
        NodeKind::Block { .. }
        | NodeKind::Function { .. }
        | NodeKind::Loop { .. }
        | NodeKind::Labels { .. } => false,
    };
    if !valid {
        return Err(format!("invalid recovery recipe at {site:?}"));
    }
    Ok(())
}

fn guard(f: &DecompFunc, block: BlockId, operands: &[ExprId], g: &schedule::GuardRecipe) -> bool {
    let Some(fault) = f.edge(g.fault) else {
        return false;
    };
    let Some(success) = f.edge(g.success) else {
        return false;
    };
    let trap = &f.body().function().blocks[fault.target.0 as usize];
    let callback = trap.insts.len().checked_sub(1).filter(|&i| trap.insts[i].op == Op::Trap(g.reason));
    let disposition = f.provenance.disposition(Site::Term(block));
    let owner = match disposition {
        Some(PlanDisposition::InlineGuard { trap_block }) => trap_block == fault.target,
        Some(PlanDisposition::Elided(_)) => {
            f.witnesses.proved_traps.get(&fault.target).is_some_and(|(b, _)| *b == block)
        }
        _ => false,
    };
    let test = match g.test {
        schedule::GuardTest::Fault { condition, trap_on_true } => {
            matches!(operands, [id] if f.expression(*id) == f.expression(condition))
                && trap_on_true == (g.fault.ordinal == 0)
        }
        schedule::GuardTest::Alignment { bytes, .. } => bytes >= 2 && bytes.is_power_of_two(),
        schedule::GuardTest::Control { register, mask, expected, .. } => {
            Some(register) == f.display.policy.fp_status && mask != 0 && expected & !mask == 0
        }
    };
    let terminal = if g.resumes {
        // Resume and bypass are distinct edges. Equal literal arguments at
        // different uses can have different ExprIds; compare the L1 operands.
        let branch = &f.body().function().blocks[block.0 as usize].term;
        callback == Some(0)
            && matches!(&trap.term, Term::Jump(resume) if branch.edges().nth(g.success.ordinal) == Some(resume))
    } else {
        matches!(trap.term, Term::TrapExit(r) if r == g.reason)
    };
    owner
        && test
        && terminal
        && g.fault.source == block
        && g.success.source == block
        && g.fault.ordinal != g.success.ordinal
        && fault.target != success.target
        && g.callback == callback.map(|i| Site::Inst(fault.target, i))
}

fn call_recipe(f: &DecompFunc, block: BlockId, call: &schedule::CallRecipe) -> bool {
    let original = &f.body().function().blocks[block.0 as usize];
    if !(matches!(original.term, Term::Call { .. }) && !call.tail
        || matches!(original.term, Term::IndirectJump { .. }) && call.tail)
    {
        return false;
    }
    let op = |site| match site {
        Site::Inst(b, i) if b == block => original.insts.get(i).map(|i| &i.op),
        Site::Inst(..) | Site::Term(_) => None,
    };
    let retained = |site| {
        f.provenance.disposition(site) == Some(PlanDisposition::Summarized(SummaryKind::RetainedState))
    };
    call.arguments.iter().all(|arg| {
        arg.assignment.is_none_or(|site| {
            matches!(op(site), Some(Op::WriteReg(reg, _)) if *reg == arg.register)
                && f.provenance.disposition(site) == Some(PlanDisposition::FoldedInto(Site::Term(block)))
        })
    }) && call.commits.is_sorted_by(|a, b| a < b)
        && call.commits.iter().all(|&s| retained(s) && matches!(op(s), Some(Op::WriteReg(..))))
        && call.push.as_ref().is_none_or(|push| {
            push.store < push.sp_write
                && retained(push.store)
                && retained(push.sp_write)
                && matches!(op(push.store), Some(Op::WriteMem(a)) if a.width.bits() == push.bits)
                && matches!(op(push.sp_write), Some(Op::WriteReg(_, w)) if w.bits() == push.bits)
                && call.commits.first().is_none_or(|s| push.sp_write < *s)
        })
}

// DFS on value definitions only. Block parameters, literals and function
// inputs are leaves. In particular a parallel backedge cannot introduce a
// recursive expression or replay an observable operation.
fn expressions(f: &DecompFunc) -> Result<(), String> {
    let p = f.display_program();
    for (&from, &to) in &p.aliases {
        if !matches!((f.expression(from), f.expression(to)), (Some(a), Some(b))
            if a.value().is_some() && a.width == b.width && !p.aliases.contains_key(&to))
        {
            return Err("invalid display alias".into());
        }
    }
    if !p.live_params.is_sorted_by(|a, b| a < b)
        || !p.live_params.iter().all(|&id| {
            matches!(
                f.expression(id).map(|e| &e.kind),
                Some(ExprKind::Value { definition: DefSite::BlockParam(_), .. })
            )
        })
    {
        return Err("invalid live parameter".into());
    }
    let mut state = vec![0u8; p.recipes.len()];
    let mut stack = Vec::new();
    for root in 0..p.recipes.len() {
        if state[root] != 0 {
            continue;
        }
        stack.push((root, false));
        while let Some((i, done)) = stack.pop() {
            if done {
                state[i] = 2;
                continue;
            }
            if state[i] == 2 {
                continue;
            }
            if state[i] == 1 {
                return Err("cyclic display recipe".into());
            }
            state[i] = 1;
            stack.push((i, true));
            let r = &p.recipes[i];
            let mut valid = true;
            let mut visit = |id| {
                let Some(expr) = f.expression(p.resolve(id)) else {
                    valid = false;
                    return;
                };
                if let ExprKind::Value { definition: DefSite::InstResult { block, inst }, .. } = expr.kind {
                    let next = p.blocks[block.0 as usize].recipes.start + inst;
                    if state[next] != 2 {
                        stack.push((next, false));
                    }
                }
            };
            if let NodeKind::Statement { operands, .. } = &f.nodes[r.statement.0].kind {
                operands.iter().copied().for_each(&mut visit);
            }
            r.recovery.visit_expressions(visit);
            if !valid {
                return Err("unknown display expression".into());
            }
        }
    }
    Ok(())
}

fn tree(f: &DecompFunc, witness: &LayoutWitness) -> Result<(), String> {
    let p = f.display_program();
    if !matches!(p.nodes.first(), Some(root) if root.kind == D::Sequence(Sequence::Root) && root.end == p.nodes.len())
    {
        return Err("missing display root".into());
    }
    let mut marks = witness.order.iter();
    let mut expect = |mark| {
        if marks.next() == Some(&mark) {
            Ok(())
        } else {
            Err(format!("reordered display control or effect: {mark:?}"))
        }
    };
    let mut stack = Vec::<usize>::new();
    let mut next = vec![0usize; p.blocks.len()];
    let mut active = None;
    let mut count = 0;
    for i in 0..=p.nodes.len() {
        while let Some(&j) = stack.last().filter(|&&j| p.nodes[j].end == i) {
            stack.pop();
            let parent = stack.last().map(|&k| p.nodes[k].kind);
            let kind = p.nodes[j].kind;
            if matches!(kind, D::Loop { .. } | D::Switch { .. })
                || matches!(kind, D::Conditional { structured: true, .. })
                    && !matches!(parent, Some(D::Sequence(Sequence::ElseIf(_))))
            {
                expect(Mark::Close)?;
            }
        }
        let Some(node) = p.nodes.get(i) else {
            break;
        };
        let parent = stack.last().map(|&j| p.nodes[j].kind);
        if node.end <= i || node.end > stack.last().map_or(p.nodes.len(), |&j| p.nodes[j].end) {
            return Err("invalid display subtree interval".into());
        }
        let kind = node.kind;
        if let Some(site) = kind.site() {
            let expected = p.recipe_id(site).ok_or("unknown display site")?;
            if node.recipe != Some(expected) {
                return Err(format!("missing or wrong display recipe at {site:?}"));
            }
            let r = &p.recipes[expected.0];
            let block = match site {
                Site::Inst(b, _) | Site::Term(b) => b,
            };
            let n = block.0 as usize;
            let offset = expected.0 - p.blocks[n].recipes.start;
            if next[n] > offset {
                return Err(format!("duplicate semantic owner at {site:?}"));
            }
            if next[n] != offset || active.is_some_and(|b| b != block) {
                return Err(format!("dropped or reordered display effect at {site:?}"));
            }
            next[n] += 1;
            count += 1;
            active = matches!(site, Site::Inst(..)).then_some(block);
            if r.owner != DisplayId(i) {
                return Err(format!("wrong display owner at {site:?}"));
            }
            if matches!(kind, D::Verbatim(_)) != f.strict || !owns(f, kind, r) {
                return Err(format!("wrong transfer polarity or site role at {site:?}"));
            }
        } else if node.recipe.is_some() {
            return Err("recipe on non-owner".into());
        }
        let mut scope = false;
        let mark = match kind {
            D::Sequence(seq) => {
                scope = true;
                match (seq, parent) {
                    (Sequence::Root, None) if i == 0 => None,
                    (Sequence::Then(id), Some(D::Conditional { first, .. })) if first == id => None,
                    (
                        Sequence::Else(id) | Sequence::ImplicitElse(id) | Sequence::ElseIf(id),
                        Some(D::Conditional { first, structured }),
                    ) if first.source == id.source && id.ordinal == 1 - first.ordinal => (structured
                        && !matches!(seq, Sequence::ImplicitElse(_)))
                    .then_some(Mark::Else(matches!(seq, Sequence::ElseIf(_)))),
                    (Sequence::Snapshot(id), Some(D::Guard { fault, .. })) if id == fault => None,
                    _ => return Err("invalid display sequence or arm polarity".into()),
                }
            }
            D::Statement(_) | D::Verbatim(Site::Inst(..)) => None,
            D::Verbatim(Site::Term(b)) => Some(Mark::Term(b, T::Explicit)),
            D::Label(b) => Some(Mark::Label(b)),
            D::Conditional { first, structured } => {
                scope = true;
                Some(if structured {
                    Mark::Conditional(first)
                } else {
                    Mark::Term(first.source, T::Explicit)
                })
            }
            D::Guard { fault, goto_success } => {
                scope = true;
                if !matches!(parent, Some(D::ReturnJoin { .. })) {
                    Some(Mark::Guard(fault.source, goto_success))
                } else {
                    None
                }
            }
            D::Loop { header, form } => {
                scope = true;
                if !matches!(form, LoopForm::While { .. })
                    && !p.nodes[i + 1..node.end].iter().find_map(|n| n.kind.site()).is_some_and(|site| {
                        match site {
                            Site::Inst(b, _) | Site::Term(b) => b == header,
                        }
                    })
                {
                    return Err("wrong display loop header".into());
                }
                Some(match form {
                    LoopForm::While { enter } => Mark::While(enter),
                    LoopForm::Endless | LoopForm::DoWhile => Mark::Loop(form == LoopForm::DoWhile),
                })
            }
            D::LoopTest { again, capture } => {
                scope = true;
                if !matches!(parent, Some(D::Loop { form: LoopForm::DoWhile, .. })) {
                    return Err("test outside loop".into());
                }
                Some(Mark::Test(again, capture))
            }
            D::Switch { context, selector } => {
                scope = true;
                Some(Mark::Switch(context, selector))
            }
            D::Case { matched, .. } => {
                scope = true;
                if !matches!(parent, Some(D::Switch { .. })) {
                    return Err("case outside switch".into());
                }
                Some(Mark::Case(matched.source))
            }
            D::Default(_) => {
                if !matches!(parent, Some(D::Switch { .. })) {
                    return Err("default outside switch".into());
                }
                scope = true;
                Some(Mark::Default)
            }
            D::Transfer { block, style: T::GuardExit } => {
                if !matches!(parent, Some(D::Sequence(Sequence::Snapshot(e))) if f.edge(e).is_some_and(|edge| edge.target == block))
                {
                    return Err("fault escaped guard snapshot".into());
                }
                None
            }
            D::Transfer { block, style: T::ReturnJoin } => {
                if !matches!(parent, Some(D::ReturnJoin { exit, .. }) if exit == block) {
                    return Err("wrong return join exit".into());
                }
                None
            }
            D::Transfer { block, style } => Some(Mark::Term(block, style)),
            D::Edge { id, action } => Some(Mark::Edge(id, action)),
            D::Break => Some(Mark::Break),
            D::Continue => Some(Mark::Continue),
            D::Join(b) => Some(Mark::Join(b)),
            D::ReturnJoin { entry, exit } => {
                scope = true;
                if p.return_join(entry) != Some(exit) || !matches!(parent, Some(D::Sequence(Sequence::Root)))
                {
                    return Err("wrong return join".into());
                }
                Some(Mark::ReturnJoin(entry, exit))
            }
        };
        if let Some(mark) = mark {
            expect(mark)?;
        }
        if scope {
            stack.push(i);
        } else if node.end != i + 1 {
            return Err("display leaf has children".into());
        }
    }
    if count != p.recipes.len() || marks.next().is_some() {
        return Err("dropped display owner or effect".into());
    }
    // All intervals are now safe to traverse, including in an external audit.
    for (i, node) in p.nodes.iter().enumerate() {
        let mut children = p.children(DisplayId(i)).map(|(_, n)| n.kind);
        if let D::Conditional { first, structured } = node.kind {
            let then = children.next();
            let otherwise = children.next();
            if then != Some(D::Sequence(Sequence::Then(first)))
                || !(matches!(
                    otherwise,
                    Some(D::Sequence(Sequence::Else(_) | Sequence::ElseIf(_) | Sequence::ImplicitElse(_)))
                ) || structured && otherwise.is_none())
                || children.next().is_some()
            {
                return Err("invalid conditional arms".into());
            }
        } else if let D::Guard { fault, .. } = node.kind {
            if children.next() != Some(D::Sequence(Sequence::Snapshot(fault))) || children.next().is_some() {
                return Err("missing guard snapshot".into());
            }
        } else if let D::Switch { .. } = node.kind {
            let mut last = None;
            for child in children {
                if let D::Case { matched, .. } = child {
                    last = Some(matched);
                }
                if let D::Default(id) = child
                    && !last.is_some_and(|e| e.source == id.source && id.ordinal == 1 - e.ordinal)
                {
                    return Err("wrong switch default polarity".into());
                }
            }
        }
    }
    Ok(())
}

fn owns(f: &DecompFunc, kind: D, r: &schedule::Recipe) -> bool {
    let NodeKind::Transfer { kind: transfer, .. } = f.nodes[r.statement.0].kind else {
        return matches!(kind, D::Statement(Site::Inst(..)) | D::Verbatim(Site::Inst(..)));
    };
    match kind {
        D::Verbatim(Site::Term(_)) => true,
        D::Transfer { .. } => !matches!(
            transfer,
            TransferKind::Branch
                | TransferKind::If { .. }
                | TransferKind::Case { .. }
                | TransferKind::While { .. }
                | TransferKind::DoWhile { .. }
                | TransferKind::Guard
        ),
        D::Conditional { first, structured } => {
            if structured {
                transfer == (TransferKind::If { inverted: first.ordinal == 1 }) && first.ordinal < 2
            } else {
                transfer == TransferKind::Branch && first.ordinal == 0
            }
        }
        D::Loop { header, form: LoopForm::While { enter } } => {
            header == enter.source
                && enter.ordinal < 2
                && transfer == (TransferKind::While { inverted: enter.ordinal == 1 })
        }
        D::LoopTest { again, .. } => {
            again.ordinal < 2 && transfer == (TransferKind::DoWhile { inverted: again.ordinal == 1 })
        }
        D::Case { matched, context, key } => {
            let negative = matches!(
                r.recovery,
                Recovery::Predicate(schedule::Predicate::Integer { operator: "!=", .. })
            );
            matched.ordinal == usize::from(negative) && transfer == (TransferKind::Case { context, key })
        }
        D::Guard { fault, .. } => matches!(&r.recovery, Recovery::Guard(g) if g.fault == fault),
        D::Sequence(_)
        | D::Label(_)
        | D::Statement(_)
        | D::Verbatim(_)
        | D::Loop { .. }
        | D::Switch { .. }
        | D::Default(_)
        | D::Edge { .. }
        | D::Break
        | D::Continue
        | D::Join(_)
        | D::ReturnJoin { .. } => false,
    }
}

pub(super) fn selection(zoom: &Zoom<'_>) -> Result<(), String> {
    let f = zoom.function();
    let mut selected = vec![false; f.blocks.len()];
    if zoom.blocks.is_empty() || !zoom.blocks.is_sorted_by(|a, b| a < b) {
        return Err("invalid zoom selection".into());
    }
    for &id in &zoom.blocks {
        let NodeKind::Block { block, .. } = f.node(id).ok_or("missing zoom block")?.kind else {
            return Err("non-block in zoom".into());
        };
        selected[block.0 as usize] = true;
    }
    let mut omitted_sites = 0;
    let mut cuts = zoom.omitted().into_iter().flat_map(|o| &o.boundary);
    for (n, b) in f.body().function().blocks.iter().enumerate() {
        if !selected[n] {
            omitted_sites += b.insts.len() + 1;
        }
        for (ordinal, edge) in b.term.edges().enumerate() {
            if selected[n] == selected[edge.block.0 as usize] {
                continue;
            }
            let source = BlockId(n as u32);
            if !cuts.next().is_some_and(|cut| {
                cut.from == source
                    && cut.ordinal == ordinal
                    && f.edge(EdgeId { source, ordinal }) == Some(cut.edge)
            }) {
                return Err("wrong zoom boundary or parallel bindings".into());
            }
        }
    }
    let omitted = f.blocks.len() - zoom.blocks.len();
    if zoom.entry_omitted == selected[0]
        || cuts.next().is_some()
        || zoom.omitted().map(|o| (o.blocks, o.sites)) != (omitted != 0).then_some((omitted, omitted_sites))
    {
        return Err("selection omission is not an evidence elision".into());
    }
    Ok(())
}
