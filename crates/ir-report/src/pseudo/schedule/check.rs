//! Independent schedule/semantic relation. The only layout authority is the
//! borrowed plan's original order and edge choices, not a second display tree.
use std::{collections::BTreeSet, ops::Range, sync::Arc};

use ir_analysis::{discover::DiagnosticKind, extract::destination};
use ir_core::{
    ast::{BlockId, Edge, Endian, Op, Operand, Term, TrapReason},
    provenance::Site,
    verified::DefSite,
};

use crate::pseudo::{
    DecompFunc, ExprId, ExprKind, NodeKind, PlanDisposition, ProofCompleteness, SummaryKind, TransferKind,
    Zoom,
    plan::{PseudoPlan, Statement, Step},
    schedule::{
        self, DisplayId, DisplayKind as D, EdgeAction, EdgeId, LoopForm, RecipeId, Recovery, Sequence,
        TransferStyle as T,
    },
};

/// The region planner chooses a legal *listing* order, which need not be block
/// number order. One mark per nonempty run fixes its position between control
/// boundaries. L1 determines every instruction within the run.
#[derive(Debug, Eq, PartialEq)]
enum Mark {
    Label(BlockId),
    Instructions(BlockId),
    Term(BlockId, T),
    Guard(BlockId, bool),
    Conditional(EdgeId),
    Else(bool),
    Switch(Option<ExprId>, ExprId),
    Case(BlockId, Option<u64>, u64),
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
    // Each balanced enter/exit pair in the plan expansion, in closing order.
    // Both positions matter: a last child can close at the same cursor as
    // its parent, and one plan Close may unwind several nested scopes.
    scopes: Vec<Range<usize>>,
    // Sparse, in canonical site order. Full-width constants, annotations and
    // ABI vectors are shared immutably, not hashed, serialized or deep-copied.
    choices: Vec<(RecipeId, Recovery)>,
    projection: Arc<schedule::ExpressionProjection>,
    // All other recipes must retain the full L1 result count.
    shortened: Vec<RecipeId>,
    strict: bool,
    unobserved_immutable_reads: bool,
    fp_status: Option<ir_core::ast::RegId>,
    effects_error: Option<Box<str>>,
    completeness: ProofCompleteness,
}

// L1 already determines original operations, raw accesses and FP policy. For
// everything else the borrowed planner, not the presentation, chooses the
// complete payload (including operand IDs, polarity and ordered ABI roles).
fn planned(choice: &Recovery) -> Option<&Recovery> {
    match choice {
        Recovery::Original | Recovery::FloatingPoint(_) => None,
        Recovery::Memory(m)
            if m.form == schedule::AddressForm::Original && m.field.is_none() && m.array_note.is_none()
                && m.discharge.is_none() =>
        {
            None
        }
        Recovery::Memory(_)
        | Recovery::Capture { .. }
        | Recovery::Rewrite(_)
        | Recovery::Predicate(_)
        | Recovery::Guard(_)
        | Recovery::Call(_)
        | Recovery::Return(_) => Some(choice),
    }
}

impl LayoutWitness {
    pub(in crate::pseudo) fn close_scope(&mut self, span: Range<usize>) {
        self.scopes.push(span);
    }

    pub(in crate::pseudo) fn bind(
        &mut self,
        id: RecipeId,
        row: Option<&Statement<'_>>,
        choice: Recovery,
    ) -> Recovery {
        if row.is_some_and(|r| r.result_count < r.inst.results.len()) {
            self.shortened.push(id);
        }
        if let Some(selected) = planned(&choice) {
            self.choices.push((id, selected.clone()));
        }
        choice
    }

    pub(in crate::pseudo) fn capture(
        plan: &PseudoPlan<'_>,
        edge: impl Fn(&Edge) -> EdgeId,
        expr: impl Fn(&Operand) -> ExprId,
        projection: Arc<schedule::ExpressionProjection>,
    ) -> Self {
        let mut order = Vec::with_capacity(plan.layout.len());
        let b = |n: usize| BlockId(n as u32);
        let branch = |n, inverted: bool| EdgeId { source: b(n), ordinal: usize::from(inverted) };
        // A folded else-if, later case or pre-test loop can omit its explicit
        // Instructions step. Its hidden definitions then precede the test.
        let mut last_run = None;
        let mut run = |order: &mut Vec<Mark>, n: usize| {
            if last_run != Some(n) && !plan.statements[n].is_empty() {
                order.push(Mark::Instructions(b(n)));
                last_run = Some(n);
            }
        };
        for &step in &plan.layout {
            let event = match step {
                Step::Label(n) => Mark::Label(b(n)),
                Step::Block(n) | Step::Instructions(n) => {
                    if matches!(step, Step::Block(..)) {
                        order.push(Mark::Label(b(n)));
                    }
                    run(&mut order, n);
                    continue;
                }
                Step::Term(n) if plan.guards[n].is_some() => Mark::Guard(b(n), true),
                Step::Term(n) => Mark::Term(b(n), T::Explicit),
                Step::Guard(n) => Mark::Guard(b(n), false),
                Step::Call(n) => Mark::Term(b(n), T::Call),
                Step::Linear { n, bind } => Mark::Term(b(n), if bind { T::Bind } else { T::Fallthrough }),
                Step::Preheader(n) => Mark::Term(b(n), T::Preheader),
                Step::Bind(e, site) | Step::Goto(e, site) => {
                    if let Some(Site::Term(block)) = site {
                        order.push(Mark::Term(block, T::Fallthrough));
                    }
                    Mark::Edge(
                        edge(e),
                        if matches!(step, Step::Bind(..)) { EdgeAction::Bind } else { EdgeAction::Goto },
                    )
                }
                Step::Join(n) => Mark::Join(b(n)),
                Step::If(n, inverted) => {
                    run(&mut order, n);
                    Mark::Conditional(branch(n, inverted))
                }
                Step::ElseIf => Mark::Else(true),
                Step::Else => Mark::Else(false),
                Step::Close | Step::Continue => Mark::Close,
                Step::Switch((ctx, selector)) => Mark::Switch(ctx.map(&expr), expr(selector)),
                Step::Case(n, (context, key)) => {
                    run(&mut order, n);
                    Mark::Case(b(n), context, key)
                }
                Step::Default => Mark::Default,
                Step::Break => Mark::Break,
                Step::While(n, inverted) => {
                    run(&mut order, n);
                    Mark::While(branch(n, inverted))
                }
                Step::Loop | Step::Do => Mark::Loop(matches!(step, Step::Do)),
                Step::LoopTest(n, inverted) => Mark::Test(branch(n, inverted), true),
                Step::DoWhile(n, inverted, jump) => {
                    order.push(Mark::Test(branch(n, inverted), false));
                    if let Some(j) = jump {
                        order.push(Mark::Term(b(j), T::SplitBackedge));
                    }
                    Mark::Close
                }
                Step::Backedge => Mark::Continue,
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
            scopes: Vec::new(),
            choices: Vec::new(),
            projection,
            shortened: Vec::new(),
            strict: plan.opts.strict,
            unobserved_immutable_reads: !plan.opts.strict && plan.opts.assume_unobserved_immutable_reads,
            fp_status: plan.status_model.map(|m| m.reg),
            effects_error: plan.effects_error.map(Into::into),
            completeness: plan
                .sat_proofs()
                .map_or(ProofCompleteness::Unknown, |p| p.effective_authority().completeness),
        }
    }
}

pub(super) fn schedule(f: &DecompFunc, witness: &LayoutWitness, abi: &arch_common::Abi<'_>) -> Result<(), String> {
    let p = f.display_program();
    let policy = p.policy();
    if f.strict != witness.strict
        || policy.strict != f.strict
        || policy.memory != f.body().observation().memory()
        || policy.frame != f.witnesses.frame
        || policy.mxcsr != f.subject.mxcsr
        || policy.aligned_loads != f.subject.assume_aligned_loads
        || policy.unobserved_immutable_reads != witness.unobserved_immutable_reads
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
    let mut choices = witness.choices.iter().peekable();
    let mut shortened_rows = witness.shortened.iter().copied().peekable();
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
            let shortened = shortened_rows.next_if_eq(&RecipeId(recipe)).is_some();
            verify_recipe(f, site, r, shortened, abi)?;
            let expected = choices.next_if(|(id, _)| id.0 == recipe).map(|(_, choice)| choice);
            if planned(&r.recovery) != expected {
                return Err(format!("wrong recovery payload at {site:?}"));
            }
            recipe += 1;
        }
    }
    if choices.next().is_some() || shortened_rows.next().is_some() {
        return Err("unclaimed plan recovery".into());
    }
    if edge != p.edges.len() || pc != p.pcs.len() || diagnostics.next().is_some() {
        return Err("extra display edge, address or diagnostic".into());
    }
    expressions(f, witness)?;
    tree(f, witness)
}

fn verify_recipe(
    f: &DecompFunc, site: Site, r: &schedule::Recipe, shortened: bool, abi: &arch_common::Abi<'_>,
) -> Result<(), String> {
    use PlanDisposition as P;
    let valid = match &f.nodes[r.statement.0].kind {
        NodeKind::Statement { block, index, results, operands } => {
            let op = &f.body().function().blocks[block.0 as usize].insts[*index].op;
            let correct_results = if shortened {
                !f.strict && matches!((r.result_count, op), (1, Op::Adc | Op::Sbb) | (0, Op::ReadMem(_)))
            } else {
                r.result_count == results.len()
            };
            let form = match &r.recovery {
                Recovery::Original => !matches!(op, Op::ReadMem(_) | Op::WriteMem(_) | Op::Fp(_)),
                Recovery::FloatingPoint(policy) => matches!(op, Op::Fp(inst) if inst.policy == *policy),
                Recovery::Capture { entry, stack } => {
                    !f.strict
                        && (entry.is_some() || stack.is_some())
                        && entry.is_none_or(|reg| abi.is_arg_register(reg))
                        && matches!(op, Op::ReadReg(reg, width) if stack.is_none()
                            || (*reg == abi.stack_pointer && *width == abi.pointer_width))
                }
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
                    call.commits.binary_search(&site).is_ok()
                        || call.push.as_ref().is_some_and(|p| site == p.store || site == p.sp_write)
                }
                P::Summarized(SummaryKind::ReturnJoin | SummaryKind::StructuredTransfer)
                | P::InlineGuard { .. } => false,
                P::Elided(crate::pseudo::ElisionReason::ImmutableRead) => {
                    let Recovery::Memory(m) = &r.recovery else { return Err("immutable read without memory recipe".into()); };
                    let Some(w) = &m.discharge else { return Err("missing immutable read witness".into()); };
                    let policy = f.body().observation();
                    let bytes = u64::from(m.access.width.bits() / 8);
                    let literal = match &f.expressions[m.address.0].kind {
                        ExprKind::Literal(k) => Some(k),
                        ExprKind::Value { definition: DefSite::InstResult { block, inst }, .. } => {
                            if let Op::Const(k) = &f.body().function().blocks[block.0 as usize].insts[*inst].op {
                                Some(k)
                            } else { None }
                        }
                        _ => None,
                    };
                    !f.strict && matches!(op, Op::ReadMem(_))
                        && literal.is_some_and(|k| k.width() == abi.pointer_width && k.low_u64() == w.address)
                        && w.word.width() == m.access.width
                        && w.address.is_multiple_of(bytes) && w.address.is_multiple_of(u64::from(m.access.align))
                        && w.address.checked_sub(w.mapped_start).and_then(|d| d.checked_add(bytes)).is_some_and(|end| end <= w.mapped_length)
                        && (!w.assumed || f.display.policy().unobserved_immutable_reads)
                        && crate::pseudo::immutable::ordinary(policy, w.assumed)
                }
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
                Recovery::Call(call) => !f.strict && call_recipe(f, *block, call, abi),
                Recovery::Return(lanes) => {
                    !f.strict
                        && matches!(term, Term::IndirectJump { .. } | Term::Return(_))
                        && lanes.iter().all(|lane| match *lane {
                            schedule::ReturnLane::Value(id) => f.expression(id).is_some(),
                            schedule::ReturnLane::State(reg, id) => abi.all_result_registers_with_companions().any(|r| r == reg)
                                && (lanes.len() > 1 || matches!(abi.return_address, arch_common::ReturnAddress::Interwork { .. }))
                                && id.is_none_or(|id| f.expression(id).is_some()),
                            schedule::ReturnLane::Register(reg, _) => abi
                                .all_result_registers_with_companions()
                                .any(|r| r == reg),
                        })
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

fn call_recipe(f: &DecompFunc, block: BlockId, call: &schedule::CallRecipe, abi: &arch_common::Abi<'_>) -> bool {
    let original = &f.body().function().blocks[block.0 as usize];
    if !(matches!(original.term, Term::Call { .. }) && !call.tail
        || matches!(original.term, Term::IndirectJump { .. }) && call.tail)
        || destination(&original.term).is_some_and(|target| call.target != Some(target))
    {
        return false;
    }
    let inst = |site| match site {
        Site::Inst(b, i) if b == block => original.insts.get(i),
        Site::Inst(..) | Site::Term(_) => None,
    };
    let op = |site| inst(site).map(|i| &i.op);
    let retained = |site| {
        f.provenance.disposition(site) == Some(PlanDisposition::Summarized(SummaryKind::RetainedState))
    };
    call.arguments.iter().all(|arg| {
        arg.entry.is_none_or(|reg| abi.is_arg_register(reg))
            && arg.assignment.is_none_or(|site| {
                matches!(op(site), Some(Op::WriteReg(reg, _)) if *reg == arg.register)
                    && f.provenance.disposition(site) == Some(PlanDisposition::FoldedInto(Site::Term(block)))
            })
    }) && call.commits.is_sorted_by(|a, b| a < b)
        && call.commits.iter().all(|&s| retained(s) && matches!(op(s), Some(Op::WriteReg(..))))
        && call.push.as_ref().is_none_or(|push| {
            let Some(store) = inst(push.store) else { return false };
            let Some(sp) = inst(push.sp_write) else { return false };
            let origin = |site| f.body().lookup_provenance(site).and_then(|bundle| bundle.first());
            let Some(source) = origin(Site::Term(block)) else { return false };
            !call.tail
                && push.store < push.sp_write
                && retained(push.store)
                && retained(push.sp_write)
                && push.bits == abi.pointer_width.bits()
                && matches!(store.op, Op::WriteMem(a) if a.width == abi.pointer_width
                    && a.endian == Endian::Little && a.align == 1)
                && sp.op == Op::WriteReg(abi.stack_pointer, abi.pointer_width)
                && store.args[0] == sp.args[0]
                && !source.bytes.is_empty()
                && source.address.pc.checked_add(source.bytes.len() as u64) == Some(push.return_pc)
                && origin(push.store) == Some(source)
                && origin(push.sp_write).is_none_or(|other| other == source)
                && call.commits.first().is_none_or(|s| push.sp_write < *s)
        })
}

// DFS on value definitions only. Block parameters, literals and function
// inputs are leaves. In particular a parallel backedge cannot introduce a
// recursive expression or replay an observable operation.
fn expressions(f: &DecompFunc, witness: &LayoutWitness) -> Result<(), String> {
    let p = f.display_program();
    if p.projection != witness.projection {
        return Err("display aliases or live parameters differ from plan".into());
    }
    let schedule::ExpressionProjection { aliases, live_params } = p.projection.as_ref();
    for (&from, &to) in aliases {
        if !matches!((f.expression(from), f.expression(to)), (Some(a), Some(b))
            if a.value().is_some() && a.width == b.width && !aliases.contains_key(&to))
        {
            return Err("invalid display alias".into());
        }
    }
    if !live_params.is_sorted_by(|a, b| a < b)
        || !live_params.iter().all(|&id| {
            matches!(
                f.expression(id).map(|e| &e.kind),
                Some(ExprKind::Value { definition: DefSite::BlockParam(_), .. })
            )
        })
    {
        return Err("invalid live parameter".into());
    }
    // Switch operands belong to the region, not to an owning recipe. Their
    // defining instructions are covered by the same full-arena DFS below.
    for node in &p.nodes {
        if let D::Switch { context, selector } = node.kind
            && context.into_iter().chain([selector]).any(|id| f.expression(p.resolve(id)).is_none())
        {
            return Err("unknown switch expression".into());
        }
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
    let mut scopes = witness.scopes.iter();
    let mut expect = |mark| {
        if marks.next() == Some(&mark) {
            Ok(())
        } else {
            Err(format!("reordered display control or effect: {mark:?}"))
        }
    };
    let mut corridors = p
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(n, range)| range.return_join.map(|exit| (BlockId(n as u32), exit)));
    let mut stack = Vec::<usize>::new();
    let mut next = vec![0usize; p.blocks.len()];
    let mut active = None;
    let mut run_end = 0;
    let mut count = 0;
    for i in 0..=p.nodes.len() {
        while let Some(&j) = stack.last().filter(|&&j| p.nodes[j].end == i) {
            stack.pop();
            // A legal preorder alone cannot distinguish a shared successor
            // from the last child of an arm. Replay every exit, even those
            // without a textual close (raw branches, snapshots, cases, ...).
            if scopes.next() != Some(&(j..i)) {
                return Err(format!("wrong display scope boundary at {j}..{i}"));
            }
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
        let parent_end = stack.last().map_or(p.nodes.len(), |&j| p.nodes[j].end);
        if node.end <= i || node.end > parent_end {
            return Err("invalid display subtree interval".into());
        }
        let kind = node.kind;
        let site = kind.site();
        if i < run_end && !matches!(site, Some(Site::Inst(..))) {
            return Err("dropped or split display instruction run".into());
        }
        if let Some(site) = site {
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
            if let Site::Inst(block, 0) = site {
                run_end = i + p.blocks[n].recipes.len() - 1;
                if run_end > parent_end {
                    return Err("display instruction run crossed an arm boundary".into());
                }
                // Synthetic snapshots and return corridors have no layout
                // steps. Their block placement follows the verified edge.
                match parent {
                    Some(D::Sequence(Sequence::Snapshot(id))) => {
                        if f.edge(id).is_none_or(|edge| edge.target != block) {
                            return Err("wrong guard snapshot instruction block".into());
                        }
                    }
                    Some(D::ReturnJoin { .. }) => {}
                    _ => expect(Mark::Instructions(block))?,
                }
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
                    ) if first.source == id.source
                        && id.ordinal == 1 - first.ordinal
                        && (structured || matches!(seq, Sequence::Else(_))) =>
                    {
                        (structured && !matches!(seq, Sequence::ImplicitElse(_)))
                            .then_some(Mark::Else(matches!(seq, Sequence::ElseIf(_))))
                    }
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
            D::Case { matched, context, key } => {
                scope = true;
                if !matches!(parent, Some(D::Switch { .. })) {
                    return Err("case outside switch".into());
                }
                Some(Mark::Case(matched.source, context, key))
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
                if corridors.next() != Some((entry, exit))
                    || !matches!(parent, Some(D::Sequence(Sequence::Root)))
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
    if scopes.next().is_some() {
        return Err("missing display scope boundary".into());
    }
    if corridors.next().is_some() {
        return Err("extra return join metadata".into());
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
        } else if let D::ReturnJoin { entry, exit } = node.kind {
            verify_corridor(f, entry, exit, children)?;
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

// A return corridor has no standalone layout marks for its guards. Follow
// success edges in the checked L1 transfer table, not physical block order.
fn verify_corridor(
    f: &DecompFunc,
    entry: BlockId,
    exit: BlockId,
    mut children: impl Iterator<Item = D>,
) -> Result<(), String> {
    let mut next = entry;
    while let Some(child) = children.next() {
        if matches!(child, D::Statement(Site::Inst(b, _)) if b == next) {
            continue;
        }
        if next == exit
            && child == (D::Transfer { block: exit, style: T::ReturnJoin })
            && children.next().is_none()
        {
            return Ok(());
        }
        let D::Guard { fault, goto_success: false } = child else {
            return Err("wrong return corridor chain or fallthrough".into());
        };
        let recipe = f.display.site(Site::Term(next)).ok_or("missing return corridor guard")?;
        let Recovery::Guard(g) = &recipe.recovery else { return Err("wrong return corridor guard".into()) };
        let trap = f.edge(fault).ok_or("missing corridor fault")?.target;
        let success = f.edge(g.success).ok_or("missing corridor success")?;
        if next == exit
            || fault.source != next
            || !matches!(recipe.disposition, PlanDisposition::Elided(_))
            || f.witnesses.proved_traps.get(&trap) != Some(&(next, recipe.disposition))
            || !success.bindings.is_empty()
        {
            return Err("wrong or unproved return corridor guard".into());
        }
        next = success.target;
    }
    Err("missing return corridor exit".into())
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
    let omitted = f.blocks.len() - zoom.blocks.len();
    // Reconstruct from checked SSA uses, independently of project(), the
    // predecessor cache and the supplied boundary. Function params live at
    // entry. Literal uses and destination parameters are not external defs.
    let mut external = BTreeSet::new();
    let mut import = |id: ExprId| {
        if let ExprKind::Value { definition, .. } = f.expressions[id.0].kind {
            let from = match definition {
                DefSite::FunctionParam => 0,
                DefSite::BlockParam(b) | DefSite::InstResult { block: b, .. } => b.0 as usize,
            };
            if !selected[from] {
                external.insert(id);
            }
        }
    };
    let mut require = |id| {
        import(id);
        if let ExprKind::Value { definition: DefSite::InstResult { block, .. }, .. } = f.expressions[id.0].kind
            && selected[block.0 as usize]
            && f.display.resolve(id) != id
        {
            import(f.display.resolve(id));
        }
    };
    let mut omitted_sites = 0;
    let mut cuts = zoom.omitted().into_iter().flat_map(|o| &o.boundary);
    for (n, b) in f.body().function().blocks.iter().enumerate() {
        if !selected[n] {
            omitted_sites += b.insts.len() + 1;
        } else if omitted != 0 {
            for recipe in &f.display.recipes[f.display.blocks[n].recipes.clone()] {
                if let NodeKind::Statement { operands, .. } | NodeKind::Transfer { operands, .. } =
                    &f.nodes[recipe.statement.0].kind
                {
                    operands.iter().copied().for_each(&mut require);
                    if matches!(f.nodes[recipe.statement.0].kind, NodeKind::Statement { .. }) {
                        recipe.recovery.visit_expressions(&mut require);
                    }
                }
            }
        }
        for (ordinal, edge) in b.term.edges().enumerate() {
            let to = selected[edge.block.0 as usize];
            if omitted == 0 || !(selected[n] || to) {
                continue;
            }
            let source = BlockId(n as u32);
            let semantic = f.edge(EdgeId { source, ordinal }).ok_or("missing zoom transfer")?;
            for binding in &semantic.bindings {
                require(binding.argument);
            }
            if selected[n] != to
                && !cuts
                    .next()
                    .is_some_and(|cut| cut.from == source && cut.ordinal == ordinal && semantic == cut.edge)
            {
                return Err("wrong zoom boundary or parallel bindings".into());
            }
        }
    }
    if !external.into_iter().eq(zoom.external_defs.iter().copied()) {
        return Err("missing or forged zoom external definitions".into());
    }
    if zoom.entry_omitted == selected[0]
        || cuts.next().is_some()
        || zoom.omitted().map(|o| (o.blocks, o.sites)) != (omitted != 0).then_some((omitted, omitted_sites))
    {
        return Err("selection omission is not an evidence elision".into());
    }
    Ok(())
}
