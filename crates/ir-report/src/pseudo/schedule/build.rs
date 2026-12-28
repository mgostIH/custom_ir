//! Freeze borrowed plan selections. No recovery or CFG matching runs here.
use std::collections::{BTreeSet, HashMap};

use ir_analysis::discover::DiagnosticKind;
use ir_core::ast::{Edge, Op, Operand, Term, ValueId};

use super::*;
use crate::pseudo::{
    DecompExpr, DecompNode, ExprKind, NodeKind, ProvenanceMap,
    mechanics::ReturnValue,
    plan::{FieldLabel, MemoryAddress, PseudoPlan, Step, expr},
    predicate::Guard,
    status::{SseDenormal, SseStatus},
    verify::LayoutWitness,
};

// Pointer identity is used only while the original edges are borrowed. In
// particular, even two *equal* edges have different ordinals. No address or
// hash-table iteration order escapes into the arenas.
struct Refs<'a> {
    values: &'a HashMap<ValueId, ExprId>,
    literals: HashMap<&'a Bits, ExprId>,
    edges: HashMap<*const Edge, EdgeId>,
}

fn block(n: usize) -> BlockId {
    BlockId(n as u32)
}

impl Refs<'_> {
    fn expr(&self, arg: &Operand) -> ExprId {
        match arg {
            Operand::Value(id) => self.values[id],
            Operand::Imm(bits) => self.literals[bits],
        }
    }

    fn edge(&self, edge: &Edge) -> EdgeId {
        self.edges[&std::ptr::from_ref(edge)]
    }

    fn rewrite(&self, rewrite: &expr::Rewrite<'_>) -> Rewrite {
        use expr::Rewrite as R;
        let id = |arg: &Operand| self.expr(arg);
        let sse = |base, status: SseStatus<'_>| Rewrite::SseStatus {
            base,
            flags: id(status.flags),
            denormal: match status.denormal {
                SseDenormal::None => Denormal::None,
                SseDenormal::Always => Denormal::Always,
                SseDenormal::Other(a) => Denormal::Other(id(a)),
                SseDenormal::One(f, a) => Denormal::One(f, id(a)),
                SseDenormal::Two(f, a, b) => Denormal::Two(f, id(a), id(b)),
            },
        };
        match rewrite {
            R::Slice { base, lo, take, signed } => Rewrite::Slice { base: id(base), lo: *lo, take: *take, signed: *signed },
            R::Binary(op, a, b) => Rewrite::Binary(*op, id(a), id(b)),
            R::Broadcast(a) => Rewrite::Broadcast(id(a)),
            R::EqMask(a, b, lane) => Rewrite::EqMask(id(a), id(b), *lane),
            R::HighBits(a, lane) => Rewrite::HighBits(id(a), *lane),
            R::Multiply(a, k) => Rewrite::Multiply(id(a), k.clone()),
            R::BorrowMask { condition, nonzero } => {
                Rewrite::BorrowMask { condition: id(condition), nonzero: *nonzero }
            }
            R::SignedZero(a, op) => Rewrite::SignedZero(id(a), op),
            R::Extend { base, bits, signed } => {
                Rewrite::Extend { base: id(base), bits: *bits, signed: *signed }
            }
            R::Offset { base, sext, delta } => {
                Rewrite::Offset { base: id(base), sext: *sext, delta: delta.clone() }
            }
            R::Literal(k) => Rewrite::Literal(k.clone()),
            R::Rounding(a) => Rewrite::Rounding(id(a)),
            R::FpStatus(u) => Rewrite::FpStatus {
                base: id(u.base),
                flags: id(u.flags),
                trap: id(u.trap),
                condition: u.condition.map(id),
            },
            R::SseStatus(status) => sse(None, *status),
            R::SseComplete(c) => sse(Some(id(c.base)), c.status),
            R::InsertLow { base, value, bits } => {
                Rewrite::InsertLow { base: id(base), value: id(value), bits: *bits }
            }
            R::EntryStack(offset) => Rewrite::EntryStack(*offset),
        }
    }

    fn instruction(&self, plan: &PseudoPlan<'_>, site: Site, node: &DecompNode) -> Recovery {
        if let Some(view) = plan.accesses.get(&site) {
            let NodeKind::Statement { operands, .. } = &node.kind else { unreachable!() };
            return Recovery::Memory(Arc::new(MemoryRecipe {
                access: view.access,
                address: operands[0],
                form: match plan.addresses.get(&site) {
                    None => AddressForm::Original,
                    Some(MemoryAddress::Indexed(index, address)) => AddressForm::Indexed { index: self.expr(index), address: *address },
                    Some(MemoryAddress::Local(o)) => AddressForm::Local(*o),
                    Some(MemoryAddress::Stack(o)) => AddressForm::Stack(*o),
                    Some(MemoryAddress::Field(base, offset)) => {
                        AddressForm::Field { base: self.expr(base), offset: *offset }
                    }
                },
                field: view.field.as_ref().map(field),
                array_note: view.array_note.as_deref().map(Into::into),
                discharge: plan.immutable_reads.get(&site).filter(|_| {
                    let Site::Inst(b, i) = site else { unreachable!() };
                    plan.statements[b.0 as usize][i].disposition == PlanDisposition::Elided(crate::pseudo::ElisionReason::ImmutableRead)
                }).cloned(),
            }));
        }
        if let Some(rewrite) = plan.rewrites.get(&site) {
            return Recovery::Rewrite(Arc::new(self.rewrite(rewrite)));
        }
        let Site::Inst(b, i) = site else { unreachable!() };
        let inst = plan.statements[b.0 as usize][i].inst;
        if let Op::Fp(fp) = inst.op {
            return Recovery::FloatingPoint(fp.policy);
        }
        if !plan.opts.strict && matches!(inst.op, Op::ReadReg(..)) {
            let stack = plan.stack_reads.get(&inst.results[0].id).copied();
            let entry = plan.param_origin(inst, site);
            if entry.is_some() || stack.is_some() {
                return Recovery::Capture { entry, stack };
            }
        }
        Recovery::Original
    }

    fn transfer(&self, plan: &PseudoPlan<'_>, n: usize) -> Recovery {
        if plan.opts.strict {
            return Recovery::Original;
        }
        if let Some((guard, trap, go, callback)) = plan.guards[n] {
            let test = match guard {
                Guard::Alignment { ptr, bytes, .. } => {
                    GuardTest::Alignment { pointer: self.expr(ptr), bytes }
                }
                Guard::ControlState { capture, origin, model, mask, expected, .. } => GuardTest::Control {
                    register: model.reg,
                    capture: self.expr(capture),
                    origin: self.expr(origin),
                    mask,
                    expected,
                },
                Guard::Fault { cond, trap_on_true } => {
                    GuardTest::Fault { condition: self.expr(cond), trap_on_true }
                }
            };
            let fault = &plan.body.blocks[trap.block.0 as usize];
            let (reason, resumes) = if let Term::TrapExit(reason) = fault.term {
                (reason, false)
            } else {
                let Op::Trap(reason) = fault.insts[callback.expect("resuming trap")].op else {
                    unreachable!()
                };
                (reason, true)
            };
            return Recovery::Guard(Arc::new(GuardRecipe {
                test,
                fault: self.edge(trap),
                success: self.edge(go),
                reason,
                callback: callback.map(|i| Site::Inst(trap.block, i)),
                resumes,
            }));
        }
        if let Some(p) = plan.comparisons[n] {
            return Recovery::Predicate(Predicate::Integer {
                lhs: self.expr(p.lhs),
                rhs: self.expr(p.rhs),
                operator: p.operator().expect("recognized predicate"),
                signed: p.signed(),
                test: p.test,
            });
        }
        if let Some(p) = plan.fp_comparisons[n] {
            return Recovery::Predicate(Predicate::Float {
                lhs: self.expr(p.lhs),
                rhs: self.expr(p.rhs),
                format: p.format,
                mask: p.mask,
            });
        }
        if let Some(lanes) = &plan.mechanics.returns[n] {
            return Recovery::Return(
                lanes
                    .iter()
                    .map(|lane| match *lane {
                        ReturnValue::Expr(arg) => ReturnLane::Value(self.expr(arg)),
                        ReturnValue::State(r, arg) => ReturnLane::State(r, plan.values.width(arg), Some(self.expr(arg))),
                        ReturnValue::Reg(r, w) if lanes.len() > 1 || plan.input.isa == "gba"
                            && matches!(plan.input.abi.return_address, arch_common::ReturnAddress::Interwork { .. }) =>
                            ReturnLane::State(r, w, None),
                        ReturnValue::Reg(r, w) => ReturnLane::Register(r, w),
                    })
                    .collect(),
            );
        }
        let tail = plan.mechanics.tails[n];
        if !tail && !matches!(plan.body.blocks[n].term, Term::Call { .. }) {
            return Recovery::Original;
        }
        let args = &plan.call_args[n];
        let retained = plan.retained_summaries.get(n).and_then(Option::as_ref);
        Recovery::Call(Arc::new(CallRecipe {
            target: args.target,
            known: args.known,
            tail,
            dispatch: plan.dispatches.get(&n).map(|d| Dispatch {
                base: self.expr(d.base),
                vptr: d.vptr,
                offset: d.offset,
                field: d.field.as_ref().map(field),
                inline: d.inline,
            }),
            arguments: args
                .regs
                .iter()
                .map(|a| Argument {
                    register: a.reg,
                    entry: a.entry,
                    assignment: a.assignment.map(|i| Site::Inst(block(n), i)),
                })
                .collect(),
            results: args.outputs.as_slice().into(),
            stack: plan.mechanics.call_stack[n].map(|(base, offset)| (self.expr(base), offset)),
            push: retained.and_then(|s| s.push.as_ref()).map(|p| ReturnPush {
                store: p.site,
                sp_write: p.sp_site,
                bits: p.bits,
                return_pc: p.return_pc,
            }),
            commits: retained.into_iter().flat_map(|s| s.writes.iter().map(|w| w.0)).collect(),
        }))
    }
}

fn field(f: &FieldLabel<'_>) -> Field {
    Field {
        name: f.name.as_ref().into(),
        ty: f.ty.map(Into::into),
        evidence: f.evidence,
        alternatives: f.alternatives.as_deref().map(Into::into),
    }
}

impl DisplayProgram {
    pub(in crate::pseudo) fn compile(
        plan: &PseudoPlan<'_>,
        provenance: &ProvenanceMap,
        nodes: &[DecompNode],
        expressions: &[DecompExpr],
        values: &HashMap<ValueId, ExprId>,
        diagnostics: &[Diagnostic],
    ) -> Result<(Self, LayoutWitness), String> {
        let mut refs = Refs { values, literals: HashMap::new(), edges: HashMap::new() };
        for (i, expr) in expressions.iter().enumerate() {
            if let ExprKind::Literal(bits) = &expr.kind {
                refs.literals.entry(bits).or_insert(ExprId(i));
            }
        }
        // Capture the plan's control and recovery decisions before constructing
        // display owners. Only the original ordinal distinguishes equal edges.
        for (n, b) in plan.body.blocks.iter().enumerate() {
            for (ordinal, edge) in b.term.edges().enumerate() {
                refs.edges.insert(std::ptr::from_ref(edge), EdgeId { source: block(n), ordinal });
            }
        }
        let projection = Arc::new(ExpressionProjection {
            aliases: plan.aliases.iter().map(|(id, arg)| (values[id], refs.expr(arg))).collect(),
            live_params: plan
                .body
                .blocks
                .iter()
                .flat_map(|b| &b.params)
                .filter(|p| plan.opts.strict || plan.live_params.contains(&p.id))
                .map(|p| values[&p.id])
                .collect(),
        });
        let mut witness =
            LayoutWitness::capture(plan, |e| refs.edge(e), |op| refs.expr(op), Arc::clone(&projection));
        let count = provenance.sites.len();
        let mut program = Self {
            nodes: Vec::with_capacity(count + plan.layout.len()),
            blocks: Vec::with_capacity(plan.body.blocks.len()),
            recipes: Vec::with_capacity(count),
            edges: Vec::new(),
            pcs: Vec::with_capacity(count),
            projection,
            policy: Policy {
                strict: plan.opts.strict,
                infix: plan.opts.infix,
                verbose: plan.opts.verbose,
                memory: plan.input.memory,
                frame: plan.input.frame,
                aligned_loads: plan.input.supplements.assume_aligned_loads,
                unobserved_immutable_reads: !plan.opts.strict && plan.opts.assume_unobserved_immutable_reads,
                mxcsr: plan.input.supplements.assume_default_mxcsr,
                fp_status: plan.status_model.map(|m| m.reg),
                proof_completeness: plan
                    .sat_proofs()
                    .map_or(ProofCompleteness::Unknown, |p| p.effective_authority().completeness),
            },
            diagnostics: diagnostics.iter().filter(|d| d.function == plan.entry).cloned().collect(),
            effects_error: plan.effects_error.map(Into::into),
        };
        let mut unsupported: BTreeSet<_> = program
            .diagnostics
            .iter()
            .filter(|d| d.kind == DiagnosticKind::UnsupportedInstruction && d.target.is_none())
            .map(|d| d.source)
            .collect();
        for (n, b) in plan.body.blocks.iter().enumerate() {
            let source = block(n);
            let first = program.recipes.len();
            let start = program.edges.len();
            program.edges.extend(b.term.edges().map(|edge| refs.edge(edge)));
            for i in 0..=b.insts.len() {
                let row = plan.statements[n].get(i);
                let site = if row.is_some() { Site::Inst(source, i) } else { Site::Term(source) };
                let statement = provenance.statement(site).ok_or("missing schedule owner")?;
                let from = program.pcs.len();
                if let Some(bundle) = plan.annotations.provenance.and_then(|p| p.get(&site)) {
                    program.pcs.extend(bundle.iter().map(|s| s.address));
                }
                let pcs = from..program.pcs.len();
                let unmodeled = match row {
                    Some(r) => matches!(r.inst.op, Op::Trap(TrapReason::Unimplemented)),
                    None => matches!(b.term, Term::TrapExit(TrapReason::Unimplemented)),
                };
                // A standalone or rewritten report may lack a discovery issue.
                // Keep all original addresses, including different decode modes.
                // Unsourced IR can only be diagnosed at function scope. Do not
                // assign that fallback address to the site's provenance.
                if unmodeled {
                    let origins = &program.pcs[pcs.clone()];
                    for address in origins.iter().copied().chain(origins.is_empty().then_some(plan.entry)) {
                        if unsupported.insert(address) {
                            program.diagnostics.push(Diagnostic {
                                source: address,
                                function: plan.entry,
                                target: None,
                                kind: DiagnosticKind::UnsupportedInstruction,
                            });
                        }
                    }
                }
                let choice = if row.is_some() {
                    refs.instruction(plan, site, &nodes[statement.0])
                } else {
                    refs.transfer(plan, n)
                };
                let recovery = witness.bind(RecipeId(program.recipes.len()), row, choice);
                program.recipes.push(Recipe {
                    statement,
                    owner: program.root(),
                    disposition: row.map_or(plan.terms[n], |r| r.disposition),
                    recovery,
                    result_count: row.map_or(0, |r| r.result_count),
                    verbatim: row.map_or(plan.opts.strict, |r| r.verbatim),
                    pcs,
                });
            }
            program.blocks.push(BlockRange {
                recipes: first..program.recipes.len(),
                edges: start..program.edges.len(),
                return_join: plan.return_joins.get(&n).copied().map(block),
            });
        }
        Builder {
            program: &mut program,
            witness: &mut witness,
            refs: &refs,
            open: Vec::new(),
            instructions: vec![false; plan.body.blocks.len()],
        }
        .layout(plan)?;
        Ok((program, witness))
    }
}

struct Builder<'a, 'b> {
    program: &'a mut DisplayProgram,
    witness: &'a mut LayoutWitness,
    refs: &'a Refs<'b>,
    open: Vec<usize>,
    instructions: Vec<bool>,
}

impl Builder<'_, '_> {
    fn leaf(&mut self, kind: DisplayKind) {
        let recipe = kind.site().and_then(|s| self.program.recipe_id(s));
        if let Some(id) = recipe {
            self.program.recipes[id.0].owner = DisplayId(self.program.nodes.len());
        }
        let end = self.program.nodes.len() + 1;
        self.program.nodes.push(DisplayNode { kind, recipe, end });
    }

    fn begin(&mut self, kind: DisplayKind) {
        self.open.push(self.program.nodes.len());
        self.leaf(kind);
    }

    fn current(&self) -> Option<DisplayKind> {
        self.open.last().map(|&i| self.program.nodes[i].kind)
    }

    fn close(&mut self) -> Result<(), String> {
        let i = self.open.pop().ok_or("unmatched schedule close")?;
        let end = self.program.nodes.len();
        // Witness the paired plan events, not a traversal of the resulting
        // display intervals. A scope may be empty and still owns a boundary.
        self.witness.close_scope(i..end);
        self.program.nodes[i].end = end;
        Ok(())
    }

    fn instructions(&mut self, n: usize) {
        if std::mem::replace(&mut self.instructions[n], true) {
            return;
        }
        let count = self.program.blocks[n].recipes.len() - 1;
        for i in 0..count {
            let site = Site::Inst(block(n), i);
            self.leaf(if self.program.policy.strict {
                DisplayKind::Verbatim(site)
            } else {
                DisplayKind::Statement(site)
            });
        }
    }

    fn transfer(&mut self, n: usize, style: TransferStyle) {
        self.instructions(n);
        self.leaf(if self.program.policy.strict {
            DisplayKind::Verbatim(Site::Term(block(n)))
        } else {
            DisplayKind::Transfer { block: block(n), style }
        });
    }

    fn guard(&mut self, n: usize, trap: &Edge, goto_success: bool) -> Result<(), String> {
        self.instructions(n);
        let fault = self.refs.edge(trap);
        self.begin(DisplayKind::Guard { fault, goto_success });
        self.begin(DisplayKind::Sequence(Sequence::Snapshot(fault)));
        self.transfer(trap.block.0 as usize, TransferStyle::GuardExit);
        self.close()?;
        self.close()
    }

    fn conditional(&mut self, n: usize, inverted: bool, structured: bool) -> Result<(), String> {
        self.instructions(n);
        let first = EdgeId { source: block(n), ordinal: usize::from(inverted) };
        self.begin(DisplayKind::Conditional { first, structured });
        self.begin(DisplayKind::Sequence(Sequence::Then(first)));
        if !structured {
            self.close()?;
            self.begin(DisplayKind::Sequence(Sequence::Else(other(first))));
            self.close()?;
            self.close()?;
        }
        Ok(())
    }

    fn otherwise(&mut self, chained: bool) -> Result<(), String> {
        self.close()?;
        let Some(DisplayKind::Conditional { first, .. }) = self.current() else {
            return Err("else outside conditional".into());
        };
        self.begin(DisplayKind::Sequence(if chained {
            Sequence::ElseIf(other(first))
        } else {
            Sequence::Else(other(first))
        }));
        Ok(())
    }

    fn close_region(&mut self) -> Result<(), String> {
        if matches!(
            self.current(),
            Some(
                DisplayKind::Case { .. }
                    | DisplayKind::Default(_)
                    | DisplayKind::Sequence(
                        Sequence::Then(_) | Sequence::Else(_) | Sequence::ImplicitElse(_)
                    )
            )
        ) {
            self.close()?;
        }
        self.close()?;
        // An else-if chain has a single closing delimiter in the plan.
        while matches!(self.current(), Some(DisplayKind::Sequence(Sequence::ElseIf(_)))) {
            self.close()?;
            self.close()?;
        }
        Ok(())
    }

    fn layout(&mut self, plan: &PseudoPlan<'_>) -> Result<(), String> {
        use DisplayKind as D;
        use TransferStyle as T;
        self.begin(D::Sequence(Sequence::Root));
        for (index, &step) in plan.layout.iter().enumerate() {
            match step {
                Step::Block(n) => {
                    self.leaf(D::Label(block(n)));
                    self.instructions(n);
                }
                Step::Label(n) => self.leaf(D::Label(block(n))),
                Step::Instructions(n) => self.instructions(n),
                Step::Term(n) | Step::Guard(n) => {
                    if let Some((_, trap, ..)) = plan.guards[n] {
                        self.guard(n, trap, matches!(step, Step::Term(..)))?;
                    } else if !plan.opts.strict && matches!(plan.body.blocks[n].term, Term::BranchIf { .. }) {
                        self.conditional(n, false, false)?;
                    } else {
                        self.transfer(n, T::Explicit);
                    }
                }
                Step::Call(n) => self.transfer(n, T::Call),
                Step::Linear { n, bind } => self.transfer(n, if bind { T::Bind } else { T::Fallthrough }),
                Step::Preheader(n) => self.transfer(n, T::Preheader),
                Step::Bind(edge, owner) | Step::Goto(edge, owner) => {
                    let id = self.refs.edge(edge);
                    if let Some(Site::Term(b)) = owner {
                        self.transfer(b.0 as usize, T::Fallthrough);
                    }
                    // The planner suppresses `else` for an empty arm but may
                    // still emit that arm's (empty) binding and hidden owners.
                    if matches!(self.current(), Some(D::Sequence(Sequence::Then(first))) if id == other(first))
                    {
                        self.close()?;
                        self.begin(D::Sequence(Sequence::ImplicitElse(id)));
                    }
                    let action =
                        if matches!(step, Step::Bind(..)) { EdgeAction::Bind } else { EdgeAction::Goto };
                    self.leaf(D::Edge { id, action });
                }
                Step::Join(n) => self.leaf(D::Join(block(n))),
                Step::If(n, inverted) => self.conditional(n, inverted, true)?,
                Step::ElseIf => self.otherwise(true)?,
                Step::Else => self.otherwise(false)?,
                Step::Close => self.close_region()?,
                Step::Switch((ctx, selector)) => self.begin(D::Switch {
                    context: ctx.map(|c| self.refs.expr(c)),
                    selector: self.refs.expr(selector),
                }),
                Step::Case(n, (context, key)) => {
                    if matches!(self.current(), Some(D::Case { .. })) {
                        self.close()?;
                    }
                    self.instructions(n);
                    let ordinal =
                        usize::from(plan.comparisons[n].is_some_and(|p| p.equality() == Some(false)));
                    self.begin(D::Case { matched: EdgeId { source: block(n), ordinal }, context, key });
                }
                Step::Default => {
                    let Some(D::Case { matched, .. }) = self.current() else {
                        return Err("default outside switch".into());
                    };
                    self.close()?;
                    self.begin(D::Default(other(matched)));
                }
                Step::Break => self.leaf(D::Break),
                Step::While(n, inverted) => {
                    self.instructions(n);
                    let enter = EdgeId { source: block(n), ordinal: usize::from(inverted) };
                    self.begin(D::Loop { header: block(n), form: LoopForm::While { enter } });
                }
                Step::Do | Step::Loop => {
                    let Some(Step::Block(n) | Step::Label(n) | Step::Instructions(n)) =
                        plan.layout.get(index + 1)
                    else {
                        return Err("missing loop header".into());
                    };
                    let form = if matches!(step, Step::Do) { LoopForm::DoWhile } else { LoopForm::Endless };
                    self.begin(D::Loop { header: block(*n), form });
                }
                Step::LoopTest(n, inverted) | Step::DoWhile(n, inverted, _) => {
                    self.instructions(n);
                    let again = EdgeId { source: block(n), ordinal: usize::from(inverted) };
                    self.begin(D::LoopTest { again, capture: matches!(step, Step::LoopTest(..)) });
                    if let Step::DoWhile(_, _, split) = step {
                        if let Some(jump) = split {
                            self.transfer(jump, T::SplitBackedge);
                        }
                        self.close()?;
                        self.close()?;
                    }
                }
                Step::Continue => {
                    self.close()?;
                    self.close()?;
                }
                Step::Backedge => self.leaf(D::Continue),
            }
        }
        // Return joins are absent from layout. Walk by start ID, never by
        // HashMap iteration order, retaining any proved guard and fault sites.
        for start in 0..plan.body.blocks.len() {
            let Some(&end) = plan.return_joins.get(&start) else {
                continue;
            };
            self.begin(D::ReturnJoin { entry: block(start), exit: block(end) });
            let mut n = start;
            while n != end {
                let (_, trap, go, _) = plan.guards[n].ok_or("broken return corridor")?;
                self.guard(n, trap, false)?;
                n = go.block.0 as usize;
            }
            self.transfer(end, T::ReturnJoin);
            self.close()?;
        }
        if self.open.as_slice() != [0] {
            return Err("unbalanced display regions".into());
        }
        self.close()
    }
}

fn other(edge: EdgeId) -> EdgeId {
    EdgeId { ordinal: edge.ordinal ^ 1, ..edge }
}
