use super::*;
use crate::pseudo::schedule::{
    DisplayId, EdgeAction, GuardTest, LoopForm, Predicate, ReturnLane, TransferStyle as T,
};

impl<S, W> Text<'_, S, W> {
    pub(super) fn body(&self, out: &mut impl Write, state: &mut State) -> io::Result<()> {
        self.proved_guards(out, state)?;
        self.view
            .visit(|event, depth| self.emit(out, state, event, depth))
    }

    fn emit<O: Write>(
        &self,
        out: &mut O,
        state: &mut State,
        event: Event,
        depth: usize,
    ) -> io::Result<()> {
        let f = self.f;
        let line = |out: &mut O, text: &str| -> io::Result<()> {
            indent(out, depth)?;
            writeln!(out, "{text}")
        };
        match event {
            Event::Owner(site) => {
                let b = block(site);
                let node = self.recipe(site).statement;
                let block_id = f.blocks[index(b)];
                let snapshot = matches!(self.recipe(Site::Term(b)).disposition,
                    PlanDisposition::FoldedInto(Site::Term(source))
                        if self.view.selected(source) && !self.view.explicit(source)
                        && matches!(self.recipe(Site::Term(source)).disposition,
                            PlanDisposition::InlineGuard { trap_block } if trap_block == b));
                if !snapshot { self.comments(out, block_id, node, depth)?; }
                if let Site::Term(b) = site
                    && let Some(window) = self.window
                {
                    if let Some(owners) = &window.owners
                        && let Recovery::Call(call) = &self.recipe(site).recovery
                    {
                        state.skipped +=
                            call.commits.iter().filter(|s| !owners.contains(s)).count();
                        state.skipped += usize::from(call.push.as_ref().is_some_and(|p| {
                            !owners.contains(&p.store) && !owners.contains(&p.sp_write)
                        }));
                    }
                    if state.skipped != 0 {
                        indent(out, depth)?;
                        writeln!(
                            out,
                            "// {} non-slice statement(s) in bb{} omitted.",
                            std::mem::take(&mut state.skipped),
                            b.0
                        )?;
                    }
                    if let Some(items) = window.fallbacks.get(&index(b)) {
                        for (site, text) in items {
                            indent(out, depth)?;
                            writeln!(
                                out,
                                "// seed {} raw L1 fallback: {}",
                                window::site_label(*site),
                                note_text(text)
                            )?;
                        }
                    }
                }
                Ok(())
            }
            Event::Label(b) => {
                indent(out, depth)?;
                write!(out, "bb{}", b.0)?;
                let mut params = self
                    .view
                    .parameters(b)
                    .iter()
                    .copied()
                    .filter(|&p| self.view.parameter(p))
                    .peekable();
                if params.peek().is_some() {
                    write!(out, "(")?;
                    self.bindings(out, params)?;
                    write!(out, ")")?;
                }
                writeln!(out, ":")
            }
            Event::Statement(site) => self.instruction(out, state, site, depth),
            Event::Transfer(b, style) => self.transfer(out, state, b, style, depth),
            Event::Edge(id, action, traced) => self.edge(out, state, id, action, depth, traced),
            Event::If(first, chained) => {
                indent(out, depth)?;
                if chained {
                    write!(out, "}} else ")?;
                }
                write!(out, "if (")?;
                self.condition(out, first)?;
                write!(out, ") {{")?;
                self.trace(out, state, Site::Term(first.source), false)?;
                writeln!(out)
            }
            Event::Else => line(out, "} else {"),
            Event::Loop(LoopForm::While { enter }) => {
                if std::mem::take(&mut state.while_prelude) {
                    indent(out, depth + 1)?;
                    self.condition(out, enter)?;
                    writeln!(out)?;
                    indent(out, depth)?;
                    write!(out, "}}) {{")?;
                } else {
                    indent(out, depth)?;
                    write!(out, "while (")?;
                    self.condition(out, enter)?;
                    write!(out, ") {{")?;
                }
                self.trace(out, state, Site::Term(enter.source), false)?;
                writeln!(out)
            }
            Event::Loop(LoopForm::DoWhile) => line(out, "do {"),
            Event::Loop(LoopForm::Endless) => line(out, "loop {"),
            Event::Test(again, capture) => {
                indent(out, if capture { depth } else { depth - 1 })?;
                write!(out, "{}", if capture { "if (" } else { "} while (" })?;
                self.condition(out, again)?;
                write!(out, "{}", if capture { ") {" } else { ");" })?;
                self.trace(out, state, Site::Term(again.source), false)?;
                writeln!(out)
            }
            Event::EndTest => {
                line(out, "}")?;
                line(out, "break;")?;
                indent(out, depth - 1)?;
                writeln!(out, "}}")
            }
            Event::Switch(context, selector) => {
                indent(out, depth)?;
                write!(out, "switch (")?;
                if let Some(ctx) = context {
                    write!(out, "(")?;
                    self.operand(out, ctx)?;
                    write!(out, ", ")?;
                }
                self.operand(out, selector)?;
                if context.is_some() { write!(out, ")")?; }
                writeln!(out, ") {{")
            }
            Event::Case(matched, context, key) => {
                indent(out, depth)?;
                if let Some(ctx) = context {
                    write!(out, "case ({ctx:#x}, {key:#x}): // L1 bb{}", matched.source.0)?;
                } else {
                    write!(out, "case {key:#x}: // L1 bb{}", matched.source.0)?;
                }
                self.trace(out, state, Site::Term(matched.source), true)?;
                writeln!(out)
            }
            Event::Default => line(out, "default:"),
            Event::Close => line(out, "}"),
            Event::Break => line(out, "break;"),
            Event::Continue(None) => line(out, "continue;"),
            Event::Continue(Some((edge, traced))) => {
                indent(out, depth)?;
                write!(out, "continue bb{}", f.edge(edge).expect("backedge").target.0)?;
                self.edge_operands(out, edge)?;
                write!(out, "; // parallel")?;
                if traced { self.trace(out, state, Site::Term(edge.source), true)?; }
                writeln!(out)
            }
            Event::Join(b) => {
                indent(out, depth)?;
                writeln!(out, "goto bb{};", b.0)
            }
            Event::Guard(b, id) => self.guard(out, state, b, id, depth),
        }
    }

    fn condition(&self, out: &mut impl Write, first: EdgeId) -> io::Result<()> {
        let site = Site::Term(first.source);
        let invert = first.ordinal == 1;
        let Some(predicate) = self.predicate(site) else {
            if invert {
                write!(out, "!(")?;
            }
            self.operand(out, self.inputs(site)[0])?;
            if invert {
                write!(out, ")")?;
            }
            return Ok(());
        };
        match predicate {
            Predicate::Integer {
                lhs,
                rhs,
                operator,
                signed,
                test,
            } => {
                let op = if invert {
                    match operator {
                        "==" => "!=",
                        "!=" => "==",
                        "<" => ">=",
                        "<=" => ">",
                        ">" => "<=",
                        ">=" => "<",
                        _ => unreachable!("verified predicate"),
                    }
                } else {
                    operator
                };
                if test {
                    write!(out, "(")?;
                    self.comparison(out, lhs, "&", rhs, false)?;
                    write!(out, ") {op} 0")?;
                } else {
                    self.comparison(out, lhs, op, rhs, signed)?;
                }
            }
            Predicate::Float { lhs, rhs, format, .. } => {
                let op = self.meta.fp_predicates[&first.source][usize::from(invert)];
                write!(out, "{op}(")?;
                self.fp_operand(out, lhs, format)?;
                write!(out, ", ")?;
                self.fp_operand(out, rhs, format)?;
                write!(out, ")")?;
            }
        }
        Ok(())
    }

    fn edge_operands(&self, out: &mut impl Write, id: EdgeId) -> io::Result<()> {
        let mut args = self.view.args(id).peekable();
        if args.peek().is_none() {
            return Ok(());
        }
        write!(out, "(")?;
        for (i, arg) in args.enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            self.operand(out, arg)?;
        }
        write!(out, ")")
    }

    fn edge(
        &self,
        out: &mut impl Write,
        state: &mut State,
        id: EdgeId,
        action: EdgeAction,
        depth: usize,
        traced: bool,
    ) -> io::Result<()> {
        let f = self.f;
        let edge = f.edge(id).expect("verified edge");
        let site = Site::Term(id.source);
        if let Some(exit) = self.view.return_join(edge.target) {
            indent(out, depth)?;
            write!(out, "return ")?;
            let arg = edge.bindings[0].argument;
            self.operand(out, arg)?;
            self.return_enum(out, arg)?;
            write!(out, ";")?;
            state.statement_sites.clear();
            let started = traced && self.trace_part(out, state, site, false)?;
            self.trace_part(out, state, Site::Term(exit), started)?;
            return writeln!(out);
        }
        let empty = action == EdgeAction::Bind && self.view.args(id).next().is_none();
        if empty && !self.opts.verbose {
            if !traced
                || matches!(
                    f.body().function().blocks[index(id.source)].term,
                    Term::Call { .. }
                )
            {
                return Ok(());
            }
            let prov = f.body().provenance();
            if prov.get(&site).is_none_or(|bundle| {
                f.predecessors[index(id.source)]
                    .iter()
                    .any(|&p| prov.get(&Site::Term(p)) == Some(bundle))
            }) {
                return Ok(());
            }
        }
        indent(out, depth)?;
        if empty {
            if self.compact() {
                write!(out, "// fallthrough")?;
            } else {
                write!(out, "// next L1 bb{}", edge.target.0)?;
            }
        } else {
            write!(
                out,
                "{} bb{}",
                if action == EdgeAction::Bind {
                    "bind"
                } else {
                    "goto"
                },
                edge.target.0
            )?;
            self.edge_operands(out, id)?;
            write!(out, ";")?;
        }
        if traced {
            self.trace(out, state, site, empty)?;
        }
        writeln!(out)
    }

    fn branch(
        &self,
        out: &mut impl Write,
        state: &mut State,
        b: BlockId,
        depth: usize,
    ) -> io::Result<()> {
        let site = Site::Term(b);
        let row = self.recipe(site);
        let base = if let crate::pseudo::schedule::DisplayKind::Conditional { first, .. } =
            self.f.display.nodes()[row.owner.0].kind
        {
            first.ordinal
        } else {
            0
        };
        let first = EdgeId {
            source: b,
            ordinal: base ^ usize::from(self.f.inverted(row.statement)),
        };
        let second = EdgeId {
            ordinal: first.ordinal ^ 1,
            ..first
        };
        indent(out, depth)?;
        write!(out, "if (")?;
        self.condition(out, first)?;
        let direct_target = |id| {
            let target = self.f.edge(id).expect("branch edge").target;
            (self.view.return_join(target).is_none() && self.view.args(id).next().is_none())
                .then_some(target)
        };
        if self.compact()
            && let Some(yes) = direct_target(first)
            && let Some(no) = direct_target(second)
        {
            write!(out, ") goto bb{}; else goto bb{};", yes.0, no.0)?;
            self.trace(out, state, site, false)?;
            return writeln!(out);
        }
        write!(out, ") {{")?;
        self.trace(out, state, site, false)?;
        writeln!(out)?;
        self.edge(out, state, first, EdgeAction::Goto, depth + 1, false)?;
        indent(out, depth)?;
        writeln!(out, "}} else {{")?;
        self.edge(out, state, second, EdgeAction::Goto, depth + 1, false)?;
        indent(out, depth)?;
        writeln!(out, "}}")
    }

    fn transfer(
        &self,
        out: &mut impl Write,
        state: &mut State,
        b: BlockId,
        style: T,
        depth: usize,
    ) -> io::Result<()> {
        let site = Site::Term(b);
        let term = &self.f.body().function().blocks[index(b)].term;
        let row = self.recipe(site);
        let edge = EdgeId {
            source: b,
            ordinal: 0,
        };
        if matches!(term, Term::Jump(_)) {
            return match style {
                T::Explicit => self.edge(out, state, edge, EdgeAction::Goto, depth, true),
                T::Bind | T::Preheader => {
                    self.edge(out, state, edge, EdgeAction::Bind, depth, true)
                }
                T::Fallthrough | T::Call | T::SplitBackedge | T::GuardExit | T::ReturnJoin => {
                    Ok(())
                }
            };
        }
        if matches!(term, Term::BranchIf { .. }) {
            return self.branch(out, state, b, depth);
        }
        if matches!(term, Term::Call { .. }) || matches!(row.recovery, Recovery::Call(_)) {
            self.call(out, state, b, depth)?;
            let explicit = style == T::Explicit && matches!(term, Term::Call { .. });
            let inline = explicit
                && self.compact()
                && self
                    .view
                    .return_join(self.f.edge(edge).expect("continuation").target)
                    .is_none();
            if inline {
                write!(
                    out,
                    " goto bb{}",
                    self.f.edge(edge).expect("continuation").target.0
                )?;
                self.edge_operands(out, edge)?;
                write!(out, ";")?;
            }
            self.trace(out, state, site, false)?;
            if let Some(receipts) = self.meta.receipts.get(&b) {
                out.write_all(receipts.as_bytes())?;
            }
            writeln!(out)?;
            if explicit && !inline {
                self.edge(out, state, edge, EdgeAction::Goto, depth, false)?;
            } else if style == T::Bind {
                self.edge(out, state, edge, EdgeAction::Bind, depth, false)?;
            }
            return Ok(());
        }
        indent(out, depth)?;
        if let Recovery::Return(lanes) = &row.recovery {
            let named = matches!(lanes.first(), Some(ReturnLane::State(..)));
            if named {
                write!(out, "return_state {{ ")?;
            } else {
                write!(out, "return")?;
                if !lanes.is_empty() { write!(out, " ")?; }
                if lanes.len() > 1 { write!(out, "(")?; }
            }
            for (i, &lane) in lanes.iter().enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                match lane {
                    ReturnLane::State(reg, width, arg) => {
                        write!(out, "{}: ", self.reg(reg))?;
                        if let Some(arg) = arg { self.inferred(out, arg)?; }
                        else { write!(out, "{}:{width}", self.reg(reg))?; }
                    }
                    ReturnLane::Value(arg) => {
                        self.inferred(out, arg)?;
                        if lanes.len() == 1 {
                            self.return_enum(out, arg)?;
                        }
                    }
                    ReturnLane::Register(reg, width) if self.uniform_reg(reg, width) => {
                        write!(out, "{}", self.reg(reg))?
                    }
                    ReturnLane::Register(reg, width) => write!(out, "{}:{width}", self.reg(reg))?,
                }
            }
            if named { write!(out, " }}")?; }
            else if lanes.len() > 1 { write!(out, ")")?; }
        } else {
            let args = self.inputs(site);
            match term {
                Term::IndirectJump { .. } => {
                    write!(out, "jump_indirect")?;
                    self.operands(out, args)?;
                }
                Term::Return(_) => {
                    write!(out, "return")?;
                    if let [arg] = args && self.compact() && !self.captured(*arg)
                        && self.f.definition_recipe(*arg).is_some_and(|r| matches!(&r.recovery,
                            Recovery::Rewrite(rewrite) if matches!(**rewrite, crate::pseudo::schedule::Rewrite::Literal(_))))
                    {
                        write!(out, " ")?;
                        self.inferred(out, *arg)?;
                    } else if !args.is_empty() {
                        write!(out, " ")?;
                        self.operands(out, args)?;
                    }
                    if let [arg] = args {
                        self.return_enum(out, *arg)?;
                    }
                }
                Term::TrapExit(reason) => write!(out, "trap_exit[{reason}]")?,
                Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } => {
                    unreachable!("explicit transfer")
                }
            }
        }
        write!(out, ";")?;
        self.trace(out, state, site, false)?;
        writeln!(out)
    }

    fn comments(&self, out: &mut impl Write, block: crate::pseudo::NodeId, node: crate::pseudo::NodeId, depth: usize) -> io::Result<()> {
        if self.f.nodes[block.0].children.first() == Some(&node)
            && let Some(comment) = self.f.node_comment(block)
        {
            indent(out, depth)?;
            writeln!(out, "// {}", note_text(comment))?;
        }
        if let Some(comment) = self.f.node_comment(node) {
            indent(out, depth)?;
            writeln!(out, "// {}", note_text(comment))?;
        }
        Ok(())
    }

    fn guard(
        &self,
        out: &mut impl Write,
        state: &mut State,
        b: BlockId,
        id: DisplayId,
        depth: usize,
    ) -> io::Result<()> {
        let row = self.recipe(Site::Term(b));
        let Recovery::Guard(g) = &row.recovery else {
            unreachable!("guard")
        };
        if matches!(row.disposition, PlanDisposition::Elided(_)) {
            return Ok(());
        }
        let reason = g.reason;
        let mode = if g.resumes { "resumes" } else { "exits" };
        indent(out, depth)?;
        match g.test {
            GuardTest::Alignment { pointer, bytes } => {
                write!(out, "require_aligned(")?;
                self.operand(out, pointer)?;
                write!(out, ", {bytes})")?;
            }
            GuardTest::Control {
                capture,
                mask,
                expected,
                ..
            } => {
                let (name, default, current) = self.meta.control[&b];
                if default {
                    write!(out, "require_default_mxcsr(")?;
                } else {
                    write!(
                        out,
                        "require_control({name}, mask={mask:#x}, expected={expected:#x}, "
                    )?;
                }
                if !default || !current {
                    self.operand(out, capture)?;
                }
                write!(out, ")")?;
            }
            GuardTest::Fault {
                condition,
                trap_on_true,
            } => {
                write!(out, "require(")?;
                if trap_on_true {
                    write!(out, "!(")?;
                }
                self.operand(out, condition)?;
                if trap_on_true {
                    write!(out, ")")?;
                }
                write!(out, ")")?;
            }
        }
        let p = &self.f.display;
        let snapshot = p.children(id).next().expect("snapshot").0;
        let sites = || p.children(snapshot).filter_map(|(_, n)| n.kind.site());
        let target = self.f.edge(g.fault).expect("fault edge").target;
        let block_id = self.f.blocks[index(target)];
        let commented = self.f.node_comment(block_id).is_some()
            || sites().any(|s| self.f.node_comment(self.recipe(s).statement).is_some());
        if let Some(Site::Inst(trap, i)) = g.callback {
            let prefix = || sites().take(i);
            if i != 0
                && !commented
                && !g.resumes
                && self.inputs(Site::Inst(trap, i)).is_empty()
                && prefix().all(|s| {
                    let r = self.recipe(s);
                    // The compact form emits only commits, never definitions
                    // revived by an edit or projection on the fault path.
                    !self.view.materialized_at(r)
                        && (!visible(r.disposition)
                            || matches!(self.f.operation(r.statement), Some(Op::WriteReg(..))))
                })
            {
                write!(
                    out,
                    " else trap_exit[{reason}]; // trap[{reason}](); snapshot: {{"
                )?;
                self.extra_uses.during(ssa::Context::Snapshot, || {
                    for site in prefix().filter(|&s| visible(self.recipe(s).disposition)) {
                        write!(out, " ")?;
                        self.expression(out, site)?;
                        write!(out, ";")?;
                    }
                    Ok(())
                })?;
                write!(out, " }}")?;
                self.guard_trace(out, state, g)?;
                for site in prefix() {
                    self.trace_part(out, state, site, true)?;
                }
                return writeln!(out);
            }
            write!(out, " else {{ // trap[{reason}] ({mode})")?;
            self.guard_trace(out, state, g)?;
            writeln!(out)?;
            for site in sites() {
                self.comments(out, block_id, self.recipe(site).statement, depth + 1)?;
                match site {
                    Site::Inst(..) => self.instruction(out, state, site, depth + 1)?,
                    Site::Term(b) if !g.resumes => {
                        self.transfer(out, state, b, T::GuardExit, depth + 1)?
                    }
                    Site::Term(_) => {}
                }
            }
            indent(out, depth)?;
            return writeln!(out, "}}");
        }
        if commented {
            write!(out, " else {{ // trap[{reason}] ({mode})")?;
            self.guard_trace(out, state, g)?;
            writeln!(out)?;
            self.comments(out, block_id, self.recipe(Site::Term(target)).statement, depth + 1)?;
            self.transfer(out, state, target, T::GuardExit, depth + 1)?;
            indent(out, depth)?;
            return writeln!(out, "}}");
        }
        if matches!(g.test, GuardTest::Control { .. }) && reason == TrapReason::FpControlState {
            write!(out, "; // fp_control_state ({mode})")?;
        } else {
            write!(out, "; // trap[{reason}] ({mode})")?;
        }
        self.guard_trace(out, state, g)?;
        writeln!(out)
    }
}
