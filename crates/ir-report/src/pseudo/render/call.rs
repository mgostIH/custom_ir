//! Call-site evidence comes from immutable metadata. All assignments,
//! retained snapshots, and dispatch expressions use live display operands.
use super::*;
use crate::pseudo::schedule::{CallRecipe, Dispatch};

impl<S, W> Text<'_, S, W> {
    fn retained(
        &self,
        out: &mut impl Write,
        state: &mut State,
        call: &CallRecipe,
        depth: usize,
    ) -> io::Result<()> {
        let owners = self.window.and_then(|w| w.owners.as_ref());
        if let Some(push) = &call.push
            && owners.is_none_or(|set| set.contains(&push.store) || set.contains(&push.sp_write))
        {
            indent(out, depth)?;
            write!(out, "push_return{}.le({:#x});", push.bits, push.return_pc)?;
            let started = self.trace(out, state, push.store, false)?;
            self.trace_part(out, state, push.sp_write, started)?;
            writeln!(out)?;
        }
        let writes = || {
            call.commits
                .iter()
                .copied()
                .filter(|s| owners.is_none_or(|set| set.contains(s)))
        };
        if writes().next().is_some() {
            indent(out, depth)?;
            write!(out, "commit {{ ")?;
            for (i, site) in writes().enumerate() {
                let Some(&Op::WriteReg(reg, width)) = self.f.operation(self.recipe(site).statement)
                else {
                    unreachable!("commit")
                };
                if i != 0 {
                    write!(out, ", ")?;
                }
                if self.uniform_reg(reg, width) {
                    write!(out, "{}=", self.reg(reg))?;
                } else {
                    write!(out, "{}:{width}=", self.reg(reg))?;
                }
                self.operand(out, self.inputs(site)[0])?;
            }
            write!(out, " }};")?;
            state.statement_sites.clear();
            let mut started = false;
            for site in writes() {
                started = self.trace_part(out, state, site, started)?;
            }
            writeln!(out)?;
        }
        Ok(())
    }

    // Inline dispatch elides the load chain between the callee and receiver.
    // Follow only that chain (loads and constant displacements), stopping at
    // the base that dispatch_name itself prints, never following phi inputs.
    fn dispatch_capture(&self, id: ExprId, base: ExprId) -> bool {
        if id == base {
            return false;
        }
        if self.captured(id) {
            return true;
        }
        let ExprKind::Value {
            definition: DefSite::InstResult { block, inst },
            ..
        } = self.f.expressions[id.0].kind
        else {
            return false;
        };
        self.inputs(Site::Inst(block, inst))
            .iter()
            .any(|&arg| self.dispatch_capture(arg, base))
    }

    pub(super) fn call(
        &self,
        out: &mut impl Write,
        state: &mut State,
        b: BlockId,
        depth: usize,
    ) -> io::Result<()> {
        let site = Site::Term(b);
        let meta = &self.meta.calls[&b];
        let call = if let Recovery::Call(call) = &self.recipe(site).recovery {
            Some(call)
        } else {
            None
        };
        if let Some(call) = call {
            self.retained(out, state, call, depth)?;
        }
        indent(out, depth)?;
        if let Some(call) = call {
            if let Some((base, offset)) = call.stack {
                let sp = self.meta.sp;
                let width = self.meta.pointer_width;
                let uniform = self.uniform_reg(sp, width);
                write!(out, "{}", self.reg(sp))?;
                if !uniform {
                    write!(out, ":{width}")?;
                }
                write!(out, " = ")?;
                self.operand(out, base)?;
                if offset != 0 {
                    write!(
                        out,
                        " {} {:#x}",
                        if offset < 0 { "-" } else { "+" },
                        offset.unsigned_abs()
                    )?;
                    if !uniform {
                        write!(out, ":{width}")?;
                    }
                }
                write!(out, "; ")?;
            }
            if call.tail {
                write!(out, "return tail_call ")?;
            }
            if meta.post.is_none() {
                if call.results.len() > 1 {
                    write!(out, "(")?;
                }
                for (i, &reg) in call.results.iter().enumerate() {
                    if i != 0 {
                        write!(out, ", ")?;
                    }
                    write!(out, "{}", self.reg(reg))?;
                }
                if call.results.len() > 1 {
                    write!(out, ")")?;
                }
                if !call.results.is_empty() {
                    write!(out, " = ")?;
                }
            }
        }
        let &[context, target] = self.inputs(site) else {
            unreachable!("context and target")
        };
        let dispatch = call.and_then(|call| call.dispatch.as_ref());
        if let Some(name) = &meta.name {
            write!(out, "{name}")?;
        } else if let Some(dispatch) = dispatch {
            if !dispatch.inline || !self.folded(target) {
                self.operand(out, target)?;
            } else if (!self.view.materialized.is_empty()
                || self.view.zoom.is_some_and(|z| !z.external_defs.is_empty()))
                && self.dispatch_capture(target, dispatch.base)
            {
                // Use the ordinary load recipe, which respects captured address
                // components. Parenthesize the dereference before applying it.
                write!(out, "(")?;
                self.operand(out, target)?;
                write!(out, ")")?;
            } else {
                self.dispatch_name(out, dispatch)?;
            }
        } else {
            write!(out, "indirect(")?;
            self.operand(out, context)?;
            write!(out, ", ")?;
            self.operand(out, target)?;
            write!(out, ")")?;
        }
        write!(out, "(")?;
        if let Some(call) = call {
            let len = meta
                .inputs
                .as_ref()
                .map_or(call.arguments.len(), |(n, _)| *n);
            for (i, arg) in call.arguments[..len].iter().enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                let group = meta.groups[i];
                let grouped = |j| group.is_some() && meta.groups.get(j) == Some(&group);
                let before = i != 0 && grouped(i - 1);
                let after = grouped(i + 1);
                if !before && after {
                    write!(out, "{{")?;
                }
                write!(out, "{}", self.reg(arg.register))?;
                if let Some(s) = arg.assignment {
                    write!(out, " = ")?;
                    self.operand(out, self.inputs(s)[0])?;
                } else if let Some(origin) = arg.entry {
                    if self.meta.signature.iter().any(|&(reg, _)| reg == origin) {
                        write!(out, " = {}", self.entry_name(origin))?;
                    } else {
                        // An open call may list candidate lanes. This is the
                        // incoming machine state, not a witnessed parameter.
                        write!(out, " = incoming({})", self.reg(origin))?;
                    }
                } else if let Some(name) = meta.addresses.get(&arg.register) {
                    write!(out, " = {name}")?;
                }
                if before && !after {
                    write!(out, "}}")?;
                }
            }
            if let Some((prefix, name)) = &meta.inputs {
                if *prefix > 0 {
                    write!(out, "; ")?;
                }
                write!(out, "in+{name}")?;
            }
            write!(out, ")")?;
            if let Some(post) = &meta.post {
                write!(out, " -> post {post}")?;
            }
            write!(out, ";")?;
        } else {
            if !meta.arguments_known {
                write!(
                    out,
                    "?{}",
                    if meta.strict_args.is_empty() {
                        ""
                    } else {
                        "; "
                    }
                )?;
            }
            for (i, &reg) in meta.strict_args.iter().enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{}", self.reg(reg))?;
                if let Some(name) = meta.addresses.get(&reg) {
                    write!(out, " = {name}")?;
                }
            }
            write!(
                out,
                "); /* L1: {} */",
                self.f.body().function().blocks[index(b)].term
            )?;
        }
        out.write_all(meta.before_dispatch.as_bytes())?;
        if let Some(dispatch) = dispatch {
            let mut sep = if meta.before_dispatch.is_empty() {
                " /* "
            } else {
                "; "
            };
            if !dispatch.inline {
                write!(out, "{sep}captured dispatch: ")?;
                self.dispatch_name(out, dispatch)?;
                sep = "; ";
            }
            if self.opts.verbose {
                write!(out, "{sep}")?;
                self.dispatch_details(out, dispatch)?;
                sep = "; ";
            }
            if meta.dispatch_context {
                write!(out, "{sep}captured context=")?;
                self.note_operand(out, context)?;
                write!(out, ", target=")?;
                self.note_operand(out, target)?;
            }
        }
        out.write_all(meta.after_dispatch.as_bytes())
    }

    pub fn dispatch_name(&self, out: &mut impl Write, dispatch: &Dispatch) -> io::Result<()> {
        if dispatch.inline || self.entry_param(dispatch.base).is_some() {
            self.object(out, dispatch.base)?;
        } else {
            self.note_operand(out, dispatch.base)?;
        }
        if let Some(vptr) = dispatch.vptr {
            if vptr == 0 {
                write!(out, "->vtable")?;
            } else {
                write!(out, "->{}", field_name("vtable", vptr))?;
            }
            write!(out, "->{}", field_name("slot", dispatch.offset))
        } else {
            match &dispatch.field {
                Some(field) => write!(out, "->{}", identifier(&field.name)),
                None => write!(out, "->{}", field_name("slot", dispatch.offset)),
            }
        }
    }

    pub fn dispatch_details(&self, out: &mut impl Write, dispatch: &Dispatch) -> io::Result<()> {
        let offset = Offset(dispatch.offset.into());
        if let Some(vptr) = dispatch.vptr {
            write!(
                out,
                "vptr{}, slot{offset}; dispatch shape",
                Offset(vptr.into())
            )
        } else {
            let field = dispatch.field.as_ref().expect("a one-level dispatch field");
            if let Some(alts) = &field.alternatives {
                write!(out, "{offset}; {}: {}", field.evidence, note_text(alts))
            } else {
                write!(out, "{offset}; {}", field.evidence)
            }
        }
    }
}
