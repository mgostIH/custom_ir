use super::{
    PresentationOverlay,
    cfg::{Cfg, index},
    facts::{CallFlagReads, abi_elisions},
    mechanics::call_preserves,
    render::Listing,
};
use crate::dossier::Input;
use arch_common::{Abi, ArgBankLayout};
use ir_analysis::extract::destination;
use ir_core::{
    ast::{BlockId, Function, Op, RegId, Term, TrapReason},
    memory::RegisterEffect,
    provenance::{Address, Site},
};
use ir_index::{Completeness, FunctionSummary, SiteKind, SiteOrigin, display::Offset, symbol};
use std::{
    borrow::Cow,
    io::{self, Write},
};

pub(super) fn name<'a>(
    input: &'a Input<'_>,
    overlay: Option<&'a dyn PresentationOverlay>,
    entry: Address,
) -> Cow<'a, str> {
    if let Some(name) = overlay.and_then(|o| o.function_name(entry)).or_else(|| {
        input
            .supplements
            .project
            .and_then(|p| p.function_name(entry))
    }) {
        return super::render::identifier(name);
    }
    let symbol = input
        .supplements
        .names
        .and_then(|names| names.get(&entry).map(String::as_str))
        .or_else(|| {
            input
                .supplements
                .index
                .and_then(|index| index.function_name(entry))
        })
        .or_else(|| input.functions.get(&entry).map(|body| body.name.as_str()));
    match symbol {
        Some(name) => symbol::qualified(name).map_or_else(
            || super::render::identifier(name.split_once('!').map_or(name, |(_, symbol)| symbol)),
            |parts| Cow::Owned(super::render::identifier(&parts.join("::")).into_owned()),
        ),
        None => Cow::Owned(format!("sub_{:x}", entry.pc)),
    }
}

#[derive(Default)]
pub(super) struct CallArgs {
    pub known: bool,
    /// Ordered ABI ports, with an optional same-block assignment folded at the call.
    pub regs: Vec<(RegId, Option<usize>)>,
    pub observes_host: bool,
    pub extra_reads: std::collections::BTreeSet<RegId>,
}

fn ordered_args(abi: &Abi<'_>, mut included: impl FnMut(RegId) -> bool) -> Vec<RegId> {
    if abi.arg_banks == ArgBankLayout::LeadingFpPrefix {
        return abi.fp_args.iter().chain(abi.args).copied().filter(|&r| included(r)).collect();
    }
    let mut regs = Vec::new();
    // Independent banks carry no relative source-parameter order. Interleave
    // equal bank ordinals for display, keeping the ordering within each bank.
    for i in 0..abi.args.len().max(abi.fp_args.len()) {
        let integer = abi.args.get(i).copied().filter(|&r| included(r));
        let fp = abi.fp_args.get(i).copied().filter(|&r| included(r));
        if let Some(reg) = integer {
            regs.push(reg);
        }
        // A prepared integer lane can be scratch. It cannot disprove FP
        // preparations in this slot or a later slot of the O32 leading bank.
        regs.extend(fp);
    }
    regs
}

fn grouped_slot(abi: &Abi<'_>, args: &[(RegId, Option<usize>)], reg: RegId) -> Option<usize> {
    if abi.arg_banks != ArgBankLayout::PositionalPaired { return None; }
    let slot = abi.fp_args.iter().position(|&r| r == reg)
        .or_else(|| abi.args.iter().position(|&r| r == reg))?;
    let fp = *abi.fp_args.get(slot)?;
    args.iter().any(|&(r, _)| r == fp).then_some(slot)
}

/// An argument port must be prepared on every feasible path into the call.
/// Search backwards for a path to entry or a clobber without a preparation.
fn prepared_args(
    input: &Input<'_>, entry: Address, body: &Function, cfg: &Cfg, n: usize,
    dead: &[Vec<bool>],
) -> Vec<RegId> {
    let ranges = input.analysis.ranges.get(&entry);
    if ranges.is_some_and(|r| !r.reachable(BlockId(n as u32))) { return Vec::new(); }
    let mut seen = vec![false; body.blocks.len()];
    let mut work = Vec::new();
    ordered_args(input.abi, |reg| {
        seen.fill(false);
        work.clear();
        work.push(n);
        seen[n] = true;
        while let Some(k) = work.pop() {
            let block = &body.blocks[k];
            let last = block.insts.iter().zip(&dead[k]).rev().find(|&(inst, dead)| {
                !*dead && (matches!(inst.op, Op::WriteReg(r, _) if r == reg)
                    || input.memory.register_effect(&inst.op) == RegisterEffect::Clobber)
            });
            if let Some((inst, _)) = last {
                if !matches!(inst.op, Op::WriteReg(r, _) if r == reg) { return false; }
                continue;
            }
            if k == 0 { return false; }
            let mut has_pred = false;
            for &p in &cfg.pred[k] {
                let term = &body.blocks[p].term;
                let from = BlockId(p as u32);
                if ranges.is_none_or(|r| r.reachable(from)
                    && term.edges().enumerate().any(|(i, e)| index(e.block) == k && r.reachable_edge(body, from, i)))
                {
                    has_pred = true;
                    if matches!(term, Term::Call { .. }) && !call_preserves(input, entry, from, term, reg) {
                        return false;
                    }
                    if seen[p] { continue; }
                    seen[p] = true;
                    work.push(p);
                }
            }
            if !has_pred { return false; }
        }
        true
    })
}

impl Listing<'_, '_, '_> {
    pub(super) fn plan_calls(&mut self, observers: &CallFlagReads) {
        for (n, b) in self.body.blocks.iter().enumerate() {
            let term = &b.term;
            if !matches!(term, Term::Call { .. }) { continue; }
            let block = BlockId(n as u32);
            let direct = destination(term);
            let callee = direct.or_else(|| self.input.analysis.calls.get(&(self.entry, block))?.target);
            let effects = callee.and_then(|c| self.effects.get(&c));
            let live = effects.filter(|e| e.register_transfer_safe());
            let indexed = direct.and_then(|c| self.input.supplements.index?.summary(c))
                .filter(|r| r.failure.is_none() && !r.unmodeled && !r.unmodeled_here
                    && !r.effects.unknown_call && !r.effects.unresolved_indirect);
            let resident = callee.and_then(|c| self.input.functions.get(&c));
            let indexed = indexed.filter(|_| resident.is_none());
            let resident_unmodeled = resident.is_some_and(|body| body.blocks.iter().any(|b| {
                matches!(b.term, Term::TrapExit(TrapReason::Unimplemented))
                    || b.insts.iter().any(|i| i.op == Op::Trap(TrapReason::Unimplemented))
            }));
            let known = !resident_unmodeled
                && callee.is_none_or(|c| !self.input.analysis.unmodeled.contains(&c))
                && (live.is_some() || resident.is_none() && indexed.is_some());
            let regs = if known {
                ordered_args(self.input.abi, |reg| {
                    live.is_some_and(|e| e.register_inputs.contains(&reg))
                        || indexed.is_some_and(|r| r.inputs.contains(&reg.0))
                })
            } else {
                prepared_args(self.input, self.entry, self.body, self.cfg, n, &self.dead)
            };
            let observes_host = observers.observes_call(self.entry, block, callee);
            let extra_reads = effects.into_iter().flat_map(|e| &e.raw_register_inputs)
                .chain(callee.and_then(|c| self.input.analysis.signatures.get(&c))
                    .into_iter().flat_map(|s| s.inputs.keys()))
                .copied().chain(indexed.into_iter().flat_map(|r| r.inputs.iter().copied().map(RegId)))
                .collect();
            self.call_args[n] = CallArgs {
                known,
                observes_host,
                extra_reads,
                regs: regs.into_iter().map(|reg| (reg, None)).collect(),
            };
        }
    }

    pub(super) fn fold_call_assignments(&mut self) {
        if !abi_elisions(self.input) { return; }
        for (n, CallArgs { regs, observes_host, .. }) in self.call_args.iter_mut().enumerate() {
            if *observes_host { continue; }
            let b = &self.body.blocks[n];
            let Term::Call { continuation, .. } = &b.term else { continue; };
            for (reg, assignment) in regs {
                if self.live_regs_in[index(continuation.block)].contains(reg) { continue; }
                for (i, inst) in b.insts.iter().enumerate().rev() {
                    if self.dead[n][i] { continue; }
                    if self.input.memory.register_effect(&inst.op) != RegisterEffect::Preserve
                        || matches!(inst.op, Op::ReadReg(r, _) if r == *reg)
                    { break; }
                    if matches!(inst.op, Op::WriteReg(r, _) if r == *reg) {
                        *assignment = Some(i);
                        self.dead[n][i] = true;
                        self.rendered[n].push(&inst.args[0]);
                        break;
                    }
                }
            }
        }
    }
}

impl Listing<'_, '_, '_> {
    pub fn call(&self, out: &mut impl Write, n: usize, term: &Term) -> io::Result<()> {
        let Term::Call {
            context, target, ..
        } = term
        else {
            unreachable!()
        };
        let block = BlockId(n as u32);
        let site = Site::Term(block);
        self.call_stack(out, n)?;
        let source = self
            .provenance
            .and_then(|p| p.get(&site))
            .and_then(|b| b.first())
            .map(|s| s.address);
        let index = self.input.supplements.index;
        let row = (!self.input.discovery.is_declared(self.entry)
            && !self.input.discovery.is_proved_receipt(self.entry))
        .then(|| index?.summary(self.entry))
        .flatten();
        let records = || {
            row.and_then(|r| r.indirect_sites.as_deref())
                .unwrap_or_default()
                .iter()
                .filter(|r| {
                    matches!(r.kind, SiteKind::ComputedCall | SiteKind::TrampolineCall)
                        && source.is_some_and(|s| r.source == Some(s.into()))
                })
        };
        let legacy = || {
            source
                .filter(|_| row.is_some())
                .into_iter()
                .flat_map(|source| {
                    index
                        .into_iter()
                        .flat_map(move |idx| idx.indirect_at(self.entry, source))
                })
        };
        let direct = destination(term);
        let call = self.input.analysis.calls.get(&(self.entry, block));
        let callee = direct.or_else(|| call.and_then(|c| c.target));
        let indexed = callee
            .and_then(|c| index?.summary(c))
            .filter(|r| r.failure.is_none());
        let signature = call.map(|c| &c.signature);
        let live = callee.and_then(|c| self.effects.get(&c));
        let dispatch = if direct.is_none() {
            self.dispatch(target, site, records().find_map(|r| r.evidence.slot))
        } else {
            None
        };
        if let Some(direct) = direct {
            write!(out, "{}", name(self.input, self.overlay, direct))?;
        } else if let Some(dispatch) = &dispatch {
            if dispatch.inline {
                self.dispatch_name(out, dispatch, site)?;
                write!(out, " /* ")?;
                self.dispatch_details(out, dispatch)?;
                write!(out, " */")?;
            } else {
                self.operand(out, target, false)?;
            }
        } else {
            write!(out, "indirect(")?;
            self.operand(out, context, false)?;
            write!(out, ", ")?;
            self.operand(out, target, false)?;
            write!(out, ")")?;
        }
        write!(out, "(")?;
        let ranges = self
            .input
            .analysis
            .ranges
            .get(&self.entry)
            .filter(|r| r.reachable(block));
        let live_arg = |reg: RegId| {
            live.is_some_and(|e| e.register_inputs.contains(&reg))
                || signature.is_some_and(|s| s.inputs.contains_key(&reg))
                || indexed.is_some_and(|r| r.inputs.contains(&reg.0))
        };
        let resident = callee.and_then(|c| self.input.functions.get(&c));
        let indexed_unmodeled = indexed.is_some_and(|row| row.unmodeled || row.unmodeled_here);
        let resident_unmodeled = resident.is_some_and(|body| {
            indexed_unmodeled
                || callee.is_some_and(|c| self.input.analysis.unmodeled.contains(&c))
                || body.blocks.iter().any(|block| {
                    matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
                        || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
                })
        });
        let arguments_known = !resident_unmodeled && (live.is_some_and(|e| e.register_transfer_safe())
            || direct.is_some()
                && (signature.is_some() && resident.is_some()
                    || indexed.is_some() && !indexed_unmodeled));
        if self.opts.strict {
            let mut regs = self.input.abi.all_arg_registers().filter(|&r| live_arg(r)).peekable();
            if !arguments_known {
                write!(out, "?{}", if regs.peek().is_some() { "; " } else { "" })?;
            }
            for (i, reg) in regs.enumerate() {
                if i != 0 { write!(out, ", ")?; }
                write!(out, "{}", self.reg(reg))?;
                if let Some((lo, hi)) = ranges.and_then(|r| r.register(block, reg)).and_then(|v| v.unsigned())
                    && lo == hi && self.has_address_label(lo)
                {
                    write!(out, " = ")?;
                    self.address(out, lo)?;
                }
            }
            write!(out, ");")?;
        } else {
            let args = &self.call_args[n];
            for (i, &(reg, assignment)) in args.regs.iter().enumerate() {
                if i != 0 { write!(out, ", ")?; }
                // Win64 may prepare both lanes of one slot (e.g. varargs).
                // Keep both pieces of evidence without inventing a second slot.
                let slot = |reg| grouped_slot(self.input.abi, &args.regs, reg);
                let group = slot(reg);
                let grouped = |other: usize| group.is_some() && args.regs.get(other).is_some_and(|&(r, _)| slot(r) == group);
                let before = i != 0 && grouped(i - 1);
                let after = grouped(i + 1);
                if !before && after { write!(out, "{{")?; }
                write!(out, "{}", self.reg(reg))?;
                if let Some(i) = assignment {
                    write!(out, " = ")?;
                    self.operand(out, &self.body.blocks[n].insts[i].args[0], false)?;
                } else if let Some((lo, hi)) = ranges.and_then(|r| r.register(block, reg)).and_then(|v| v.unsigned())
                    && lo == hi && self.has_address_label(lo)
                {
                    write!(out, " = ")?;
                    self.address(out, lo)?;
                }
                if before && !after { write!(out, "}}")?; }
            }
            write!(out, ");")?;
            if !args.known { write!(out, " /* open call: arity unproved */")?; }
        }
        if self.opts.strict {
            write!(out, " /* L1: {term} */")?;
        }
        if let Some(dispatch) = &dispatch {
            if !dispatch.inline {
                write!(out, " /* captured dispatch: ")?;
                self.dispatch_name(out, dispatch, site)?;
                write!(out, "; ")?;
                self.dispatch_details(out, dispatch)?;
                write!(out, " */")?;
            }
            write!(out, " /* captured context=")?;
            self.operand(out, context, false)?;
            write!(out, ", target=")?;
            self.operand(out, target, false)?;
            write!(out, " */")?;
        }
        if let Some(callee) = callee {
            write!(
                out,
                " /* {}callee: {:#x} (ctx {})",
                if direct.is_some() { "" } else { "proved " },
                callee.pc,
                callee.context.0
            )?;
            if direct.is_none() {
                write!(out, " {}", name(self.input, self.overlay, callee))?;
            }
            write!(out, " */")?;
        }
        if !self.opts.strict && !self.opts.verbose && direct.is_some() && resident.is_none()
            && self.call_args[n].known
            && let Some(row) = indexed
        {
            write!(out, " /* snapshot arguments: index ABI/memory")?;
            for (applies, premise) in [
                (row.declared || row.declared_here, "declared-contract"),
                (row.proved_receipt || row.proved_receipt_here, "proved-receipt"),
                (row.linked_library, "linked-library"),
            ] {
                if applies { write!(out, "; {premise}")?; }
            }
            write!(out, " */")?;
        }
        let mut evidence = false;
        for record in records() {
            evidence = true;
            let confidence = match record.completeness {
                Completeness::Exhaustive => "exhaustive",
                Completeness::Corroborated => "corroborated",
                Completeness::Open => "open indirect",
            };
            let scope = match record.origin {
                SiteOrigin::Field
                    if record.reason.as_deref() == Some("shape_scoped_callback_field") =>
                {
                    " receiver-scoped"
                }
                SiteOrigin::Field => " field",
                SiteOrigin::Table | SiteOrigin::TableRun => " table",
                SiteOrigin::Constant | SiteOrigin::Param | SiteOrigin::Unclassified => "",
            };
            write!(
                out,
                " /* {confidence}: {}{scope} targets",
                record.targets.len()
            )?;
            if !self.opts.verbose && !self.opts.strict {
                if let Some(slot) = record.evidence.slot {
                    write!(out, " ({slot})")?;
                }
                if !record.evidence.conditions.is_empty() {
                    write!(out, "; {}", record.evidence.conditions)?;
                }
                if !record.targets.is_empty() { write!(out, ", --verbose for list")?; }
                write!(out, " */")?;
                continue;
            }
            if let Some(slot) = record.evidence.slot {
                write!(out, " {slot}")?;
            }
            if let Some(location) = record.location {
                write!(out, " from ")?;
                write!(out, "{location:#x}")?;
            }
            self.targets(out, record.targets.iter().copied().map(Address::from))?;
            if !record.evidence.conditions.is_empty() {
                write!(out, " {}", record.evidence.conditions)?;
            }
            if let Some(reason) = &record.reason {
                write!(out, "; {}", super::render::note_text(reason))?;
            }
            if let Some(table) = &record.evidence.parameter_table {
                write!(
                    out,
                    "; table({}{}; stride={})",
                    self.reg(RegId(table.register)),
                    Offset(table.offset.into()),
                    Offset(table.stride.into())
                )?;
            }
            write!(out, " */")?;
        }
        if !evidence {
            for edge in legacy() {
                if let Some(confidence) = edge.kind.indirect_confidence() {
                    evidence = true;
                    write!(out, " /* {confidence}: {}", edge.kind)?;
                    if let Some(location) = edge.location {
                        write!(out, " from {location:#x}")?;
                    }
                    if self.opts.verbose || self.opts.strict {
                        self.targets(out, [edge.target.into()].into_iter())?;
                    } else {
                        write!(out, ", --verbose for target")?;
                    }
                    write!(out, " */")?;
                }
            }
        }
        if !evidence && direct.is_none() {
            write!(out, " /* open indirect */")?;
        }
        if let Some(ranges) = ranges {
            for reg in self.input.abi.all_arg_registers().filter(|&r| {
                if self.opts.strict { live_arg(r) } else { self.call_args[n].regs.iter().any(|&(reg, _)| reg == r) }
            }) {
                if let Some((lo, hi)) = ranges.register(block, reg).and_then(|v| v.unsigned())
                    && lo != hi
                    && ranges
                        .register(block, reg)
                        .is_some_and(|v| v != ir_analysis::value::AbsVal::top(v.width()))
                {
                    write!(out, " /* proved: {} in [{lo}, {hi}] */", self.reg(reg))?;
                }
            }
        }
        if live.is_none_or(|e| {
            e.unknown_call
                || e.unresolved_indirect
                || e.unknown_memory_read
                || e.unknown_memory_write
        }) {
            write!(out, " /* unknown effects */")?;
        }
        if indexed.is_some_and(index_unknown) {
            write!(out, " /* snapshot: unknown effects */")?;
        }
        Ok(())
    }

    fn targets(
        &self,
        out: &mut impl Write,
        targets: impl ExactSizeIterator<Item = Address>,
    ) -> io::Result<()> {
        let n = targets.len();
        let limit = if self.opts.verbose {
            n
        } else {
            self.opts.max_inline_callees
        };
        for (i, target) in targets.take(limit).enumerate() {
            write!(
                out,
                "{}{} ({:#x}:c{})",
                if i == 0 { ": " } else { ", " },
                name(self.input, self.overlay, target),
                target.pc,
                target.context.0
            )?;
        }
        if n > limit {
            write!(out, " … ({} more)", n - limit)?;
        }
        Ok(())
    }
}

fn index_unknown(row: &FunctionSummary) -> bool {
    row.unmodeled
        || row.effects.unknown_call
        || row.effects.unresolved_indirect
        || row.effects.unknown_read
        || row.effects.unknown_write
}
#[cfg(test)]
mod tests {
    use super::*;

    fn check(layout: ArgBankLayout, ints: &[&str], fps: &[&str], prepared: &[&str], expected: &str) {
        let args: Vec<_> = (0..ints.len() as u16).map(RegId).collect();
        let fp_args: Vec<_> = (args.len() as u16..(args.len() + fps.len()) as u16).map(RegId).collect();
        let abi = Abi {
            name: "test",
            stack_pointer: RegId(40),
            program_counter: None,
            stack_alignment: 8,
            call_return_stack_adjust: 0,
            call_stack_home: 0,
            pointer_width: ir_core::ast::Width::B64,
            pointer_displacement: arch_common::PointerDisplacement::Native,
            return_address: arch_common::ReturnAddress::None,
            literal_pool_address: None,
            code_pointer: |_| None,
            args: &args,
            results: &[],
            fp_args: &fp_args,
            fp_results: &[],
            arg_banks: layout,
            callee_saved: &[],
        };
        let names: Vec<_> = ints.iter().chain(fps).copied().collect();
        let args: Vec<_> = ordered_args(&abi, |r| prepared.contains(&names[usize::from(r.0)]))
            .into_iter().map(|r| names[usize::from(r.0)]).collect();
        assert_eq!(format!("({})", args.join(", ")), expected);
    }

    #[test]
    fn win64_uses_only_prepared_integer_or_fp_slots() {
        let ints = ["rcx", "rdx", "r8", "r9"];
        let fps = ["xmm0", "xmm1", "xmm2", "xmm3"];
        for (prepared, expected) in [
            (&["r9", "xmm2", "rcx", "rdx"][..], "(rcx, rdx, xmm2, r9)"),
            (&["xmm1", "rcx"][..], "(rcx, xmm1)"),
            (&[][..], "()"),
        ] {
            check(ArgBankLayout::PositionalPaired, &ints, &fps, prepared, expected);
        }
    }

    #[test]
    fn sysv_banks_advance_independently() {
        check(ArgBankLayout::Independent, &["rdi", "rsi"], &["xmm0", "xmm1"],
            &["rsi", "rdi", "xmm0"], "(rdi, xmm0, rsi)");
    }

    #[test]
    fn o32_fp_bank_is_a_leading_prefix() {
        let ints = ["$a0", "$a1", "$a2", "$a3"];
        let fps = ["$f12", "$f14"];
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &fps, "($f12, $f14)");
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &["$a0", "$f12", "$f14"], "($f12, $f14, $a0)");
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &["$f14"], "($f14)");
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &["$f12", "$a1"], "($f12, $a1)");
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &["$f12", "$f14", "$a2"], "($f12, $f14, $a2)");
        let abi = Abi { args: &[RegId(0), RegId(1), RegId(2), RegId(3)],
            fp_args: &[RegId(4), RegId(5)], ..arch_mips::O32 };
        let args = [(RegId(4), None), (RegId(5), None), (RegId(2), None)];
        assert_eq!(args.map(|(r, _)| grouped_slot(&abi, &args, r)), [None; 3]);
    }
}

