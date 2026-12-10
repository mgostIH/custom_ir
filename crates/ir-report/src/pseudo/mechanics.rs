use super::{cfg::{Cfg, index}, facts::{Def, Values, abi_elisions, entry_read_through, register_unchanged, value}};
use crate::dossier::Input;
use arch_common::ReturnAddress;
use ir_analysis::{extract::destination, frame::{SlotKind, SlotLifetime}};
use ir_core::{ast::*, memory::RegisterEffect, provenance::{Address, Site}};
use std::collections::{BTreeSet, HashMap};

#[derive(Default)]
pub(super) struct Mechanics<'a> {
    pub returns: Vec<Option<Vec<ReturnValue<'a>>>>,
    pub call_stack: Vec<Option<(&'a Operand, i64)>>,
    pub reads: BTreeSet<Site>,
    pub spilled: BTreeSet<RegId>,
}

#[derive(Clone, Copy)]
pub(super) enum ReturnValue<'a> {
    Expr(&'a Operand),
    Reg(RegId, Width),
}

impl<'a> ReturnValue<'a> {
    pub fn operand(self) -> Option<&'a Operand> {
        match self { Self::Expr(arg) => Some(arg), Self::Reg(..) => None }
    }
}

impl<'a> Mechanics<'a> {
    pub fn plan(input: &Input<'_>, entry: Address, body: &'a Function, cfg: &Cfg,
        values: &Values<'a>, dead: &mut [Vec<bool>], host_observed: bool) -> Self {
        let mut plan = Self {
            returns: vec![None; body.blocks.len()],
            call_stack: vec![None; body.blocks.len()],
            reads: BTreeSet::new(),
            spilled: BTreeSet::new(),
        };
        let frame = input.analysis.frames.get(&entry);
        let provenance = input.provenance.get(&entry);
        let abi = input.abi;
        let elide = abi_elisions(input);
        let fetch = abi.program_counter.filter(|&reg| elide && input.isa == "x86"
            && !host_observed
            && !body.blocks.iter().zip(dead.iter()).any(|(b, dead)| b.insts.iter().zip(dead).any(|(inst, &dead)| {
                !dead && matches!(inst.op, Op::ReadReg(r, _) if r == reg)
            })));
        for (n, block) in body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            if elide {
                for (i, inst) in block.insts.iter().enumerate() {
                    if let Op::WriteReg(reg, width) = inst.op
                        && let Some(def) = values.def(&inst.args[0])
                        && def.inst.op == Op::ReadReg(reg, width)
                        && register_unchanged(input, body, cfg, def.site, Site::Inst(id, i), reg)
                    { dead[n][i] = true; }
                }
            }
            let returning = frame.and_then(|f| f.machine_returns.get(&id));
            if let Some(ret) = returning {
                let mut results = Vec::new();
                for reg in abi.all_result_registers().filter(|&reg| Some(reg) != ret.scratch) {
                    if let Some((i, _)) = result_write(input, block, reg) {
                        results.push(ReturnValue::Expr(&block.insts[i].args[0]));
                        if elide && block.insts[i + 1..].iter().all(|other| {
                            !matches!(other.op, Op::ReadReg(r, _) if r == reg)
                                && input.memory.register_effect(&other.op) == RegisterEffect::Preserve
                        }) { dead[n][i] = true; }
                    } else if input.analysis.signatures.get(&entry).is_some_and(|s| s.outputs.contains_key(&reg))
                        && let Some(width) = inherited_result(input, entry, body, cfg, n, reg, &mut 128)
                    {
                        results.push(ReturnValue::Reg(reg, width));
                    }
                }
                plan.returns[n] = Some(results);
                if elide && matches!(abi.return_address, ReturnAddress::Stack { .. }) {
                    if let Term::IndirectJump { target, .. } = &block.term
                        && let Some(Def { inst, site: site @ Site::Inst(b, _), .. }) = values.def(target)
                        && b == id
                        && let Op::ReadMem(access) = inst.op
                        && access.width == abi.pointer_width
                        // Target identity alone does not establish access alignment for a copied return word.
                        && (access.align == 1
                            || u64::from(abi.stack_alignment).is_multiple_of(u64::from(access.align))
                                && frame.is_some_and(|f| f.slots.values().any(|slot| {
                                    slot.width == access.width
                                        && slot.offset.rem_euclid(i64::from(access.align)) == 0
                                        && slot.reads.contains(&site)
                                })))
                    {
                        plan.reads.insert(site);
                    }
                    if let Some(i) = block.insts.iter().rposition(|i| matches!(i.op, Op::WriteReg(r, _) if r == abi.stack_pointer))
                        && block.insts[i+1..].iter().all(|i| {
                            !matches!(i.op, Op::ReadReg(r, _) if r == abi.stack_pointer)
                                && input.memory.register_effect(&i.op) == RegisterEffect::Preserve
                        })
                    { dead[n][i] = true; }
                }
                if elide && !host_observed
                    && matches!(abi.return_address, ReturnAddress::Interwork { .. } | ReturnAddress::Link { .. })
                {
                    for (i, inst) in block.insts.iter().enumerate() {
                        let Op::WriteReg(reg, _) = inst.op else { continue; };
                        let mode = matches!(abi.return_address, ReturnAddress::Interwork { .. })
                            && input.supplements.reg_names.and_then(|name| name(reg)) == Some("t");
                        if (Some(reg) == abi.program_counter || mode
                            || (reg == abi.stack_pointer && frame.is_some_and(|f| f.preserved_registers.contains(&reg))))
                            && block.insts[i + 1..].iter().all(|other| {
                                !matches!(other.op, Op::ReadReg(r, _) if r == reg)
                                    && input.memory.register_effect(&other.op) == RegisterEffect::Preserve
                            })
                        {
                            dead[n][i] = true;
                        }
                    }
                }
            }
            if elide && input.isa == "x86" {
                if let Some(reg) = fetch {
                    for (i, inst) in block.insts.iter().enumerate() {
                        if matches!(inst.op, Op::WriteReg(r, _) if r == reg) { dead[n][i] = true; }
                    }
                }
                if matches!(block.term, Term::Call { .. })
                    && frame.is_some_and(|f| f.stack_pointer() == Some(abi.stack_pointer))
                    && let Some(source) = provenance.and_then(|p| p.get(&Site::Term(id))).and_then(|b| b.first())
                    && let Some(next) = source.address.pc.checked_add(source.bytes.len() as u64)
                    && let Some((sp, write)) = block.insts.iter().enumerate().rev().find(|(_, i)| matches!(i.op, Op::WriteReg(r, _) if r == abi.stack_pointer))
                    && let Some((base, offset)) = values.base_offset(&write.args[0])
                    && let Some((push, _)) = block.insts[..sp].iter().enumerate().rev().find(|(i, inst)| {
                        matches!(inst.op, Op::WriteMem(access) if access.width == abi.pointer_width && access.endian == Endian::Little && access.align == 1)
                            && inst.args[0] == write.args[0] && values.small(&inst.args[1]) == Some(next)
                            && provenance.and_then(|p| p.get(&Site::Inst(id, *i))).and_then(|b| b.first()).is_some_and(|s| s.address == source.address)
                    })
                    && block.insts[push+1..].iter().all(|i| {
                        !matches!(i.op, Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadReg(..))
                            && input.memory.register_effect(&i.op) == RegisterEffect::Preserve
                    })
                {
                    dead[n][push] = true;
                    dead[n][sp] = true;
                    let pre_push = offset.wrapping_add(i64::from(abi.call_return_stack_adjust));
                    let unchanged = pre_push == 0 && values.def(base).is_some_and(|def| {
                        def.inst.op == Op::ReadReg(abi.stack_pointer, abi.pointer_width)
                            && register_unchanged(input, body, cfg, def.site, Site::Inst(id, sp), abi.stack_pointer)
                    });
                    if !unchanged { plan.call_stack[n] = Some((base, pre_push)); }
                }
            }
        }
        if elide && !host_observed && let Some(frame) = frame {
            plan.spills(input, entry, body, cfg, values, dead, frame);
        }
        plan
    }

    #[allow(clippy::too_many_arguments, reason = "use the existing frame and CFG proofs")]
    fn spills(&mut self, input: &Input<'_>, entry: Address, body: &'a Function, cfg: &Cfg, values: &Values<'a>,
        dead: &mut [Vec<bool>], frame: &ir_analysis::frame::Frame) {
        let inst = |site| match site {
            Site::Inst(b, i) => &body.blocks[index(b)].insts[i],
            Site::Term(_) => unreachable!("frame access site"),
        };
        let mut uses = HashMap::<ValueId, (usize, Option<Site>)>::new();
        let mut note_use = |arg: &Operand, site| {
            if let Some(id) = value(arg) {
                uses.entry(id).and_modify(|u| u.0 += 1).or_insert((1, site));
            }
        };
        for (n,b) in body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            for (i, inst) in b.insts.iter().enumerate().filter(|(i, _)| !dead[n][*i]) {
                for arg in &inst.args { note_use(arg, Some(Site::Inst(id, i))); }
            }
            b.term.visit_operands(|arg| note_use(arg, None));
            for arg in self.returns[n].iter().flatten().filter_map(|r| r.operand()) { note_use(arg, None); }
        }
        for web in &frame.scoped {
            let [save @ Site::Inst(block, i)] = web.writes.as_slice() else { continue; };
            if web.realigned.is_some() || web.has_entry || web.reads.is_empty()
                || frame.slots.get(&(web.offset, web.width)).is_none_or(|slot| {
                    slot.kind != SlotKind::Local || slot.lifetime != SlotLifetime::NonEscaping
                        || slot.writes != web.writes || slot.reads != web.reads
                }) { continue; }
            let store = inst(*save);
            let Op::WriteMem(store_access) = store.op else { continue; };
            // The ABI describes alignment at entry, after any call push.
            if !input.abi.stack_alignment.is_multiple_of(store_access.align)
                || web.offset.rem_euclid(i64::from(store_access.align)) != 0
            { continue; }
            let Some(def) = values.def(&store.args[1]) else { continue; };
            let Op::ReadReg(reg, width) = def.inst.op else { continue; };
            let link = match input.abi.return_address {
                ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } => Some(reg),
                ReturnAddress::None | ReturnAddress::Stack { .. } => None,
            };
            if width != web.width || !(input.abi.callee_saved.contains(&reg) || Some(reg) == link)
                || !frame.preserved_registers.contains(&reg)
                || !entry_read_through(input, body, cfg, def.site, reg, |block, term| {
                    call_preserves(input, entry, block, term, reg)
                })
            { continue; }
            let restore = |load| {
                let load = inst(load);
                let Op::ReadMem(load_access) = load.op else { return None; };
                if load_access != store_access { return None; }
                let (1, Some(site @ Site::Inst(b, i))) = *uses.get(&load.results[0].id)? else { return None; };
                // A restore can precede a shared epilogue, but cannot supply
                // an actual architectural read anywhere on that corridor.
                (matches!(inst(site).op, Op::WriteReg(r, w) if r == reg && w == width)
                    && cfg.dominates(index(*block), index(b))
                    && restore_reaches_return(input, body, frame, b, i + 1, reg)).then_some(site)
            };
            if web.reads.iter().copied().all(|load| restore(load).is_some()) {
                dead[index(*block)][*i] = true;
                self.spilled.insert(reg);
                for load in web.reads.iter().copied() {
                    self.reads.insert(load);
                    if let Some(Site::Inst(b, i)) = restore(load) { dead[index(b)][i] = true; }
                }
            }
        }
    }
}

fn restore_reaches_return(
    input: &Input<'_>, body: &Function, frame: &ir_analysis::frame::Frame,
    start: BlockId, after: usize, reg: RegId,
) -> bool {
    let mut work = vec![(start, after)];
    let mut seen = BTreeSet::new();
    let mut returns = false;
    while let Some((id, from)) = work.pop() {
        if !seen.insert((id, from)) { continue; }
        let block = &body.blocks[index(id)];
        if block.insts[from..].iter().any(|other| {
            matches!(other.op, Op::ReadReg(r, _) if r == reg)
                || input.memory.register_effect(&other.op) != RegisterEffect::Preserve
        }) {
            return false;
        }
        match block.term {
            Term::Return(_) => returns = true,
            Term::IndirectJump { .. } if frame.machine_returns.contains_key(&id) => returns = true,
            Term::Call { .. } if input.abi.is_arg_register(reg) => return false,
            Term::TrapExit(_) | Term::IndirectJump { .. } => return false,
            Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } => {
                work.extend(block.term.edges().map(|edge| (edge.block, 0)));
            }
        }
    }
    returns
}

fn result_write(input: &Input<'_>, block: &Block, reg: RegId) -> Option<(usize, Width)> {
    for (i, inst) in block.insts.iter().enumerate().rev() {
        if let Op::WriteReg(r, width) = inst.op && r == reg { return Some((i, width)); }
        if input.memory.register_effect(&inst.op) == RegisterEffect::Clobber { break; }
    }
    None
}

fn inherited_result(input: &Input<'_>, entry: Address, body: &Function, cfg: &Cfg, n: usize,
    reg: RegId, fuel: &mut usize) -> Option<Width> {
    *fuel = fuel.checked_sub(1)?;
    if n == 0 || body.blocks[n].insts.iter().any(|i| input.memory.register_effect(&i.op) == RegisterEffect::Clobber) {
        return None;
    }
    let from = |&p: &usize, fuel: &mut usize| {
        let b = &body.blocks[p];
        if matches!(b.term, Term::Call { .. }) {
            let block = BlockId(p as u32);
            if let Some((_, value)) = input.analysis.returns_at(entry, block)?.iter().find(|&(r, _)| r == reg) {
                return Some(value.width());
            }
            return None;
        }
        result_write(input, b, reg).map(|(_, width)| width)
            .or_else(|| inherited_result(input, entry, body, cfg, p, reg, fuel))
    };
    let (first, rest) = cfg.pred[n].split_first()?;
    let width = from(first, fuel)?;
    rest.iter().all(|p| from(p, fuel) == Some(width)).then_some(width)
}

pub(super) fn call_preserves(input: &Input<'_>, entry: Address, block: BlockId, term: &Term, reg: RegId) -> bool {
    let target = destination(term).or_else(|| input.analysis.calls.get(&(entry, block)).and_then(|call| call.target));
    if let Some(callee) = target {
        if input.analysis.preserves_at_call(callee, reg) { return true; }
        if input.analysis.closed_writes.contains_key(&callee) { return false; }
    }
    abi_elisions(input) && input.abi.callee_saved.contains(&reg)
}
