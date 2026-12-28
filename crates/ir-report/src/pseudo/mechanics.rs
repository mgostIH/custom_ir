use super::{cfg::{Cfg, index}, facts::{Def, Demand, RegisterReturns, Values, abi_elisions, entry_read_through, register_unchanged, value}};
use super::calls::CallArgs;
use crate::dossier::Input;
use arch_common::ReturnAddress;
use ir_analysis::{codeptr, extract::destination, frame::{SlotKind, SlotLifetime}};
use ir_core::{ast::*, memory::RegisterEffect, provenance::{Address, Site}};
use std::collections::{BTreeSet, HashMap};

#[derive(Default)]
pub(super) struct Mechanics<'a> {
    pub returns: Vec<Option<Vec<ReturnValue<'a>>>>,
    pub call_stack: Vec<Option<(&'a Operand, i64)>>,
    pub call_pushes: Vec<Option<usize>>,
    pub reads: BTreeSet<Site>,
    /// Proving the BX token does not discharge a bus transaction.
    pub observed_link_reads: BTreeSet<Site>,
    /// Final PC writes independently proved equal to the return target.
    pub implicit_return_pc: BTreeSet<BlockId>,
    /// Proved stack link tokens committed to an ABI-volatile BX carrier.
    /// Finalize only after the hidden transfer's register captures die.
    pub link_carriers: Vec<(BlockId, usize, RegId)>,
    pub spilled: BTreeSet<RegId>,
    pub implicit_restores: BTreeSet<RegId>,
    pub tails: Vec<bool>,
}

#[derive(Clone, Copy)]
pub(super) enum ReturnValue<'a> {
    Expr(&'a Operand),
    State(RegId, &'a Operand),
    Reg(RegId, Width),
}

impl<'a> ReturnValue<'a> {
    pub fn operand(self) -> Option<&'a Operand> {
        match self { Self::Expr(arg) | Self::State(_, arg) => Some(arg), Self::Reg(..) => None }
    }
}

pub(super) fn verified_tails(input: &Input<'_>, entry: Address, body: &Function, cfg: &Cfg, values: &Values<'_>) -> Vec<bool> {
    let mut tails = vec![false; body.blocks.len()];
    let Some(frame) = input.analysis.frames.get(&entry) else { return tails; };
    for site in frame_ready_tail_sites(input, entry, body, frame) {
        let n = index(site.block);
        let Term::IndirectJump { target, .. } = &body.blocks[n].term else { continue; };
        // A recognized load is not enough: distinguish a receiver-relative
        // dispatch from a one-level jump table or arbitrary loaded address.
        let transfer = matches!(site.origin, Some(codeptr::Origin::Constant(addr)) if known_tail_target(input, entry, addr))
            || receiver_dispatch(input, body, cfg, values, n, target);
        if transfer {
            tails[n] = input.abi.callee_saved.iter().copied().filter(|&reg| reg != input.abi.stack_pointer).all(|reg| {
                tail_preserves(input, entry, body, cfg, values, frame, n, reg)
            });
        }
    }
    tails
}

fn known_tail_target(input: &Input<'_>, entry: Address, addr: Address) -> bool {
    addr != entry && (input.functions.contains_key(&addr) || super::calls::indexed_callee(input, addr).is_some())
}

fn frame_ready_tail_sites(input: &Input<'_>, entry: Address, body: &Function, frame: &ir_analysis::frame::Frame) -> Vec<codeptr::IndirectSite> {
    let Some(ranges) = input.analysis.ranges.get(&entry) else { return Vec::new(); };
    if !body.blocks.iter().enumerate().any(|(n, b)| {
        matches!(b.term, Term::IndirectJump { .. }) && !frame.machine_returns.contains_key(&BlockId(n as u32))
    }) { return Vec::new(); }
    let known = |addr| known_tail_target(input, entry, addr);
    codeptr::collect(body, ranges, &codeptr::Context {
        abi: input.abi,
        image: None,
        entry: &known,
        entry_pc: &|pc| input.abi.code_pointer.decode(pc).is_some_and(known),
        trampolines: &codeptr::Evaluations::new(&Default::default(), 0),
        frame: Some(frame),
        closed_writes: &input.analysis.closed_writes,
        returns: &|_| None,
        indexed: &|_| None,
        constant: &|_| None,
        dispatch_loads: None,
    }).tail_sites
}

fn receiver_dispatch(input: &Input<'_>, body: &Function, cfg: &Cfg, values: &Values<'_>, n: usize, target: &Operand) -> bool {
    let Some(&receiver) = input.abi.args.first() else { return false; };
    let load_base = |arg| {
        let def = values.def(arg)?;
        let Op::ReadMem(access) = def.inst.op else { return None; };
        if access.width != input.abi.pointer_width { return None; }
        let ptr = &def.inst.args[0];
        Some(values.base_offset(ptr).map_or(ptr, |(base, _)| base))
    };
    let Some(base) = load_base(target).and_then(load_base) else { return false; };
    if let Some((i, _)) = result_write(input, &body.blocks[n], receiver) {
        return &body.blocks[n].insts[i].args[0] == base;
    }
    let Some(def) = values.def(base) else { return false; };
    def.inst.op == Op::ReadReg(receiver, input.abi.pointer_width)
        && register_unchanged(input, body, cfg, def.site, Site::Term(BlockId(n as u32)), receiver)
}

/// Check the reaching value on every incoming path. A private, single-store
/// frame web is a restore only when the stored value is that register at entry.
#[allow(clippy::too_many_arguments, reason = "borrowed per-site frame and CFG facts")]
fn tail_preserves(input: &Input<'_>, entry: Address, body: &Function, cfg: &Cfg, values: &Values<'_>,
    frame: &ir_analysis::frame::Frame, n: usize, reg: RegId,
) -> bool {
    let ranges = input.analysis.ranges.get(&entry);
    let preserves = |block, term: &Term| matches!(call_preservation(input, entry, block, term, reg),
        Preservation::Proved | Preservation::Assumed);
    let entry_capture = |arg: &Operand| values.def(arg).filter(|def| {
        matches!(def.inst.op, Op::ReadReg(r, _) if r == reg)
            && entry_read_through(input, body, cfg, def.site, reg, preserves)
    });
    let restored = |arg, width| restores_entry(body, values, Some(frame), arg, width, entry_capture);
    let mut seen = BTreeSet::new();
    let mut work = vec![n];
    while let Some(k) = work.pop() {
        if !seen.insert(k) { continue; }
        let relevant = body.blocks[k].insts.iter().rev().find(|inst| {
            matches!(inst.op, Op::WriteReg(r, _) if r == reg)
                || input.memory.register_effect(&inst.op) == RegisterEffect::Clobber
        });
        if let Some(inst) = relevant {
            if !matches!(inst.op, Op::WriteReg(_, width) if restored(&inst.args[0], width)) { return false; }
            continue;
        }
        for &p in &cfg.pred[k] {
            let term = &body.blocks[p].term;
            let id = BlockId(p as u32);
            if ranges.is_some_and(|ranges| !term.edges().enumerate()
                .any(|(i, e)| index(e.block) == k && ranges.reachable_edge(id, i))) { continue; }
            if matches!(term, Term::Call { .. }) && !preserves(id, term) { return false; }
            work.push(p);
        }
    }
    true
}

fn restores_entry<'a>(
    body: &Function, values: &Values<'a>, frame: Option<&ir_analysis::frame::Frame>,
    arg: &Operand, width: Width, entry_capture: impl Fn(&Operand) -> Option<Def<'a>>,
) -> bool {
    if entry_capture(arg).is_some_and(|def| matches!(def.inst.op, Op::ReadReg(_, w) if w == width)) { return true; }
    let Some(load) = values.def(arg) else { return false; };
    let Op::ReadMem(access) = load.inst.op else { return false; };
    frame.into_iter().flat_map(|frame| &frame.scoped).any(|web| {
        let [Site::Inst(block, i)] = web.writes.as_slice() else { return false; };
        if web.has_entry || web.width != width || !web.reads.contains(&load.site) { return false; }
        let save = &body.blocks[index(*block)].insts[*i];
        save.op == Op::WriteMem(access)
            && entry_capture(&save.args[1]).is_some_and(|def| matches!(def.inst.op, Op::ReadReg(_, w) if w == width))
    })
}

impl<'a> Mechanics<'a> {
    #[allow(clippy::too_many_arguments, reason = "borrowed frame and rendering facts")]
    pub fn plan(input: &Input<'_>, entry: Address, body: &'a Function, cfg: &Cfg,
        values: &Values<'a>, dead: &mut [Vec<bool>], host_observed: bool, tails: Vec<bool>, calls: &[CallArgs],
        observed: Option<&RegisterReturns>,
    ) -> Self {
        let mut plan = Self {
            returns: vec![None; body.blocks.len()],
            call_stack: vec![None; body.blocks.len()],
            call_pushes: vec![None; body.blocks.len()],
            reads: BTreeSet::new(),
            observed_link_reads: BTreeSet::new(),
            implicit_return_pc: BTreeSet::new(),
            link_carriers: Vec::new(),
            spilled: BTreeSet::new(),
            implicit_restores: BTreeSet::new(),
            tails,
        };
        let frame = input.analysis.frames.get(&entry);
        let provenance = input.provenance.get(&entry);
        let abi = input.abi;
        let elide = super::facts::frame_elisions(input, entry);
        let stack_pushes = elide && input.isa == "x86"
            && matches!(abi.return_address, ReturnAddress::Stack { .. })
            && abi.call_return_stack_adjust > 0
            && i64::from(abi.call_return_stack_adjust) == i64::from(abi.pointer_width.bits().div_ceil(8))
            && frame.is_some_and(|f| f.stack_pointer() == Some(abi.stack_pointer))
            && body.blocks.iter().any(|block| matches!(block.term, Term::Call { .. }));
        let local_unmodeled = stack_pushes && (input.analysis.unmodeled.contains(&entry) || body.blocks.iter().any(|block| {
            matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
                || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
        }));
        let push_sites: BTreeSet<_> = frame.filter(|_| stack_pushes && !local_unmodeled)
            .into_iter().flat_map(|f| f.slots.values())
            .filter(|slot| slot.width == abi.pointer_width
                && slot.offset.checked_add(i64::from(abi.call_return_stack_adjust)).is_some_and(|end| end <= 0))
            .flat_map(|slot| slot.writes.iter().copied()).collect();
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
                let interwork = input.isa == "gba" && matches!(abi.return_address, ReturnAddress::Interwork { .. });
                // A proved interworking exit witnesses the link token, not a
                // prototype. A POP into a volatile carrier is not a return lane.
                if interwork && elide && abi.name == "aapcs"
                    && let Some(owner) = input.functions.owner(&entry)
                    && std::ptr::eq(owner.function(), body)
                    && let Term::IndirectJump { context, target } = &block.term
                    && let Some(token) = ir_passes::returns::interwork_token(context, target, |a| values.def(a).map(|d| d.inst))
                    && let Some(raw) = values.def(token).and_then(|d| {
                        if let Op::ReadReg(r, Width::B32) = d.inst.op {
                            super::facts::reaching(input, body, cfg, d.site, r, Width::B32)
                        } else { Some(token) }
                    })
                    && let Some(load) = values.def(raw)
                    && let Site::Inst(load_block, at) = load.site
                    && load_block == id
                    && block.insts[at + 1..].iter().all(|inst| input.memory.register_effect(&inst.op) == RegisterEffect::Preserve)
                    && let Op::ReadMem(access) = load.inst.op
                    && access.width == Width::B32 && access.endian == Endian::Little
                    && matches!(access.align, 1 | 4)
                    && frame.is_some_and(|f| f.contract() == input.frame
                        && f.stack_pointer() == Some(abi.stack_pointer)
                        && f.slots.values().any(|slot| {
                            slot.width == access.width && slot.kind == SlotKind::Local
                                && slot.lifetime == SlotLifetime::NonEscaping && slot.offset <= -4
                                && abi.entry_stack_congruence().aligned_at(slot.offset, 4)
                                && slot.reads.contains(&load.site)
                        }))
                {
                    // The carrier commit and the read have separate observers.
                    // An immutable-image assumption never covers stack bytes.
                    if !host_observed && super::immutable::ordinary(owner.observation(), false) {
                        plan.reads.insert(load.site);
                    } else {
                        plan.observed_link_reads.insert(load.site);
                    }
                    for (i, inst) in block.insts.iter().enumerate() {
                        let Op::WriteReg(reg, Width::B32) = inst.op else { continue; };
                        if (Some(reg) == ret.scratch || matches!(reg.0, 2 | 3 | 12) && !abi.is_result_register(reg))
                            && !abi.callee_saved.contains(&reg)
                            && inst.args[0] == *raw && !observed.is_some_and(|regs| regs.contains_key(&reg))
                            && block.insts[i + 1..].iter().all(|other| {
                                !matches!(other.op, Op::WriteReg(r, _) if r == reg)
                                    && input.memory.register_effect(&other.op) == RegisterEffect::Preserve
                            })
                        {
                            plan.link_carriers.push((id, i, reg));
                        }
                    }
                }
                // Declining to promote a consumed lane never deletes its
                // architectural write.
                let mut primary_slice = BTreeSet::new();
                if elide && (abi.results.len() > 1 || abi.fp_results.len() > 1) {
                    let mut work: Vec<_> = abi.results.first().into_iter().chain(abi.fp_results.first())
                        .filter_map(|&reg| result_write(input, block, reg))
                        .map(|(i, _)| &block.insts[i].args[0]).collect();
                    while let Some(arg) = work.pop() {
                        if let Some(id) = value(arg) && primary_slice.insert(id) && let Some(def) = values.def(arg) {
                            if let Op::ReadReg(reg, width) = def.inst.op
                                && let Some(source) = super::facts::reaching(input, body, cfg, def.site, reg, width)
                            { work.push(source); }
                            work.extend(&def.inst.args);
                        }
                    }
                }
                for reg in abi.all_result_registers_with_companions().filter(|&reg| Some(reg) != ret.scratch) {
                    // A secondary lane inherited across a join is only an
                    // AAPCS result with a caller witness. Its physical writes
                    // remain governed by register liveness.
                    let secondary = interwork && abi.results.first() != Some(&reg)
                        && !observed.is_some_and(|regs| regs.get(&reg) == Some(&Demand::Witnessed));
                    if secondary && ret.scratch == abi.results.first().copied() {
                        continue;
                    }
                    if let Some((i, _)) = result_write(input, block, reg) {
                        let primary = if abi.is_result_companion(reg) {
                            None
                        } else if abi.results.contains(&reg) {
                            abi.results.first()
                        } else {
                            abi.fp_results.first()
                        };
                        if primary.is_some_and(|&primary| primary != reg)
                            && value(&block.insts[i].args[0]).is_some_and(|id| primary_slice.contains(&id))
                            && !observed.is_some_and(|regs| regs.get(&reg) == Some(&Demand::Witnessed))
                        { continue; }
                        // In non-strict mode, omit a constant-zero companion high-half
                        // return (e.g. vzeroupper / scalar VEX.128 clearing ymm0h) when
                        // nothing in the function signature witnesses that companion.
                        if elide
                            && abi.is_result_companion(reg)
                            && !observed.is_some_and(|regs| regs.contains_key(&reg))
                            && matches!(
                                &block.insts[i].args[0],
                                Operand::Imm(b)
                                    if b.as_biguint().map_or(
                                        b.low_u64() == 0,
                                        |v| v.iter_u64_digits().all(|d| d == 0)
                                    )
                            )
                        {
                            if block.insts[i + 1..].iter().all(|other| {
                                !matches!(other.op, Op::ReadReg(r, _) if r == reg)
                                    && input.memory.register_effect(&other.op) == RegisterEffect::Preserve
                            }) {
                                dead[n][i] = true;
                            }
                            continue;
                        }
                        let arg = &block.insts[i].args[0];
                        results.push(ReturnValue::State(reg, arg));
                        if elide && block.insts[i + 1..].iter().all(|other| {
                            !matches!(other.op, Op::ReadReg(r, _) if r == reg)
                                && input.memory.register_effect(&other.op) == RegisterEffect::Preserve
                        }) { dead[n][i] = true; }
                    } else if !secondary && input.analysis.signatures.get(&entry).is_some_and(|s| s.outputs.contains_key(&reg))
                        && let Some(width) = inherited_result(input, entry, body, cfg, n, reg, &mut 128)
                    {
                        results.push(ReturnValue::Reg(reg, width));
                    }
                }
                if interwork && let Some(&primary) = abi.results.first()
                    && ret.scratch != Some(primary) && !results.is_empty()
                    && !results.iter().any(|r| matches!(r, ReturnValue::Reg(reg, _) | ReturnValue::State(reg, _) if *reg == primary))
                {
                    results.insert(0, ReturnValue::Reg(primary, abi.pointer_width));
                }
                // A Thumb POP into r0 overwrites every reaching r0. Show the
                // actual saved link at the exit, never an invented return of
                // one of the predecessor values (or the remaining scratch r1).
                if interwork && let Some(reg) = ret.scratch
                    && abi.results.first() == Some(&reg)
                    && let Some((i, _)) = result_write(input, block, reg)
                {
                    results.insert(0, ReturnValue::State(reg, &block.insts[i].args[0]));
                }
                // A machine transfer proves no tuple/struct signature. Keep
                // the traditional scalar spelling only for a single lane.
                if !interwork && let [ReturnValue::State(_, arg)] = results.as_slice() {
                    results[0] = ReturnValue::Expr(arg);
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
                            || frame.is_some_and(|f| f.slots.values().any(|slot| {
                                slot.width == access.width && slot.reads.contains(&site)
                                    && abi.entry_stack_congruence().aligned_at(slot.offset, u64::from(access.align))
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
                // The proved return has no successor. Only the suffix of this
                // block can observe a final commit, not a sibling fault arm.
                if elide && let Term::IndirectJump { context, target } = &block.term
                    && matches!(abi.return_address, ReturnAddress::Interwork { .. } | ReturnAddress::Link { .. })
                {
                    for (i, inst) in block.insts.iter().enumerate() {
                        let Op::WriteReg(reg, width) = inst.op else { continue; };
                        if observed.is_some_and(|regs| regs.contains_key(&reg)) { continue; }
                        // A return proof certifies the transfer operands, not
                        // arbitrary commits to the architectural PC or mode.
                        let implicit = if Some(reg) == abi.program_counter {
                            width == abi.pointer_width && inst.args[0] == *target
                        } else if reg == abi.stack_pointer {
                            width == abi.pointer_width && frame.is_some_and(|f| f.preserved_registers.contains(&reg))
                        } else {
                            width == Width::B1 && super::facts::interwork_mode(input, reg)
                                && values.def(context).is_some_and(|mode| mode.inst.op == Op::ZExt(Width::B32)
                                    && mode.inst.args == inst.args)
                        };
                        if implicit && block.insts[i + 1..].iter().all(|other| {
                                !matches!(other.op, Op::ReadReg(r, _) | Op::WriteReg(r, _) if r == reg)
                                && input.memory.register_effect(&other.op) == RegisterEffect::Preserve
                            })
                        {
                            dead[n][i] = true;
                            if Some(reg) == abi.program_counter {
                                plan.implicit_return_pc.insert(id);
                            }
                        }
                    }
                }
            }
            if elide && !host_observed && plan.tails[n]
                && !calls[n].extra_reads.contains(&abi.stack_pointer)
                && let Some(i) = block.insts.iter().rposition(|i| matches!(i.op, Op::WriteReg(r, _) if r == abi.stack_pointer))
                && block.insts[i + 1..].iter().all(|i| {
                    !matches!(i.op, Op::ReadReg(r, _) if r == abi.stack_pointer)
                        && input.memory.register_effect(&i.op) == RegisterEffect::Preserve
                })
            { dead[n][i] = true; }
            if elide && input.isa == "x86" {
                // The compact call itself pushes the return word and presents
                // the post-push SP to the callee, even if SP is a data input.
                if stack_pushes && !local_unmodeled && !calls[n].observation.retains_state()
                    && matches!(block.term, Term::Call { .. })
                    && input.analysis.calls.get(&(entry, id)).and_then(ir_analysis::CallInfo::return_stack_delta)
                        .is_none_or(|delta| delta == i64::from(abi.call_return_stack_adjust))
                    && let Some(source) = provenance.and_then(|p| p.get(&Site::Term(id))).and_then(|b| b.first())
                    && !source.bytes.is_empty()
                    && let Some(next) = source.address.pc.checked_add(source.bytes.len() as u64)
                    && let Some((sp, write)) = block.insts.iter().enumerate().rev().find(|(_, i)| matches!(i.op, Op::WriteReg(r, _) if r == abi.stack_pointer))
                    && write.op == Op::WriteReg(abi.stack_pointer, abi.pointer_width)
                    && let Some((base, offset)) = values.base_offset(&write.args[0])
                    && let Some((push, _)) = block.insts[..sp].iter().enumerate().rev().find(|(i, inst)| {
                        let site = Site::Inst(id, *i);
                        matches!(inst.op, Op::WriteMem(access) if access.width == abi.pointer_width && access.endian == Endian::Little && access.align == 1)
                            && inst.args[0] == write.args[0] && values.small(&inst.args[1]) == Some(next)
                            && push_sites.contains(&site)
                            && provenance.and_then(|p| p.get(&site)).and_then(|b| b.first()).is_some_and(|s| s == source)
                    })
                    && block.insts[push+1..].iter().all(|i| {
                        !matches!(i.op, Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadReg(..))
                            && input.memory.register_effect(&i.op) == RegisterEffect::Preserve
                    })
                {
                    plan.call_pushes[n] = Some(push);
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
            plan.spills(input, entry, body, cfg, values, dead, frame, calls, observed);
        }
        plan
    }

    #[allow(clippy::too_many_arguments, reason = "use the existing frame and CFG proofs")]
    fn spills(&mut self, input: &Input<'_>, entry: Address, body: &'a Function, cfg: &Cfg, values: &Values<'a>,
        dead: &mut [Vec<bool>], frame: &ir_analysis::frame::Frame, calls: &[CallArgs], observed: Option<&RegisterReturns>) {
        let inst = |site| match site {
            Site::Inst(b, i) => &body.blocks[index(b)].insts[i],
            Site::Term(_) => unreachable!("frame access site"),
        };
        let mut uses = HashMap::<ValueId, usize>::new();
        let mut params = HashMap::new();
        let mut writes = HashMap::<_, Vec<Site>>::new();
        let mut note_use = |arg: &Operand| {
            if let Some(id) = value(arg) { *uses.entry(id).or_default() += 1; }
        };
        for (n, b) in body.blocks.iter().enumerate() {
            let block = BlockId(n as u32);
            for (i, p) in b.params.iter().enumerate() { params.insert(p.id, (n, i)); }
            for (i, inst) in b.insts.iter().enumerate().filter(|(i, _)| !dead[n][*i]) {
                if let Op::WriteReg(reg, width) = inst.op {
                    writes.entry((reg, width)).or_default().push(Site::Inst(block, i));
                }
                inst.args.iter().for_each(&mut note_use);
            }
            b.term.visit_operands(&mut note_use);
            self.returns[n].iter().flatten().filter_map(|r| r.operand()).for_each(&mut note_use);
        }
        for web in &frame.scoped {
            let [save @ Site::Inst(block, i)] = web.writes.as_slice() else { continue; };
            if web.realigned.is_some() || web.has_entry || web.reads.is_empty()
                || web.reads.iter().any(|site| self.observed_link_reads.contains(site))
                || frame.slots.get(&(web.offset, web.width)).is_none_or(|slot| {
                    slot.kind != SlotKind::Local || slot.lifetime != SlotLifetime::NonEscaping
                        || slot.writes != web.writes || slot.reads != web.reads
                }) { continue; }
            let store = inst(*save);
            let Op::WriteMem(store_access) = store.op else { continue; };
            // The ABI describes alignment at entry, after any call push.
            if !input.abi.entry_stack_congruence().aligned_at(web.offset, u64::from(store_access.align)) { continue; }
            let Some(def) = values.def(&store.args[1]) else { continue; };
            let Op::ReadReg(reg, width) = def.inst.op else { continue; };
            let link = match input.abi.return_address {
                ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } => Some(reg),
                ReturnAddress::None | ReturnAddress::Stack { .. } => None,
            };
            if width != web.width || !(input.abi.callee_saved.contains(&reg) || Some(reg) == link)
                || !entry_read_through(input, body, cfg, def.site, reg, |block, term| {
                    call_preserves(input, entry, block, term, reg)
                })
            { continue; }
            let web_load = |load: Def<'_>| matches!(load.site, Site::Inst(b, _)
                if load.inst.op == Op::ReadMem(store_access) && web.reads.contains(&load.site)
                    && cfg.dominates(index(*block), index(b)));
            let at_entry = |site| {
                let Site::Inst(b, i) = site else { return false; };
                let source = &body.blocks[index(b)];
                (i != source.insts.len() || !matches!(source.term, Term::Call { .. })
                    || call_preserves(input, entry, b, &source.term, reg))
                    && entry_read_through(input, body, cfg, site, reg, |block, term| {
                        call_preserves(input, entry, block, term, reg)
                    })
            };
            let mut restores = BTreeSet::new();
            let mut consumed = HashMap::<ValueId, usize>::new();
            for &site in writes.get(&(reg, width)).into_iter().flatten() {
                let Site::Inst(block, i) = site else { unreachable!() };
                let mut local = HashMap::<ValueId, usize>::new();
                let mut work = vec![(&inst(site).args[0], site, true)];
                let mut read_slot = false;
                let mut proved = true;
                let mut fuel = 128usize;
                while let Some((arg, site, untouched)) = work.pop() {
                    let Some(id) = value(arg).filter(|_| fuel != 0) else { proved = false; break; };
                    fuel -= 1;
                    if let Some(def) = values.def(arg) {
                        if web_load(def) {
                            *local.entry(id).or_default() += 1;
                            read_slot = true;
                        } else if !untouched || def.inst.op != Op::ReadReg(reg, width) || !at_entry(def.site) || !at_entry(site) {
                            proved = false;
                            break;
                        }
                    } else if let Some(&(dest, lane)) = params.get(&id) {
                        let count = local.entry(id).or_default();
                        *count += 1;
                        if *count > 1 { proved = false; break; }
                        // Following a phi backwards changes the use site to an
                        // incoming edge. Carry the proof for the skipped suffix;
                        // an entry-value operand is not an implicit restore.
                        let untouched = untouched && untouched_from_param(input, body, cfg, dest, site, reg,
                            |block, term| call_preserves(input, entry, block, term, reg));
                        work.extend(cfg.pred[dest].iter().flat_map(|&p| {
                            let pred = &body.blocks[p];
                            pred.term.edges().filter(move |edge| index(edge.block) == dest)
                                .map(move |edge| (&edge.args[lane], Site::Inst(BlockId(p as u32), pred.insts.len()), untouched))
                        }));
                    } else {
                        proved = false;
                        break;
                    }
                }
                if proved && read_slot
                    && restore_reaches_exit(input, entry, body, values, frame, &self.tails, calls, block, i + 1, reg)
                {
                    restores.insert(site);
                    for (id, count) in local { *consumed.entry(id).or_default() += count; }
                }
            }
            // A prologue can cross a block boundary, e.g. the success edge
            // of a lifted stack-alignment guard.
            let prologue = body.blocks.iter().enumerate().all(|(n, b)| {
                let returns = matches!(b.term, Term::Return(_)) || self.tails[n]
                    || frame.machine_returns.contains_key(&BlockId(n as u32));
                !returns || cfg.dominates(index(*block), n)
            });
            // A slot reload or phi reaching another consumer cannot be
            // removed. Check untouched paths and all returning edges too.
            if web.reads.iter().all(|&load| consumed.contains_key(&inst(load).results[0].id))
                && consumed.iter().all(|(id, count)| uses.get(id) == Some(count))
                && spill_reaches_exits(input, entry, body, cfg, frame, &self.tails, &restores, reg)
                && (prologue || !observable_spill_writes(input, entry, body, cfg, values, dead, calls, &restores, reg,
                    observed.is_some_and(|regs| regs.contains_key(&reg))))
            {
                dead[index(*block)][*i] = true;
                self.spilled.insert(reg);
                if prologue { self.implicit_restores.insert(reg); }
                self.reads.extend(web.reads.iter().copied());
                for restore in restores {
                    if let Site::Inst(b, i) = restore { dead[index(b)][i] = true; }
                }
            }
        }
    }
}

/// Shrink-wrapped saves have no function-wide prologue convention. Their
/// restore can disappear only with the architectural writes it cancels.
#[allow(clippy::too_many_arguments, reason = "borrowed liveness and frame facts")]
fn observable_spill_writes(input: &Input<'_>, entry: Address, body: &Function, cfg: &Cfg, values: &Values<'_>,
    dead: &[Vec<bool>], calls: &[CallArgs], restores: &BTreeSet<Site>, reg: RegId, observed: bool) -> bool {
    let mut live = vec![false; body.blocks.len()];
    let mut work: std::collections::VecDeque<_> = (0..body.blocks.len()).rev().collect();
    while let Some(n) = work.pop_front() {
        let b = &body.blocks[n];
        // A call can leave a clobber even if no continuation reads it before
        // the restore. Unlike a dead WriteReg, the call itself remains.
        if matches!(b.term, Term::Call { .. })
            && call_preservation(input, entry, BlockId(n as u32), &b.term, reg) != Preservation::Proved
        {
            return true;
        }
        let mut demand = matches!(b.term, Term::Call { .. }) && calls[n].reads(input, reg)
            || b.term.edges().any(|e| live[index(e.block)]);
        for (i, inst) in b.insts.iter().enumerate().rev() {
            if dead[n][i] { continue; }
            if matches!(inst.op, Op::WriteReg(r, _) if r == reg) {
                if !restores.contains(&Site::Inst(BlockId(n as u32), i)) {
                    if demand { return true; }
                } else {
                    // Removing this restore exposes the incoming value to callers.
                    demand |= observed;
                }
            } else {
                demand |= matches!(inst.op, Op::ReadReg(r, _) if r == reg)
                    || super::facts::observes_snapshot(input, values, inst);
            }
        }
        if demand && !std::mem::replace(&mut live[n], true) { work.extend(&cfg.pred[n]); }
    }
    false
}

fn untouched_from_param(
    input: &Input<'_>, body: &Function, cfg: &Cfg, parameter: usize, site: Site, reg: RegId,
    preserves: impl Fn(BlockId, &Term) -> bool,
) -> bool {
    let Site::Inst(end, at) = site else { return false; };
    if !cfg.dominates(parameter, index(end)) { return false; }
    let mut work = vec![(index(end), at)];
    let mut seen = BTreeSet::new();
    while let Some((n, end)) = work.pop() {
        if !seen.insert((n, end)) { continue; }
        let b = &body.blocks[n];
        if b.insts[..end].iter().any(|inst| {
            matches!(inst.op, Op::WriteReg(r, _) if r == reg)
                || input.memory.register_effect(&inst.op) == RegisterEffect::Clobber
        }) || end == b.insts.len() && matches!(b.term, Term::Call { .. })
            && !preserves(BlockId(n as u32), &b.term)
        {
            return false;
        }
        if n != parameter {
            work.extend(cfg.pred[n].iter().map(|&p| (p, body.blocks[p].insts.len())));
        }
    }
    true
}

#[allow(clippy::too_many_arguments, reason = "borrowed frame and corridor facts")]
fn spill_reaches_exits(
    input: &Input<'_>, entry: Address, body: &Function, cfg: &Cfg, frame: &ir_analysis::frame::Frame,
    tails: &[bool], restores: &BTreeSet<Site>, reg: RegId,
) -> bool {
    let mut work = Vec::new();
    for (n, b) in body.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        match b.term {
            Term::Return(_) => work.push(n),
            Term::IndirectJump { .. } if tails[n] || frame.machine_returns.contains_key(&id) => work.push(n),
            Term::IndirectJump { .. } => return false,
            Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } | Term::TrapExit(_) => {}
        }
    }
    if work.is_empty() { return false; }
    let mut seen = vec![false; body.blocks.len()];
    while let Some(n) = work.pop() {
        if std::mem::replace(&mut seen[n], true) { continue; }
        let id = BlockId(n as u32);
        if let Some(i) = body.blocks[n].insts.iter().rposition(|inst| {
            matches!(inst.op, Op::WriteReg(r, _) if r == reg)
                || input.memory.register_effect(&inst.op) == RegisterEffect::Clobber
        }) {
            if !restores.contains(&Site::Inst(id, i)) { return false; }
            continue;
        }
        for &p in &cfg.pred[n] {
            let term = &body.blocks[p].term;
            if matches!(term, Term::Call { .. }) && !call_preserves(input, entry, BlockId(p as u32), term, reg) {
                return false;
            }
            work.push(p);
        }
    }
    true
}

#[allow(clippy::too_many_arguments, reason = "borrowed frame and corridor facts")]
fn restore_reaches_exit(
    input: &Input<'_>, entry: Address, body: &Function, values: &Values<'_>, frame: &ir_analysis::frame::Frame,
    tails: &[bool], calls: &[CallArgs], start: BlockId, after: usize, reg: RegId,
) -> bool {
    let mut work = vec![(start, after)];
    let mut seen = BTreeSet::new();
    let mut returns = false;
    while let Some((id, from)) = work.pop() {
        if !seen.insert((id, from)) { continue; }
        let block = &body.blocks[index(id)];
        if block.insts[from..].iter().any(|other| {
            matches!(other.op, Op::ReadReg(r, _) | Op::WriteReg(r, _) if r == reg)
                || super::facts::observes_snapshot(input, values, other)
        }) {
            return false;
        }
        match block.term {
            Term::Return(_) => returns = true,
            Term::IndirectJump { .. } if tails[index(id)] && !calls[index(id)].reads(input, reg)
                || frame.machine_returns.contains_key(&id) => returns = true,
            Term::Call { .. } if calls[index(id)].reads(input, reg) || !call_preserves(input, entry, id, &block.term, reg) => return false,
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Preservation { Proved, Assumed, Clobbered, Unknown }

fn corroborated_targets(input: &Input<'_>, entry: Address, block: BlockId) -> impl Iterator<Item = Address> {
    super::calls::indirect_records(input, entry, block, false)
        .filter(|row| row.completeness != ir_index::Completeness::Open)
        .flat_map(|row| row.targets.iter().copied().map(Address::from))
}

fn call_target(input: &Input<'_>, entry: Address, block: BlockId, term: &Term) -> Option<Address> {
    destination(term).or_else(|| input.analysis.calls.get(&(entry, block)).and_then(|call| call.target))
}

#[derive(Default)]
struct CallReachability {
    pending: Vec<Address>,
    incomplete: bool,
}

impl CallReachability {
    fn call(&mut self, input: &Input<'_>, entry: Address, block: BlockId, target: Option<Address>) {
        self.pending.extend(target);
        self.pending.extend(corroborated_targets(input, entry, block));
        self.incomplete |= target.is_none();
    }

    fn indexed(&mut self, row: &ir_index::PublishedSummary, compatible: bool) {
        // Failed or incompatible rows can retain call witnesses without
        // certifying that no other transfers exist.
        self.pending.extend(row.joined().calls.iter().map(|edge| Address::from(edge.target)));
        self.pending.extend(row.joined().indirect_sites.iter().flatten()
            .filter(|site| site.completeness != ir_index::Completeness::Open)
            .flat_map(|site| site.targets.iter().copied().map(Address::from)));
        self.incomplete |= !compatible || row.failure().is_some() || row.machine().local_unresolved || row.local().unmodeled
            || row.local().unmodeled_here || row.machine().effects.unknown_call || row.machine().effects.unresolved_indirect
            || row.joined().declared_here || row.joined().proved_receipt_here || row.local().linked_library
            || row.joined().indirect_sites.as_ref().is_none_or(|sites| sites.iter()
                .any(|site| site.completeness != ir_index::Completeness::Exhaustive
                    || site.evidence.conditions.open_call_preservation));
    }
}

fn live_replacements(input: &Input<'_>) -> bool {
    let supplements = &input.supplements;
    !supplements.register_declarations.is_empty() || !supplements.declared_contracts.is_empty()
        || supplements.project.is_some_and(|project| !project.contracts.is_empty())
}

pub(super) fn call_preservation(input: &Input<'_>, entry: Address, block: BlockId, term: &Term, reg: RegId) -> Preservation {
    let target = call_target(input, entry, block, term);
    if let Some(callee) = target {
        if input.analysis.preserves_at_call(callee, reg) { return Preservation::Proved; }
        if input.analysis.closed_writes.contains_key(&callee) { return Preservation::Clobbered; }
        if !input.functions.contains_key(&callee) && abi_elisions(input)
            && let Some(row) = super::calls::indexed_callee(input, callee)
            && snapshot_preserves(input, row, reg)
        {
            return Preservation::Proved;
        }
    }
    if !abi_elisions(input) || !input.abi.callee_saved.contains(&reg) { return Preservation::Unknown; }
    let mut seen = BTreeSet::new();
    let mut reach = CallReachability::default();
    reach.call(input, entry, block, target);
    let replacements = live_replacements(input);
    let mut unproved_replacement = false;
    while let Some(callee) = reach.pending.pop() {
        if !seen.insert(callee) || input.analysis.preserves_at_call(callee, reg) { continue; }
        if input.analysis.closed_writes.contains_key(&callee) { return Preservation::Clobbered; }
        // A selected replacement needs its own preservation evidence, even
        // when encountered through a wrapper rather than at the call site.
        let replaced = super::calls::locally_replaced(input, callee);
        unproved_replacement |= replaced;
        if let Some(body) = input.functions.get(&callee) {
            if returning_clobber(input, callee, body, reg, &mut reach) { return Preservation::Clobbered; }
        } else if !replaced && let Some(index) = input.supplements.index && let Some(row) = index.summary(callee) {
            let compatible = super::facts::ObservationDecision::indexed(input, row, None).indexed_register_facts;
            if compatible {
                if snapshot_preserves(input, row, reg) { continue; }
                if (row.transfers().must_write_regs.contains(&reg.0) || row.local().outputs.contains(&reg.0))
                    && super::calls::indexed_inputs(input, callee).is_some()
                {
                    return Preservation::Clobbered;
                }
            }
            reach.indexed(row, compatible);
        } else {
            reach.incomplete = true;
        }
    }
    // The usual ABI assumption is not evidence that an unseen target
    // avoids a live replacement that may change this lane.
    if unproved_replacement || reach.incomplete && replacements {
        Preservation::Unknown
    } else {
        Preservation::Assumed
    }
}

pub(super) fn snapshot_preserves(input: &Input<'_>, row: &ir_index::PublishedSummary, reg: RegId) -> bool {
    // V19 serializes the ABI-based local frame restore set, not the
    // interprocedural returning-write proof. Only a closed leaf with a full
    // transfer inventory avoids assuming that an intervening call preserves
    // a register. A stack return also has no hidden return-token scratch lane.
    super::calls::indexed_closed_transfer(input, row)
        && matches!(input.abi.return_address, ReturnAddress::Stack { .. })
        && reg != input.abi.stack_pointer && Some(reg) != input.abi.program_counter
        && row.local().machine_returns != 0
        && !row.local().outputs.contains(&reg.0) && !row.transfers().must_write_regs.contains(&reg.0)
}

fn returning_clobber(input: &Input<'_>, entry: Address, body: &Function, reg: RegId, reach: &mut CallReachability) -> bool {
    let frame = input.analysis.frames.get(&entry);
    let ranges = input.analysis.ranges.get(&entry);
    let reachable = |n| ranges.is_none_or(|ranges| ranges.reachable(BlockId(n as u32)));
    let values = std::cell::OnceCell::new();
    reach.incomplete |= input.analysis.unmodeled.contains(&entry);
    let mut open_exits = 0;
    let mut work: Vec<_> = body.blocks.iter().enumerate().filter_map(|(n, b)| {
        let id = BlockId(n as u32);
        if !reachable(n) { return None; }
        let returns = matches!(b.term, Term::Return(_))
            || frame.is_some_and(|frame| frame.machine_returns.contains_key(&id));
        open_exits += usize::from(!returns && matches!(b.term, Term::IndirectJump { .. }));
        returns.then_some(n)
    }).collect();
    // A clobber can be the reason this exit failed tail certification.
    // Even an open tail can return; walk its prefix without target evidence.
    if let Some(frame) = frame {
        for site in frame_ready_tail_sites(input, entry, body, frame) {
            let id = site.block;
            let n = index(id);
            if !reachable(n) || frame.machine_returns.contains_key(&id) { continue; }
            let Term::IndirectJump { context, target } = &body.blocks[n].term else { continue; };
            let target = super::facts::tail_target(input, entry, id, context, target)
                .filter(|&addr| known_tail_target(input, entry, addr));
            reach.pending.extend(target);
            if target.is_some() { open_exits -= 1; }
            reach.pending.extend(super::calls::indirect_records(input, entry, id, true)
                .filter(|row| row.kind == ir_index::SiteKind::IndirectJump && row.completeness != ir_index::Completeness::Open)
                .flat_map(|row| row.targets.iter().copied().map(Address::from)));
            work.push(n);
        }
    }
    reach.incomplete |= open_exits != 0;
    if work.is_empty() { return false; }
    let cfg = &Cfg::new(body);
    let mut seen = vec![false; body.blocks.len()];
    while let Some(n) = work.pop() {
        if std::mem::replace(&mut seen[n], true) { continue; }
        let b = &body.blocks[n];
        if let Some(inst) = b.insts.iter().rev().find(|inst| matches!(inst.op, Op::WriteReg(r, _) if r == reg)
            || input.memory.register_effect(&inst.op) == RegisterEffect::Clobber)
        {
            let Op::WriteReg(_, width) = inst.op else { return true; };
            let values = values.get_or_init(|| Values::new(body));
            let capture = |arg: &Operand| values.def(arg).filter(|def| {
                matches!(def.inst.op, Op::ReadReg(r, _) if r == reg)
                    && entry_read_through(input, body, cfg, def.site, reg, |id, term| {
                        call_target(input, entry, id, term)
                            .is_some_and(|target| input.analysis.preserves_at_call(target, reg))
                    })
            });
            if !restores_entry(body, values, frame, &inst.args[0], width, capture) { return true; }
            continue;
        }
        for &p in &cfg.pred[n] {
            let id = BlockId(p as u32);
            let term = &body.blocks[p].term;
            if !reachable(p) || ranges.is_some_and(|ranges| !term.edges().enumerate()
                .any(|(i, e)| index(e.block) == n && ranges.reachable_edge(id, i))) { continue; }
            if matches!(term, Term::Call { .. }) {
                reach.call(input, entry, id, call_target(input, entry, id, term));
            }
            work.push(p);
        }
    }
    false
}

pub(super) fn call_preserves(input: &Input<'_>, entry: Address, block: BlockId, term: &Term, reg: RegId) -> bool {
    matches!(call_preservation(input, entry, block, term, reg), Preservation::Proved | Preservation::Assumed)
}
