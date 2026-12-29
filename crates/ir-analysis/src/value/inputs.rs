//! Analysis entry points and conditional input facts.

use super::AbsVal;
use super::analysis::{Env, RegisterValue, State, ValueAnalysis};
use super::driver::analyze_verified_with;
use super::returns::ReturnValues;
use arch_common::Abi;
use crate::fx::FxHashMap;
use ir_core::ast::{Access, Function, Op, Operand, RegId, Term, Width};
use ir_core::verify::verify;
use ir_passes::ReadOnlyImage;

/// This bitvector is available only while the register still holds its entry value.
pub(super) struct EntryStackPointer {
    pub(super) reg: RegId,
    pub(super) value: AbsVal,
}

/// Whether the callee of a call keeps a register. For the stack pointer under
/// an ABI whose return pops (`call_return_stack_adjust != 0`), frame recovery
/// reads a proof as: the callee's returns advance it by exactly that
/// adjustment; the value analysis reads every proof as an unchanged version,
/// so no proof it receives claims such a stack pointer.
pub(crate) type Preserves<'a> = dyn Fn(&Term, RegId) -> bool + 'a;
/// Callee return summaries by direct call site.
pub(crate) trait Returns {
    /// The callee's [`ReturnValues`] that hold at this call's continuation, if any.
    fn at(&self, term: &Term) -> Option<&ReturnValues>;
}

/// Proved callee facts a direct call's continuation may use. Without either,
/// no register version crosses a call.
#[derive(Clone, Copy, Default)]
pub(crate) struct CallFacts<'a> {
    pub preserves: Option<&'a Preserves<'a>>,
    pub returns: Option<&'a dyn Returns>,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Assumptions<'a, 'image> {
    pub(super) image: Option<&'a ReadOnlyImage<'image>>,
    pub(super) entry_sp: Option<&'a EntryStackPointer>,
    pub(super) stack_reads: Option<&'a Env>,
    pub(super) stack_loads: Option<&'a Env>,
    pub(super) call_registers: Option<CallFacts<'a>>,
    pub(super) entry_args: &'a [(RegId, AbsVal)],
    pub(super) cell: Option<&'a PlainRamCell<'a>>,
}

impl<'a> Assumptions<'a, '_> {
    pub(super) fn entry(self) -> State {
        let mut state = State { preserves_entry_sp: self.entry_sp.is_some(), ..State::default() };
        for &(reg, value) in self.entry_args {
            state.registers.insert(reg, RegisterValue { value, alias: None, below: None });
        }
        state
    }

    pub(super) fn after_call(self, f: &Function, block: usize) -> Option<(&Term, CallFacts<'a>)> {
        let term = &f.blocks[block].term;
        if !matches!(term, Term::Call { .. }) { return None; }
        Some((term, self.call_registers?))
    }

    pub(super) fn returned_at(self, f: &Function, block: usize) -> Option<&'a ReturnValues> {
        let (term, facts) = self.after_call(f, block)?;
        facts.returns?.at(term)
    }
}

/// Propagate abstract values through the CFG, widening repeated backedge updates
/// and then recovering facts in bounded descending passes.
/// A budget failure reports an error, not a partially converged result.
pub fn analyze(f: &Function) -> Result<ValueAnalysis, String> {
    let verified = ir_core::verified::VerifiedFunction::verify(f).map_err(|e| e.to_string())?;
    super::driver::analyze_bound(verified.function(), verified.cfg(), Assumptions::default())
}

/// Analyze abstract values on an intermediate structurally verified CFG
/// (including layout-bound `RequireConcrete` observers).
pub(crate) fn analyze_structural(f: &Function) -> Result<ValueAnalysis, String> {
    let mut units = 0usize;
    ir_core::verify::with_structural_cfg(f, &mut units, |_, _| Ok(()), |cfg, _| {
        super::driver::analyze_bound(f, cfg, Assumptions::default())
    })?
}

pub fn analyze_owned(body: &ir_core::verified::OwnedVerifiedFunction) -> Result<ValueAnalysis, String> {
    analyze_owned_typed(body).map_err(Into::into)
}

pub(crate) fn analyze_owned_typed(
    body: &ir_core::verified::OwnedVerifiedFunction,
) -> Result<ValueAnalysis, super::ValueError> {
    super::driver::analyze_bound_typed(body.function(), body.cfg(), Assumptions::default())
}

/// Register values before control transfers, using only the supplied immutable
/// bytes and register preservation independently proved at each call.
pub fn analyze_call_registers(f: &Function, image: &ReadOnlyImage<'_>,
    preserves: &dyn Fn(&Term, RegId) -> bool) -> Result<ValueAnalysis, String> {
    verify(f)?;
    analyze_registers(f, Some(image), None, CallFacts { preserves: Some(preserves), returns: None })
}

/// An explicit conditional premise: one naturally aligned, live cell in
/// ordinary byte-addressed RAM, without mirrors, concurrent writes or
/// side-effecting reads. The address is constant or a function entry parameter.
/// A listed direct call preserves both the bytes and this storage lifetime
/// on every normal return. A may-write summary alone does not establish that.
pub struct PlainRamCell<'a> {
    pub address: &'a Operand,
    pub pointer: Width,
    pub access: Access,
    pub preserving_calls: &'a std::collections::BTreeSet<ir_core::provenance::Address>,
}

impl PlainRamCell<'_> {
    pub(super) fn matches(&self, address: &Operand, access: Access) -> bool {
        address == self.address && access.width == self.access.width && access.endian == self.access.endian
            && access.align <= self.access.align
    }

    pub(super) fn clear_of(&self, address: &Operand, width: Width) -> bool {
        let (Operand::Imm(a), Operand::Imm(b)) = (self.address, address) else { return false };
        a.width() == b.width() && crate::effects::clear_of_field(self.pointer, a.low_u64() as i64,
            self.access.width, b.low_u64() as i64, width)
    }
}

/// Numeric facts conditional on `cell`; never exported as unconditional return
/// or memory effects. A fresh reload has its previous value only until a kill.
pub fn analyze_with_plain_ram_cell(f: &Function, cell: &PlainRamCell<'_>) -> Result<ValueAnalysis, String> {
    verify(f)?;
    let bits = cell.access.width.bits();
    let natural = bits / 8;
    if bits > 64 || !bits.is_multiple_of(8) || !natural.is_power_of_two()
        || !cell.access.align.is_power_of_two() || cell.access.align < natural || cell.pointer.bits() > 64 {
        return Err("invalid plain RAM cell width or alignment".into());
    }
    let valid = match cell.address {
        Operand::Imm(a) => a.width() == cell.pointer && a.low_u64().is_multiple_of(u64::from(cell.access.align)),
        Operand::Value(id) => f.params.iter().any(|v| v.id == *id && v.width == cell.pointer),
    };
    if !valid { return Err("cell address is not an aligned constant or entry parameter of pointer width".into()); }
    analyze_verified_with(f, Assumptions { cell: Some(cell), ..Default::default() })
}

/// Analyze with the explicit assumption that the ABI's architectural stack
/// pointer satisfies its entry congruence. This assumption does not
/// constrain function parameters, replacement register values, or calls.
/// Results, including definition known bits, are conditional on this contract.
pub fn analyze_with_entry_stack_alignment(f: &Function, abi: &Abi<'_>) -> Result<ValueAnalysis, String> {
    verify(f)?;
    let (mask, one) = crate::frame::entry_stack_bits(abi)?;
    let entry_sp = (mask != 0).then(|| EntryStackPointer {
        reg: abi.stack_pointer,
        value: AbsVal::top(abi.pointer_width)
            .restrict_known_bits(mask ^ one, one)
            .expect("a validated stack residue has a witness"),
    });
    analyze_verified_with(f, Assumptions { entry_sp: entry_sp.as_ref(), ..Assumptions::default() })
}

#[cfg(test)]
pub(crate) fn analyze_verified_with_image(
    f: &Function,
    image: Option<&ReadOnlyImage<'_>>,
) -> Result<ValueAnalysis, String> {
    analyze_verified_with(f, Assumptions { image, ..Assumptions::default() })
}

pub(crate) fn analyze_verified_with_image_cfg(
    f: &Function,
    cfg: ir_core::verified::VerifiedCfg<'_>,
    image: Option<&ReadOnlyImage<'_>>,
) -> Result<ValueAnalysis, String> {
    super::driver::analyze_bound(f, cfg, Assumptions { image, ..Assumptions::default() })
}

pub(crate) fn analyze_registers(
    f: &Function,
    image: Option<&ReadOnlyImage<'_>>,
    entry_arg: Option<(RegId, AbsVal)>,
    calls: CallFacts<'_>,
) -> Result<ValueAnalysis, String> {
    analyze_invocation(f, image, entry_arg.as_slice(), calls)
}

pub(crate) fn analyze_registers_cfg(
    f: &Function,
    cfg: ir_core::verified::VerifiedCfg<'_>,
    image: Option<&ReadOnlyImage<'_>>,
    entry_arg: Option<(RegId, AbsVal)>,
    calls: CallFacts<'_>,
) -> Result<ValueAnalysis, String> {
    super::driver::analyze_bound(
        f,
        cfg,
        Assumptions { image, call_registers: Some(calls), entry_args: entry_arg.as_slice(), ..Assumptions::default() },
    )
}

pub(crate) fn analyze_invocation(
    f: &Function, image: Option<&ReadOnlyImage<'_>>, entry_args: &[(RegId, AbsVal)], calls: CallFacts<'_>,
) -> Result<ValueAnalysis, String> {
    analyze_verified_with(f, Assumptions { image, call_registers: Some(calls), entry_args, ..Assumptions::default() })
}

/// Values at terminators of a verified pure prefix on paths that have not
/// written `reg`. Entering a block with a write cannot contribute an exit.
pub(crate) fn before_register_write(f: &Function, reg: RegId, steps: &mut usize) -> Option<ValueAnalysis> {
    let blocked = f.blocks.iter().map(|block| {
        *steps = steps.checked_sub(1 + block.insts.len())?;
        Some(block.insts.iter().any(|inst| matches!(inst.op, Op::WriteReg(at, _) if at == reg)))
    }).collect::<Option<Vec<_>>>()?;
    let mut budget = super::driver::Budget(std::mem::take(steps));
    let assumptions = Assumptions { call_registers: Some(CallFacts::default()), ..Assumptions::default() };
    let result = super::driver::analyze_metered(f, &mut budget, assumptions, &blocked).ok()?;
    *steps = budget.0;
    Some(result)
}

/// Scalar origins are witnesses under frame isolation; using private bytes
/// to constrain control-flow decisions is a separate, opt-in guard contract.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpillFacts { Origins, GuardValues }

/// A non-escaping local written once and read back: a spill slot.
fn private_spill(frame: &crate::frame::Frame, web: &crate::frame::ScopedSlot) -> bool {
    let slot = frame.slot_for_web(web);
    slot.is_private_local()
        && !web.has_entry && web.writes.len() == 1 && !web.reads.is_empty()
}

/// Whether [`analyze_frame_registers`] has a spill to follow in `f`: without
/// one it is the plain register analysis. Frame addresses can be held in SP
/// or in an ABI-saved register across calls; a proof-only guard cannot assume
/// those frame coordinates survived a call that does not prove it keeps them.
pub(crate) fn has_private_spills(f: &Function, abi: &Abi<'_>, frame: &crate::frame::Frame, preserves: Option<&Preserves<'_>>) -> bool {
    frame.contract() == crate::frame::FrameContract::AbiPrivateLocals
        && frame.scoped.iter().any(|web| private_spill(frame, web))
        && !f.blocks.iter().any(|b| matches!(b.term, Term::Call { .. })
            && (abi.call_return_stack_adjust != 0 || abi.callee_saved.iter().copied().chain([abi.stack_pointer])
                .any(|reg| !preserves.is_some_and(|proof| proof(&b.term, reg)))))
}

/// The loads [`analyze_frame_registers`] may give the value stored in a spill
/// slot of `f`; none where it has no spill to follow.
pub(crate) fn private_reloads(
    f: &Function, abi: &Abi<'_>, frame: &crate::frame::Frame, preserves: Option<&Preserves<'_>>,
) -> std::collections::BTreeSet<ir_core::provenance::Site> {
    if !super::has_private_spills(f, abi, frame, preserves) {
        return Default::default();
    }
    frame.scoped.iter().filter(|web| private_spill(frame, web)).flat_map(|web| web.reads.iter().copied()).collect()
}

pub(crate) fn analyze_frame_registers(
    f: &Function,
    image: Option<&ReadOnlyImage<'_>>,
    abi: &Abi<'_>,
    entry_arg: Option<(RegId, AbsVal)>,
    frame: &crate::frame::Frame,
    calls: CallFacts<'_>,
    spills: SpillFacts,
) -> Result<ValueAnalysis, String> {
    analyze_frame_registers_inner(f, None, image, abi, entry_arg, frame, calls, spills)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn analyze_frame_registers_cfg(
    f: &Function,
    cfg: ir_core::verified::VerifiedCfg<'_>,
    image: Option<&ReadOnlyImage<'_>>,
    abi: &Abi<'_>,
    entry_arg: Option<(RegId, AbsVal)>,
    frame: &crate::frame::Frame,
    calls: CallFacts<'_>,
    spills: SpillFacts,
) -> Result<ValueAnalysis, String> {
    analyze_frame_registers_inner(f, Some(cfg), image, abi, entry_arg, frame, calls, spills)
}

#[allow(clippy::too_many_arguments)]
fn analyze_frame_registers_inner(
    f: &Function,
    cfg: Option<ir_core::verified::VerifiedCfg<'_>>,
    image: Option<&ReadOnlyImage<'_>>,
    abi: &Abi<'_>,
    entry_arg: Option<(RegId, AbsVal)>,
    frame: &crate::frame::Frame,
    calls: CallFacts<'_>,
    spills: SpillFacts,
) -> Result<ValueAnalysis, String> {
    use ir_core::provenance::Site;
    let run = |assumptions| match cfg {
        Some(cfg) => super::driver::analyze_bound(f, cfg, assumptions),
        None => analyze_verified_with(f, assumptions),
    };
    let assumptions = Assumptions { image, call_registers: Some(calls), entry_args:entry_arg.as_slice(), ..Assumptions::default() };
    if !super::has_private_spills(f, abi, frame, calls.preserves) {
        return run(assumptions);
    }
    let webs = frame.scoped.iter().filter(|web| private_spill(frame, web));
    let stack_reads = (spills == SpillFacts::GuardValues).then(|| stack_read_facts(f, abi)).transpose()?;
    let assumptions = Assumptions { stack_reads: stack_reads.as_ref(), ..assumptions };
    let base = run(assumptions)?;
    let mut stack_loads = Env::default();
    let mut spill_copies = FxHashMap::default();
    for web in webs {
        let Site::Inst(block, idx) = web.writes[0] else { continue };
        let write = &f.blocks[block.0 as usize].insts[idx];
        let Op::WriteMem(stored) = write.op else { continue };
        let bytes = stored.width.bits() / 8;
        if !stored.width.bits().is_multiple_of(8) || !bytes.is_power_of_two() {
            continue;
        }
        let aligned = |align: u16| {
            let required = bytes.max(align);
            web.alignment(abi.stack_alignment) >= u64::from(required) && web.offset.rem_euclid(i64::from(required)) == 0
        };
        if !aligned(stored.align) { continue; }
        let value = if spills == SpillFacts::GuardValues {
            base.operand(block, &write.args[1]).filter(|v| *v != AbsVal::top(stored.width))
        } else { None };
        for &read in &web.reads {
            let Site::Inst(read_block, read_idx) = read else { continue };
            if !base.dominates(block.0 as usize, read_block.0 as usize)
                || block == read_block && idx >= read_idx
            {
                continue;
            }
            let inst = &f.blocks[read_block.0 as usize].insts[read_idx];
            if let Op::ReadMem(access) = inst.op
                && access.width == stored.width && access.endian == stored.endian && aligned(access.align)
            {
                let loaded = inst.results[0].id;
                if let Some(value) = value {
                    stack_loads.insert(loaded, value);
                }
                if let Operand::Value(source) = write.args[1] {
                    spill_copies.insert(loaded, source);
                }
            }
        }
    }
    let mut analyzed = if stack_loads.is_empty() {
        base
    } else {
        drop(base);
        run(Assumptions { stack_loads: Some(&stack_loads), ..assumptions })?
    };
    analyzed.spill_copies = spill_copies;
    Ok(analyzed)
}

/// Verified ABI-private input only: unlike entry-only alignment, the affine frame
/// facts rely on ABI-preserved calls. They constrain the SSA result at the specific
/// SP read, not the register itself at other sites or the values passed to a call.
pub(super) fn analyze_verified_with_abi_stack(f: &Function, abi: &Abi<'_>) -> Result<ValueAnalysis, String> {
    let stack_reads = stack_read_facts(f, abi)?;
    analyze_verified_with(f, Assumptions { stack_reads: Some(&stack_reads), ..Assumptions::default() })
}

fn stack_read_facts(f: &Function, abi: &Abi<'_>) -> Result<Env, String> {
    let (mask, reads) = crate::frame::stack_read_residues(f, abi)?;
    if mask == 0 { return Ok(Env::default()); }
    let top = AbsVal::top(abi.pointer_width);
    Ok(reads
        .map(|(id, low)| {
            let known = top.restrict_known_bits(mask ^ low, low).expect("a residue always fits its pointer");
            (id, known)
        })
        .collect())
}
