//! Leaf proof over *all* uses, not just the successfully sliced accesses.
//! Intervals bound L1 PlainRam effective addresses; on GBA they do not
//! describe physical bus lanes after alignment, rotation or mirroring.
use super::*;
use crate::memory::AccessExtent;

// A machine exit still needs a verified return witness from the catalog.
pub(super) fn extents(trace: &Local<'_>) -> Vec<AccessExtent> {
    let [block] = trace.f.blocks.as_slice() else { return Vec::new() };
    if block.insts.len() > 512 || !matches!(block.term, Term::Return(_) | Term::IndirectJump { .. })
        || block.insts.iter().any(|inst| MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Preserve
            || !inst.op.is_pure() && !matches!(inst.op,
                Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_))) {
        return Vec::new();
    }
    let width = trace.abi.pointer_width;
    let mut pointers = BTreeMap::new();
    let mut out: Vec<_> = trace.abi.args.iter().filter_map(|&reg| {
        if trace.abi.is_result_register(reg) || reg == trace.abi.stack_pointer { return None; }
        pointers.clear();
        let mut bytes = 0;
        let mut alias = None;
        for inst in &block.insts {
            if let Op::ReadReg(r, w) = inst.op && r == reg {
                if w != width { return None; }
                pointers.insert(inst.results[0].id, (0, 0));
                continue;
            }
            if let Op::ReadReg(r, _) = inst.op && Some(r.0) == alias { return None; }
            // Do not assume a partial write killed the incoming register.
            if matches!(inst.op, Op::WriteReg(r, _) if r == reg) { return None; }
            let derived = |op: &Operand| matches!(op, Operand::Value(id) if pointers.contains_key(id));
            if !inst.args.iter().any(derived) { continue; }
            match inst.op {
                Op::WriteReg(r, w) if w == width && trace.abi.results.contains(&r)
                    && !trace.abi.is_arg_register(r) && !trace.abi.callee_saved.contains(&r)
                    && alias.is_none_or(|a| a == r.0) => {
                    alias = Some(r.0);
                }
                Op::ReadMem(access) | Op::WriteMem(access) => {
                    if inst.args.get(1).is_some_and(derived) { return None; }
                    let (_, offset) = trace.stack_address(&inst.args[0], &pointers)?;
                    u16::try_from(offset).ok()?;
                    let access = Interval::new(offset, access.width.bits().div_ceil(8), width)?;
                    bytes = bytes.max(u16::try_from(access.end()).ok()?);
                }
                Op::Binary(Binary::Add | Binary::Sub) | Op::Adc | Op::Sbb => {
                    let result = inst.results.first()?;
                    let address = Operand::Value(result.id);
                    let (_, offset) = trace.stack_address(&address, &pointers)?;
                    // Validate every intermediate, not a wrapped net displacement.
                    u16::try_from(offset).ok()?;
                    if result.width != width || inst.results.len() != 1 { return None; }
                    pointers.insert(result.id, (0, offset));
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Select | Op::Extract { .. } | Op::Concat
                | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_)
                | Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_)
                | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => return None,
            }
        }
        let mut returned = false;
        block.term.visit_operands(|arg| returned |= matches!(arg, Operand::Value(id) if pointers.contains_key(id)));
        (!returned && bytes != 0).then_some(AccessExtent { register: reg.0, bytes, alias })
    }).collect();
    out.sort_unstable();
    out
}

impl Stack {
    // The address is consumed by one direct call. A volatile argument may
    // still contain the pointer afterwards; require a kill before reuse.
    pub(super) fn borrow(&self, trace: &Local<'_>, at: At, reg: RegId, arg: &Operand,
        lookup: &dyn Fn(Address, RegId) -> Option<AccessExtent>) -> Option<Interval> {
        let abi = trace.abi;
        let block = &trace.f.blocks[at.block.0 as usize];
        let Term::Call { continuation, .. } = &block.term else { return None };
        let callee = destination(&block.term)?;
        let extent = lookup(callee, reg)?;
        if abi.callee_saved.contains(&reg) || abi.is_result_register(reg) { return None; }
        let (origin, displacement) = trace.stack_address(arg, &self.reads)?;
        let Sp::Exact(base, false) = self.entry[origin] else { return None };
        let region = Interval::new(base.checked_add(displacement)?, extent.bytes, abi.pointer_width)?;
        let Sp::Exact(floor, false) = self.entry[continuation.block.0 as usize] else { return None };
        if !Self::frame_region(abi, region) || region.start() < floor.checked_add(i64::from(abi.call_stack_home))? { return None; }
        let uses = |op: &Op, register| matches!(op, Op::ReadReg(r, _) | Op::WriteReg(r, _) if *r == register)
            || MemoryContract::Normal.register_effect(op) != RegisterEffect::Preserve;
        let suffix = &block.insts[at.index + 1..];
        if suffix.len() > 128 || suffix.iter().any(|i| uses(&i.op, reg)) { return None; }
        let next = &trace.f.blocks[continuation.block.0 as usize];
        for register in [Some(reg), extent.alias.map(RegId)].into_iter().flatten() {
            let kill = next.insts.iter().take(128).find(|i| uses(&i.op, register));
            match kill.map(|i| &i.op) {
                Some(Op::WriteReg(r, w)) if *r == register && *w == abi.pointer_width => {}
                None if register == reg && next.insts.len() <= 128 && matches!(next.term, Term::Return(_)) => {}
                _ => return None,
            }
        }
        Some(region)
    }
}
