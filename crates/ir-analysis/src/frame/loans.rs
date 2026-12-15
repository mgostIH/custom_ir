//! A loan above a saved link is not covered by lower-local isolation.
//! Prove the borrower's complete use of the pointer before protecting a
//! spill. This proof never makes the borrowed object a private reload.
use super::*;
use ir_core::provenance::Address;

/// Bytes accessed at displacement zero by a non-capturing leaf. The
/// certificate is local to the verified body, not a declaration or hint.
#[derive(Default)]
pub struct LinkLoans(BTreeMap<(Address,RegId),u16>);

impl LinkLoans {
    /// Consider only fully decoded bodies with independently proved exits.
    pub fn record(&mut self, entry: Address, f: &Function, abi: &Abi<'_>) {
        if f.blocks.len() > 128 || f.blocks.iter().map(|b| b.insts.len()).sum::<usize>() > 2048
            || f.blocks.iter().any(|b| matches!(b.term, Term::Call { .. } | Term::TrapExit(TrapReason::Unimplemented))) { return; }
        let Ok(frame) = recover_at(f,abi,FrameContract::AbiPrivateLocals,entry.context) else { return };
        if f.blocks.iter().enumerate().any(|(i,b)| matches!(b.term,Term::IndirectJump { .. })
            && !frame.machine_returns.contains_key(&BlockId(i as u32))) { return; }
        for &reg in abi.args {
            if !abi.is_result_register(reg) && !abi.callee_saved.contains(&reg)
                && let Some(bytes) = extent(f,abi,reg) {
                self.0.insert((entry,reg),bytes);
            }
        }
    }

    /// Supplement only machine-return identification, not call effects,
    /// stack substitution, tail readiness or a general preservation claim.
    pub fn returns(&self, f: &Function, abi: &Abi<'_>, context: ContextId) -> Result<BTreeSet<BlockId>,String> {
        if !matches!(abi.return_address,ReturnAddress::Link { .. }) || self.0.is_empty() { return Ok(BTreeSet::new()); }
        verify(f)?;
        let frame = recover_pass(f,abi,FrameContract::AbiPrivateLocals,Some(context),None,false,None,Some(self))?;
        Ok(frame.into_iter().flat_map(|frame| frame.machine_returns.into_keys()).collect())
    }

    pub(super) fn disjoint(&self, f: &Function, abi: &Abi<'_>, frame: &Frame, values: &Values, exposed: usize, spills: &ProtectedSpills) -> bool {
        if spills.local_candidates.is_empty() { return false; }
        let mut budget = 1usize << 15;
        let mut bounded = 0;
        for (&id,(sp,args)) in &frame.call_stack_arguments {
            let term = &f.blocks[id.0 as usize].term;
            let Some(callee) = crate::extract::destination(term) else { return false };
            let Term::Call { continuation,.. } = term else { return false };
            let Some(floor) = sp.checked_add(i64::from(abi.call_stack_home) + i64::from(abi.call_return_stack_adjust)) else { return false };
            for &(reg,offset) in args {
                let Some(&size) = self.0.get(&(callee,reg)) else { return false };
                let Some(bytes) = Interval::new(offset,size,abi.pointer_displacement.word_width(abi.pointer_width)) else { return false };
                let Some(left) = budget.checked_sub(spills.local_candidates.len()) else { return false };
                budget = left;
                if bytes.start() < floor || bytes.end() > 0 || !killed(f,abi,values,continuation.block,reg,&mut budget) { return false; }
                let overlaps = spills.local_candidates.iter().any(|&(off,width)| {
                    off < bytes.end() && off.saturating_add(i64::from(width.bits().div_ceil(8))) > bytes.start()
                });
                #[cfg(test)]
                let overlaps = overlaps && !oracle_tests::ignoring(oracle_tests::Mutant::BorrowOverlap);
                if overlaps { return false; }
                bounded += 1;
            }
        }
        bounded == exposed
    }
}

// Track every use of a read of the formal, including across SSA blocks.
// A low-bit alignment check may feed a trap guard but not an address.
fn extent(f: &Function, abi: &Abi<'_>, reg: RegId) -> Option<u16> {
    let mut pointers = BTreeSet::new();
    for b in &f.blocks {
        for inst in &b.insts {
            if let Op::ReadReg(r,w) = inst.op && r == reg {
                if w != abi.pointer_width { return None; }
                pointers.insert(inst.results[0].id);
            }
            if matches!(inst.op,Op::WriteReg(r,_) if r == reg) || matches!(inst.op,Op::Trap(TrapReason::Unimplemented))
                || MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Preserve
                    && !matches!(b.term,Term::TrapExit(_)) { return None; }
        }
    }
    if pointers.is_empty() { return None; }
    let derived = |op: &Operand| matches!(op,Operand::Value(v) if pointers.contains(v));
    let mut bytes = 0;
    for b in &f.blocks {
        for (i,inst) in b.insts.iter().enumerate() {
            if !inst.args.iter().any(derived) { continue; }
            if let Op::ReadMem(access) | Op::WriteMem(access) = inst.op {
                if inst.args.iter().skip(1).any(derived) { return None; }
                bytes = bytes.max(access.width.bits().div_ceil(8));
            } else if inst.op == Op::Binary(Binary::And) && i+2 == b.insts.len() {
                let test = &b.insts[i+1];
                let Term::BranchIf { cond,yes,.. } = &b.term else { return None };
                if !matches!(inst.args.get(1),Some(Operand::Imm(mask)) if mask.low_u64() < u64::from(abi.stack_alignment))
                    || test.op != Op::Binary(Binary::Ne) || test.args[0] != Operand::Value(inst.results[0].id)
                    || !matches!(&test.args[1],Operand::Imm(k) if k.low_u64() == 0)
                    || *cond != Operand::Value(test.results[0].id)
                    || !matches!(f.blocks[yes.block.0 as usize].term,Term::TrapExit(_)) { return None; }
            } else { return None; }
        }
        let mut escaped = false;
        b.term.visit_operands(|arg| escaped |= derived(arg));
        if escaped { return None; }
    }
    (bytes != 0).then_some(bytes)
}

// A volatile argument is not necessarily destroyed by a call. A stale
// address cannot feed another call, a store, or a read of the register.
fn killed(f: &Function, abi: &Abi<'_>, values: &Values, first: BlockId, reg: RegId, budget: &mut usize) -> bool {
    let mut seen = BTreeSet::new();
    let mut pending = vec![first];
    'walk: while let Some(id) = pending.pop() {
        if !seen.insert(id) { continue; }
        let b = &f.blocks[id.0 as usize];
        let Some(left) = budget.checked_sub(b.insts.len()+1) else { return false };
        *budget = left;
        for inst in &b.insts {
            if matches!(inst.op,Op::WriteReg(r,w) if r == reg && w == abi.pointer_width) { continue 'walk; }
            if matches!(inst.op,Op::ReadReg(r,_) | Op::WriteReg(r,_) if r == reg)
                || matches!(inst.op,Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..)) { return false; }
        }
        if matches!(b.term,Term::Call { .. }) { return false; }
        if matches!(b.term,Term::IndirectJump { .. }) {
            #[cfg(test)]
            if oracle_tests::ignoring(oracle_tests::Mutant::BorrowExit) { continue; }
            return false;
        }
        // The fixed-point affine facts include the ABI entry alignment.
        // In particular a proved-aligned stack access can't take its fault
        // edge. Unknown guards still have to discharge both continuations.
        if let Term::BranchIf { cond,yes,no } = &b.term && let Fact::Const(bit) = operand(values,cond) {
            pending.push(if bit == 0 { no.block } else { yes.block });
        } else {
            pending.extend(b.term.edges().map(|e| e.block));
        }
    }
    true
}
