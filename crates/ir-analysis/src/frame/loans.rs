//! A loan above a saved link is not covered by lower-local isolation.
//! Prove the borrower's complete use of the pointer before protecting a
//! spill. This proof never makes the borrowed object a private reload.
use super::*;
use ir_core::provenance::Address;

/// Signed half-open byte hull, or an exact forwarding of the unchanged
/// formal. Resolve chains only after discovery, independently of load order.
#[derive(Clone, Copy)]
enum Borrow {
    Bytes { min: i64, end: i64 },
    Forward(Address),
}

#[derive(Default)]
pub struct LinkLoans(BTreeMap<(Address, RegId), Borrow>);

/// Supplemental exit verdicts only. Slot ownership and preservation never
/// cross the catalog boundary.
pub type LoanReturns = BTreeMap<BlockId, Result<MachineReturn, ReturnRejection>>;

impl LinkLoans {
    pub fn record(&mut self, entry: Address, f: &Function, abi: &Abi<'_>) {
        if f.blocks.len() > 128 || f.blocks.iter().map(|b| b.insts.len()).sum::<usize>() > 2048
            || f.blocks.iter().any(|b| matches!(b.term, Term::TrapExit(TrapReason::Unimplemented))
                || b.insts.iter().enumerate().any(|(i, inst)| {
                    MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Preserve
                        && !(matches!(inst.op, Op::Trap(reason) if reason != TrapReason::Unimplemented)
                            && i + 1 == b.insts.len() && matches!(b.term, Term::TrapExit(_)))
                }))
        { return; }
        let wrapper = matches!(f.blocks.first().map(|b| &b.term), Some(Term::Call { .. }));
        if f.blocks.iter().skip(1).any(|b| matches!(b.term, Term::Call { .. }))
            || wrapper && f.blocks.iter().any(|b| b.term.edges().any(|e| e.block == BlockId(0))) { return; }
        let Ok(frame) = recover_at(f,abi,FrameContract::AbiPrivateLocals,entry.context) else { return };
        if frame.exit_sp != Some(i64::from(abi.call_return_stack_adjust))
            || f.blocks.iter().enumerate().any(|(i,b)| matches!(b.term,Term::IndirectJump { .. })
                && !frame.machine_returns.contains_key(&BlockId(i as u32))) { return; }
        if let Term::Call { continuation, .. } = &f.blocks[0].term {
            // Only a single direct, unchanged forwarding at entry. Neither
            // argument reads nor copies to another register are implicit
            // evidence of forwarding. The continuation must kill the loan.
            let Some(target) = crate::extract::destination(&f.blocks[0].term) else { return };
            // A balanced exit does not bound the intermediate frame. The
            // callee's home area and every store in the forwarding body
            // must fit below entry SP, not in the caller's incoming bytes.
            if !frame.entry_call_contained || frame.realigned_anchor.is_some() || frame.realigned_fallback {
                return;
            }
            let private_writes: usize = frame.slots.values()
                .filter(|s| s.offset < 0 && s.is_private_local())
                .map(|s| s.writes.len()).sum();
            if private_writes != f.blocks.iter().flat_map(|b| &b.insts)
                .filter(|i| matches!(i.op, Op::WriteMem(_))).count() { return; }
            let mut budget = 1 << 15;
            for &reg in abi.args {
                if !abi.callee_saved.contains(&reg)
                    && !f.blocks[0].insts.iter().any(|i| matches!(i.op, Op::ReadReg(r, _) | Op::WriteReg(r, _) if r == reg))
                    && killed(f, abi, &Values::new(), continuation.block, reg, &mut budget)
                {
                    self.0.insert((entry,reg), Borrow::Forward(target));
                }
            }
            return;
        }
        let mut uses = HashMap::<_, Vec<_>>::new();
        let mut escaped = BTreeSet::new();
        for (n,b) in f.blocks.iter().enumerate() {
            for (i, inst) in b.insts.iter().enumerate() {
                for arg in &inst.args {
                    if let Operand::Value(id) = arg { uses.entry(*id).or_default().push((n,i)); }
                }
            }
            // CSE may reuse an alignment predicate for multiple accesses.
            // Every use must guard a terminal fault; even one copy through
            // a block argument or ordinary branch invalidates the proof.
            let fault = if let Term::BranchIf { cond, yes, no } = &b.term
                && terminal_trap(f, yes)
                && !yes.args.contains(cond) && !no.args.contains(cond)
            {
                Some(cond)
            } else {
                None
            };
            b.term.visit_operands(|arg| {
                if let Operand::Value(id) = arg && Some(arg) != fault { escaped.insert(*id); }
            });
        }
        for &reg in abi.args {
            if !abi.callee_saved.contains(&reg)
                && let Some(bound) = extent(f,abi,reg,&uses,&escaped) {
                self.0.insert((entry,reg),bound);
            }
        }
    }

    fn recover(&self, f: &Function, abi: &Abi<'_>, context: ContextId) -> Result<Frame, String> {
        verify(f)?;
        recover_pass(f, abi, FrameContract::AbiPrivateLocals, Some(context), None, false, None, Some(self))?
            .ok_or_else(|| "stack frame recovery failed without realignment".to_owned())
    }

    /// Identify only machine exits. Borrowing proves no preservation,
    /// tail readiness, substitution or other property of a frame.
    pub fn returns(&self, f: &Function, abi: &Abi<'_>, context: ContextId) -> Result<BTreeSet<BlockId>,String> {
        Ok(self.recover(f, abi, context)?.machine_returns.into_keys().collect())
    }

    /// Catalog evidence includes the result-register scratch and, on
    /// failure, the particular borrower predicate that stopped the proof.
    pub fn classify(&self, f: &Function, abi: &Abi<'_>, context: ContextId) -> Result<LoanReturns,String> {
        let frame = self.recover(f, abi, context)?;
        let mut exits: LoanReturns = frame.machine_returns.into_iter().map(|(id, ret)| (id, Ok(ret))).collect();
        for (id, reason) in frame.return_rejections {
            if reason.is_borrower() {
                exits.insert(id, Err(reason));
            }
        }
        Ok(exits)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check(&self, f: &Function, abi: &Abi<'_>, values: &Values, term: &Term, continuation: BlockId,
        reg: RegId, offset: i64, floor: i64, slot: Interval, budget: &mut usize) -> Result<(), ReturnRejection>
    {
        let mut callee = crate::extract::destination(term).ok_or(ReturnRejection::UnknownBorrower)?;
        let word = abi.pointer_displacement.word_width(abi.pointer_width);
        for _ in 0..4 {
            match self.0.get(&(callee,reg)).copied() {
                Some(Borrow::Forward(next)) => callee = next,
                Some(Borrow::Bytes { min, end }) => {
                    let start = checked_coordinate(offset, min, word).ok_or(ReturnRejection::BorrowerBounds)?;
                    let end = checked_coordinate(offset, end, word).ok_or(ReturnRejection::BorrowerBounds)?;
                    let overlaps = start < slot.end() && end > slot.start();
                    #[cfg(test)]
                    let overlaps = overlaps && !oracle_tests::ignoring(oracle_tests::Mutant::BorrowOverlap);
                    if overlaps { return Err(ReturnRejection::BorrowerOverlap); }
                    if offset < floor || offset >= slot.end().max(0) || start < floor || end > 0 { return Err(ReturnRejection::BorrowerBounds); }
                    if !killed(f,abi,values,continuation,reg,budget) { return Err(ReturnRejection::BorrowerLive); }
                    return Ok(());
                }
                None => {
                    #[cfg(test)]
                    if oracle_tests::ignoring(oracle_tests::Mutant::MissingBorrower) { return Ok(()); }
                    return Err(ReturnRejection::UnknownBorrower);
                }
            }
        }
        Err(ReturnRejection::BorrowerDepth)
    }
}

// Walk uses, not block order: SSA definitions may dominate lower-numbered
// blocks. Only full-width immediate arithmetic may derive another address.
fn extent(f: &Function, abi: &Abi<'_>, reg: RegId, uses: &HashMap<ValueId,Vec<(usize,usize)>>,
    escaped: &BTreeSet<ValueId>) -> Option<Borrow>
{
    let mut pointers = Vec::new();
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::ReadReg(r,w) = inst.op && r == reg {
            if w != abi.pointer_width { return None; }
            pointers.push((inst.results[0].id, 0i64));
        }
        if matches!(inst.op,Op::WriteReg(r,_) if r == reg) { return None; }
    }
    let word = abi.pointer_displacement.word_width(abi.pointer_width);
    let (mut min, mut end) = (i64::MAX, i64::MIN);
    let mut seen = HashMap::new();
    while let Some((id, offset)) = pointers.pop() {
        if let Some(previous) = seen.insert(id, offset) {
            if previous != offset { return None; }
            continue;
        }
        if escaped.contains(&id) { return None; }
        let pointer = Operand::Value(id);
        for &(n,i) in uses.get(&id).into_iter().flatten() {
            let b = &f.blocks[n];
            let inst = &b.insts[i];
            if let Op::ReadMem(access) | Op::WriteMem(access) = inst.op {
                if inst.args[0] != pointer || inst.args[1..].contains(&pointer) { return None; }
                let span = Interval::slot(offset, 0, access.width, word)?;
                min = min.min(span.start());
                end = end.max(span.end());
            } else if matches!(inst.op, Op::Binary(Binary::Add | Binary::Sub)) {
                let imm = match inst.args.as_slice() {
                    [p, Operand::Imm(k)] if *p == pointer => k,
                    [Operand::Imm(k), p] if *p == pointer && inst.op == Op::Binary(Binary::Add) => k,
                    _ => return None,
                };
                let delta = crate::memory::displaced(0, &inst.op, abi.pointer_width, imm.low_u64())?;
                if signed(word, delta as u64) != delta { return None; }
                pointers.push((inst.results[0].id, checked_coordinate(offset, delta, word)?));
            } else if inst.op == Op::Binary(Binary::And) && i+2 == b.insts.len() {
                let test = &b.insts[i+1];
                let Term::BranchIf { cond,yes,.. } = &b.term else { return None };
                let masked = inst.results[0].id;
                let flag = test.results.first()?.id;
                if !matches!(inst.args.get(1),Some(Operand::Imm(mask)) if mask.low_u64() < u64::from(abi.stack_alignment))
                    || uses.get(&masked)?.len() != 1 || escaped.contains(&masked) || uses.contains_key(&flag)
                    || test.op != Op::Binary(Binary::Ne) || test.args[0] != Operand::Value(masked)
                    || !matches!(&test.args[1],Operand::Imm(k) if k.low_u64() == 0)
                    || *cond != Operand::Value(flag) || escaped.contains(&flag)
                    || !terminal_trap(f, yes) { return None; }
            } else { return None; }
        }
    }
    (min < end).then_some(Borrow::Bytes { min, end })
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
        if matches!(b.term,Term::IndirectJump { .. } | Term::Return(_)) {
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
