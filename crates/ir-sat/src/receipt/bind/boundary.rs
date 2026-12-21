use super::*;
use arch_common::call::{ReturnBoundary, ReturnStorage, TokenRule};
use ir_core::{
    ast::{Endian, Operand, Term as ExitTerm},
    verified::DefSite,
};
use transition::{
    memory::{add, fits, read},
    operand,
};

/// In addition to BX, ARM and Thumb can return via a same-mode
/// move into PC. Require the exact LR read and normalization, not equality
/// with a guessed return PC. The caller also checks the captured mode bit.
pub(in crate::receipt) fn return_token<'a>(context: &Operand, target: &Operand, link: RegId,
    def: impl Fn(&Operand) -> Option<&'a ir_core::ast::Inst>) -> Option<&'a Operand> {
    if let Some(raw) = ir_passes::returns::interwork_token(context,target,&def) { return Some(raw); }
    let Operand::Imm(mode) = context else { return None };
    let and = def(target)?;
    let [raw,Operand::Imm(mask)] = and.args.as_slice() else { return None };
    let expected = match mode.low_u64() {
        0 => !3u32, // ARM
        1 => !1u32, // Thumb
        _ => return None,
    };
    (and.op == Op::Binary(ir_core::ast::Binary::And)
        && mask.width() == Width::B32 && mask.low_u64() == u64::from(expected)
        && def(raw)?.op == Op::ReadReg(link,Width::B32)).then_some(raw)
}

impl Engine<'_> {
    /// A matching numeric PC alone does not turn a jump into a return. Keep
    /// provenance, captured token, stack adjustment and slot integrity separate.
    pub(super) fn machine_return(
        &mut self,
        p: &Program,
        boundary: ReturnBoundary,
        resume: Address,
        entry: &State,
        end: &Outcome,
    ) -> Result<(), Refusal> {
        let Stop::Indirect(ctx, pc) = end.stop else {
            return Err(Refusal::OpenControl);
        };
        let mut ok = return_condition(&mut self.s, p, boundary, resume, end.site, (ctx,pc),
            (&entry.regs,entry.ram), (&end.state.regs,end.state.ram), self.path_host.is_some(), true,
            |s, arg| operand(s, &end.locals, arg))?;
        if self.plan.bodies.observation.host.immutable_write == ImmutableWrite::RejectContractViolation
            && let ReturnStorage::Stack { sp, .. } = boundary.storage() {
            let size = 8 + u64::from(p.machine_body().ok_or(Refusal::AbiMismatch)?.home);
            let address = low(&mut self.s,entry.regs[&sp],64);
            let mapped = self.mapped(address,size,true);
            ok = self.s.and2(ok,mapped);
        }
        self.require(end.state.path, ok, Refusal::OpenControl)
    }
}

type Snapshot<'a> = (&'a transition::Bank, Term);

/// The full ABI reservation must be representable, including the post-ret SP.
pub(crate) fn stack_range_valid(s: &mut sat_smt::Terms, sp: Term, home: u32) -> Term {
    let n = (8 + u64::from(home)).max(9);
    let last = add(s, sp, n - 1);
    let valid = fits(s, sp, n);
    let canonical = [sp, last].map(|p| {
        let low = s.extract(p, 47, 0);
        let full = s.sext(low, 16);
        s.eq(p, full)
    });
    s.and(&[valid, canonical[0], canonical[1]])
}

/// Interpret the machine rule in solver terms. Never compare a truncated
/// destination with the low bits of an unrepresentable continuation.
pub(super) fn token_matches(s: &mut sat_smt::Terms, boundary: ReturnBoundary, raw: Term, resume: Address) -> Term {
    if s.width(raw) != u32::from(boundary.target().profile().register_pointer_width().bits()) {
        return s.ff();
    }
    match boundary.rule() {
        TokenRule::Exact { context } => {
            if context != resume.context { return s.ff(); }
            eq64(s, raw, resume.pc)
        }
        TokenRule::Interwork { arm, thumb, tag_bit, arm_mask, thumb_mask } => {
            let (mode, mask) = if resume.context == arm { (0, arm_mask) }
                else if resume.context == thumb { (1, thumb_mask) } else { return s.ff() };
            let tag = s.extract(raw, tag_bit.into(), tag_bit.into());
            let correct_mode = eq64(s, tag, mode);
            let mask = s.bv_u64(mask, s.width(raw));
            let address = s.bvand(raw, mask);
            let correct_pc = eq64(s, address, resume.pc);
            s.and2(correct_mode, correct_pc)
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn return_condition(
    s: &mut sat_smt::Terms, p: &Program, boundary: ReturnBoundary, resume: Address,
    site: Site, (ctx,pc): (Term,Term), entry: Snapshot<'_>, end: Snapshot<'_>, internal: bool, canonical: bool,
    value: impl FnOnce(&mut sat_smt::Terms,&Operand)->Result<Term,Refusal>,
) -> Result<Term,Refusal> {
        let body = p.machine_body().ok_or(Refusal::AbiMismatch)?;
        let Site::Term(block) = site else {
            return Err(Refusal::OpenControl);
        };
        let original = p.original();
        let f = original.function();
        let Some(ExitTerm::IndirectJump { context, target }) =
            f.blocks.get(block.0 as usize).map(|b| &b.term)
        else {
            return Err(Refusal::OpenControl);
        };
        let def = |v: &Operand| {
            let Operand::Value(id) = v else { return None };
            let DefSite::InstResult { block, inst } = original.value_def(*id)?.site else {
                return None;
            };
            Some(&f.blocks[block.0 as usize].insts[inst])
        };
        let reg = |st: Snapshot<'_>, r| st.0.get(&r).copied().ok_or(Refusal::AbiMismatch);
        let sp = reg(entry, body.sp)?;
        let after = reg(end, body.sp)?;
        let sp = low(s, sp, 64);
        let after = low(s, after, 64);
        let modulus = if internal && matches!(boundary.rule(), TokenRule::Interwork { .. }) {
            4 // AAPCS internal link, not an external public interface.
        } else { u64::from(body.stack.modulus) };
        let modulus = s.bv_u64(modulus,64);
        let residue = s.bvurem(sp, modulus);
        if s.width(pc) < u32::from(boundary.target().profile().register_pointer_width().bits()) {
            return Err(Refusal::AbiMismatch);
        }
        let mut valid = vec![
            eq64(s, residue, u64::from(body.stack.residue)),
            eq64(s, ctx, u64::from(resume.context.0)),
            eq64(s, pc, resume.pc),
        ];
        match boundary.storage() {
            ReturnStorage::Stack { adjust: 8, .. } if body.ordinary_ret(site) => {
                if canonical { valid.push(stack_range_valid(s, sp, u32::from(body.home))); }
                let next = add(s, sp, 8);
                valid.push(s.eq(next, after));
                let raw = read(s, entry.1, sp, 8, Endian::Little);
                let slot = read(s, end.1, sp, 8, Endian::Little);
                valid.push(s.eq(raw, slot));
                valid.push(eq64(s, raw, resume.pc));
            }
            ReturnStorage::Stack { .. } => return Err(Refusal::AbiMismatch),
            ReturnStorage::Link { reg: r } if matches!(boundary.rule(), TokenRule::Exact { .. }) => {
                if !def(target).is_some_and(|i| i.op == Op::ReadReg(r, Width::B64))
                {
                    return Err(Refusal::OpenControl);
                }
                valid.push(s.eq(sp, after));
                let word = s.extract(sp, 31, 0);
                let full = s.sext(word, 32);
                valid.push(s.eq(sp, full));
                valid.push(token_matches(s, boundary, reg(entry, r)?, resume));
            }
            ReturnStorage::Link { reg: r } => {
                let captured = return_token(context, target, r, def)
                    .ok_or(Refusal::OpenControl)?;
                let raw = reg(entry, r)?;
                let actual = value(s, captured)?;
                if s.width(actual) != s.width(raw) {
                    return Err(Refusal::AbiMismatch);
                }
                valid.push(s.eq(raw, actual));
                valid.push(s.eq(sp, after));
                valid.push(token_matches(s, boundary, raw, resume));
            }
        }
        Ok(s.and(&valid))
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::MachineTarget;
    use ir_core::ast::ContextId;

    #[test]
    fn narrow_symbolic_links_cannot_prove_full_mips_returns() {
        let t = MachineTarget::MIPS_O32;
        let pc = t.pc(ContextId(1), 0x1_8000_0000).expect("wide PC");
        let boundary = t.return_boundary(pc).expect("FR1");
        let mut solver = sat_smt::Solver::with_config(Default::default());
        let narrow = solver.bv_u64(0x8000_0000, 32);
        let valid = token_matches(&mut solver, boundary, narrow, pc.address());
        assert_eq!(solver.bool_value(valid), Some(false));
        let wide = solver.bv_u64(pc.address().pc, 64);
        let valid = token_matches(&mut solver, boundary, wide, pc.address());
        assert_eq!(solver.bool_value(valid), Some(true));
    }
}
