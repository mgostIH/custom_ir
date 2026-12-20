use super::*;
use arch_common::call::ReturnBoundary;
use ir_core::{
    ast::{Endian, Operand, Term as ExitTerm},
    verified::DefSite,
};
use transition::{
    memory::{add, fits, read},
    operand,
};

/// In addition to BX, Thumb can return via a same-mode high-register
/// move into PC. Require the exact LR read and normalization, not equality
/// with a guessed return PC. The caller also checks the captured mode bit.
pub(in crate::receipt) fn return_token<'a>(context: &Operand, target: &Operand, link: RegId,
    def: impl Fn(&Operand) -> Option<&'a ir_core::ast::Inst>) -> Option<&'a Operand> {
    if let Some(raw) = ir_passes::returns::interwork_token(context,target,&def) { return Some(raw); }
    let Operand::Imm(mode) = context else { return None };
    let and = def(target)?;
    let [raw,Operand::Imm(mask)] = and.args.as_slice() else { return None };
    (mode.low_u64() == 1 && and.op == Op::Binary(ir_core::ast::Binary::And)
        && mask.width() == Width::B32 && mask.low_u64() == u64::from(!1u32)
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
            && let ReturnBoundary::StackSlot { sp, .. } = boundary {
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
        let modulus = if internal && matches!(boundary,ReturnBoundary::Interwork { .. }) {
            4 // AAPCS internal link, not an external public interface.
        } else { u64::from(body.stack.modulus) };
        let modulus = s.bv_u64(modulus,64);
        let residue = s.bvurem(sp, modulus);
        let mut valid = vec![
            eq64(s, residue, u64::from(body.stack.residue)),
            eq64(s, ctx, u64::from(resume.context.0)),
            eq64(s, pc, resume.pc),
        ];
        match boundary {
            ReturnBoundary::IrReturn => return Err(Refusal::AbiMismatch),
            ReturnBoundary::StackSlot { adjust: 8, .. } if body.ordinary_ret(site) => {
                if canonical { valid.push(stack_range_valid(s, sp, u32::from(body.home))); }
                let next = add(s, sp, 8);
                valid.push(s.eq(next, after));
                let raw = read(s, entry.1, sp, 8, Endian::Little);
                let slot = read(s, end.1, sp, 8, Endian::Little);
                valid.push(s.eq(raw, slot));
                valid.push(eq64(s, raw, resume.pc));
            }
            ReturnBoundary::StackSlot { .. } => return Err(Refusal::AbiMismatch),
            ReturnBoundary::Link { reg: r, context } => {
                if context != resume.context
                    || !def(target).is_some_and(|i| i.op == Op::ReadReg(r, Width::B64))
                {
                    return Err(Refusal::OpenControl);
                }
                valid.push(s.eq(sp, after));
                let word = s.extract(sp, 31, 0);
                let full = s.sext(word, 32);
                valid.push(s.eq(sp, full));
                valid.push(eq64(s, reg(entry, r)?, resume.pc));
            }
            ReturnBoundary::Interwork { reg: r } => {
                let captured = return_token(context, target, r, def)
                    .ok_or(Refusal::OpenControl)?;
                let raw = reg(entry, r)?;
                let actual = value(s, captured)?;
                if s.width(actual) != s.width(raw) {
                    return Err(Refusal::AbiMismatch);
                }
                valid.push(s.eq(raw, actual));
                valid.push(s.eq(sp, after));
                let mode = s.extract(raw, 0, 0);
                valid.push(eq64(s, mode, u64::from(resume.context.0)));
                let width = s.width(raw);
                let mask = s.bv_u64(if resume.context.0 == 0 { !3 } else { !1 }, width);
                let address = s.bvand(raw, mask);
                valid.push(eq64(s, address, resume.pc));
            }
        }
        Ok(s.and(&valid))
}
