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
        let body = p.machine_body().ok_or(Refusal::AbiMismatch)?;
        let Stop::Indirect(ctx, pc) = end.stop else {
            return Err(Refusal::OpenControl);
        };
        let Site::Term(block) = end.site else {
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
        let reg = |st: &State, r| st.regs.get(&r).copied().ok_or(Refusal::AbiMismatch);
        let sp = reg(entry, body.sp)?;
        let after = reg(&end.state, body.sp)?;
        let s = &mut self.s;
        let sp = low(s, sp, 64);
        let after = low(s, after, 64);
        let modulus = if self.path_host.is_some() && matches!(boundary,ReturnBoundary::Interwork { .. }) {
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
            ReturnBoundary::StackSlot { adjust: 8, .. } if body.ordinary_ret(end.site) => {
                let size = 8 + u64::from(body.home);
                for a in [sp, after] {
                    let low = s.extract(a, 47, 0);
                    let full = s.sext(low, 16);
                    valid.push(s.eq(a, full));
                }
                valid.push(fits(s, sp, size.max(9)));
                let next = add(s, sp, 8);
                valid.push(s.eq(next, after));
                let raw = read(s, entry.ram, sp, 8, Endian::Little);
                let slot = read(s, end.state.ram, sp, 8, Endian::Little);
                valid.push(s.eq(raw, slot));
                valid.push(eq64(s, raw, resume.pc));
                if self.plan.bodies.observation.host.immutable_write
                    == ImmutableWrite::RejectContractViolation
                {
                    valid.push(self.mapped(sp, size, true));
                }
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
                let actual = operand(s, &end.locals, captured)?;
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
        let ok = self.s.and(&valid);
        self.require(end.state.path, ok, Refusal::OpenControl)
    }
}
