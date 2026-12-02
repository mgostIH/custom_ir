use crate::{
    AF, CF, OF, PF, SF, ZF,
    build::{Builder, Val, lit, width_of},
};
use iced_x86::{ConditionCode as CC, Instruction, Mnemonic as M, OpKind};
use ir_core::ast::*;

fn integer(i: &Instruction, n: u32) -> Result<Width, String> {
    let w = width_of(i, n)?;
    if !matches!(w, Width::B8 | Width::B16 | Width::B32 | Width::B64)
        || (i.op_kind(n) == OpKind::Register && !i.op_register(n).is_gpr())
    {
        return Err("unsupported scalar operand".into());
    }
    Ok(w)
}
pub(crate) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    let m = i.mnemonic();
    if matches!(m, M::Mov | M::Movzx | M::Movsx | M::Movsxd) {
        let w = integer(i, 0)?;
        let src_width = if m == M::Mov { w } else { integer(i, 1)? };
        let v = b.operand(i, 1, src_width)?;
        let v = if src_width == w {
            v
        } else {
            b.emit(
                if m == M::Movzx {
                    Op::ZExt(w)
                } else {
                    Op::SExt(w)
                },
                w,
                &[v],
            )
        };
        b.store(i, 0, v)?;
    } else if m == M::Lea {
        let w = integer(i, 0)?;
        let addr = b.address(i)?;
        let value = b.extract(addr, 0, w);
        b.store(i, 0, value)?;
    } else if matches!(
        m,
        M::Add | M::Sub | M::Adc | M::Sbb | M::Cmp | M::Inc | M::Dec
    ) {
        let w = integer(i, 0)?;
        let a = b.operand(i, 0, w)?;
        let inc = matches!(m, M::Inc | M::Dec);
        let rhs = if inc { lit(w, 1) } else { b.operand(i, 1, w)? };
        let input = if matches!(m, M::Adc | M::Sbb) {
            b.read(CF, Width::B1)
        } else {
            lit(Width::B1, 0)
        };
        let [v, c, overflow] = b.carry(
            matches!(m, M::Sub | M::Sbb | M::Cmp | M::Dec),
            a,
            rhs,
            input,
        );
        // A faulting destination store leaves all flags unchanged.
        if m != M::Cmp {
            b.store(i, 0, v)?;
        }
        if !inc {
            b.write(CF, c);
        }
        b.write(OF, overflow);
        let sf = b.extract(v, w.bits() - 1, Width::B1);
        b.write(SF, sf);
        let zf = b.bin(Binary::Eq, v, lit(w, 0));
        b.write(ZF, zf);
        let axb = b.bin(Binary::Xor, a, rhs);
        let carries = b.bin(Binary::Xor, axb, v);
        let af = b.extract(carries, 4, Width::B1);
        b.write(AF, af);
        let byte = b.extract(v, 0, Width::B8);
        let count = b.un(Unary::Popcnt, byte);
        let odd = b.extract(count, 0, Width::B1);
        let even = b.un(Unary::Not, odd);
        b.write(PF, even);
    } else if i.is_jcc_short_or_near() {
        let cond = condition(b, i.condition_code())?;
        b.relative_branch(cond, i.near_branch_target(), i.next_ip());
    } else if m == M::Jmp {
        let target = if i.op0_kind() == OpKind::NearBranch64 {
            lit(Width::B64, i.near_branch_target())
        } else if matches!(i.op0_kind(), OpKind::Memory | OpKind::Register)
            && width_of(i, 0)? == Width::B64
        {
            b.operand(i, 0, Width::B64)?
        } else {
            return Ok(false);
        };
        b.jump(target);
    } else if m != M::Nop {
        return Ok(false);
    }
    Ok(true)
}
fn condition(b: &mut Builder, c: CC) -> Result<Val, String> {
    let simple = |b: &mut Builder, r| b.read(r, Width::B1);
    let v = match c {
        CC::o | CC::no => simple(b, OF),
        CC::b | CC::ae => simple(b, CF),
        CC::e | CC::ne => simple(b, ZF),
        CC::s | CC::ns => simple(b, SF),
        CC::p | CC::np => simple(b, PF),
        CC::be | CC::a => {
            let cf = simple(b, CF);
            let zf = simple(b, ZF);
            b.bin(Binary::Or, cf, zf)
        }
        CC::l | CC::ge | CC::le | CC::g => {
            let sf = simple(b, SF);
            let of = simple(b, OF);
            let lt = b.bin(Binary::Xor, sf, of);
            if matches!(c, CC::le | CC::g) {
                let z = simple(b, ZF);
                b.bin(Binary::Or, lt, z)
            } else {
                lt
            }
        }
        _ => return Err("unsupported condition".into()),
    };
    Ok(
        if matches!(
            c,
            CC::no | CC::ae | CC::ne | CC::a | CC::ns | CC::np | CC::ge | CC::g
        ) {
            b.un(Unary::Not, v)
        } else {
            v
        },
    )
}
