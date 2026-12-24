use crate::{
    AF, CF, OF, PF, SF, UNDEFINED_FLAGS, ZF,
    build::{Builder, Val, lit, width_of},
};
use iced_x86::{Code, ConditionCode as CC, Instruction, Mnemonic as M, OpKind, Register as R};
use ir_core::ast::*;

pub(super) fn integer(i: &Instruction, n: u32) -> Result<Width, String> {
    let w = width_of(i, n)?;
    if !matches!(w, Width::B8 | Width::B16 | Width::B32 | Width::B64)
        || (i.op_kind(n) == OpKind::Register && !i.op_register(n).is_gpr())
    {
        return Err("unsupported scalar operand".into());
    }
    Ok(w)
}

pub(super) fn msb(b: &mut Builder, v: Val) -> Val {
    b.extract(v, v.width().bits() - 1, Width::B1)
}

pub(super) fn write_szp(b: &mut Builder, v: Val) {
    let sf = msb(b, v);
    b.write(SF, sf);
    let zf = b.bin(Binary::Eq, v, lit(v.width(), 0));
    b.write(ZF, zf);
    let byte = b.extract(v, 0, Width::B8);
    let count = b.un(Unary::Popcnt, byte);
    let odd = b.extract(count, 0, Width::B1);
    let even = b.un(Unary::Not, odd);
    b.write(PF, even);
}

pub(super) fn write_af(b: &mut Builder, a: Val, rhs: Val, result: Val) {
    let xor = if matches!(a, Val::Imm(_, 0)) {
        rhs
    } else {
        b.bin(Binary::Xor, a, rhs)
    };
    let carries = b.bin(Binary::Xor, xor, result);
    let af = b.extract(carries, 4, Width::B1);
    b.write(AF, af);
}

pub(super) fn undefined_flags(b: &mut Builder) -> Val {
    b.emit(Op::ReadInput(UNDEFINED_FLAGS, Width::B16), Width::B16, &[])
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
        M::Add | M::Sub | M::Adc | M::Sbb | M::Cmp | M::Inc | M::Dec | M::Neg
    ) {
        let w = integer(i, 0)?;
        let dst = b.operand(i, 0, w)?;
        let inc = matches!(m, M::Inc | M::Dec);
        let (a, rhs) = if inc {
            (dst, lit(w, 1))
        } else if m == M::Neg {
            (lit(w, 0), dst)
        } else {
            (dst, b.operand(i, 1, w)?)
        };
        let input = if matches!(m, M::Adc | M::Sbb) {
            b.read(CF, Width::B1)
        } else {
            lit(Width::B1, 0)
        };
        let [v, c, overflow] = b.carry(
            matches!(m, M::Sub | M::Sbb | M::Cmp | M::Dec | M::Neg),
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
        write_af(b, a, rhs, v);
        write_szp(b, v);
    } else if matches!(m, M::And | M::Or | M::Xor | M::Test) {
        let w = integer(i, 0)?;
        let a = b.operand(i, 0, w)?;
        let rhs = b.operand(i, 1, w)?;
        let op = if m == M::Or {
            Binary::Or
        } else if m == M::Xor {
            Binary::Xor
        } else {
            Binary::And
        };
        let v = b.bin(op, a, rhs);
        let flags = undefined_flags(b);
        if m != M::Test {
            b.store(i, 0, v)?;
        }
        let af = b.extract(flags, 4, Width::B1);
        b.write(AF, af);
        b.write(CF, lit(Width::B1, 0));
        b.write(OF, lit(Width::B1, 0));
        write_szp(b, v);
    } else if m == M::Not {
        let w = integer(i, 0)?;
        let a = b.operand(i, 0, w)?;
        let v = b.un(Unary::Not, a);
        b.store(i, 0, v)?;
    } else if let Some(op) = crate::shift::operation(m) {
        crate::shift::lift(b, i, op)?;
    } else if matches!(
        m,
        M::Cmova
            | M::Cmovae
            | M::Cmovb
            | M::Cmovbe
            | M::Cmove
            | M::Cmovg
            | M::Cmovge
            | M::Cmovl
            | M::Cmovle
            | M::Cmovne
            | M::Cmovno
            | M::Cmovnp
            | M::Cmovns
            | M::Cmovo
            | M::Cmovp
            | M::Cmovs
    ) {
        let w = integer(i, 0)?;
        // A CMOV memory source faults even when its condition is false.
        let src = b.operand(i, 1, w)?;
        let cond = condition(b, i.condition_code())?;
        if w == Width::B32 {
            // Both paths clear the upper half, including the false path.
            let dst = b.operand(i, 0, w)?;
            let v = b.emit(Op::Select, w, &[cond, src, dst]);
            b.store(i, 0, v)?;
        } else {
            b.conditional(cond, |b| b.store(i, 0, src), |_| Ok(()))?;
        }
    } else if matches!(
        m,
        M::Seta
            | M::Setae
            | M::Setb
            | M::Setbe
            | M::Sete
            | M::Setg
            | M::Setge
            | M::Setl
            | M::Setle
            | M::Setne
            | M::Setno
            | M::Setnp
            | M::Setns
            | M::Seto
            | M::Setp
            | M::Sets
    ) {
        let cond = condition(b, i.condition_code())?;
        let v = b.emit(Op::ZExt(Width::B8), Width::B8, &[cond]);
        b.store(i, 0, v)?;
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
    } else if m == M::Int3 {
        b.terminate(crate::BP);
    } else if m == M::Ud2 {
        b.terminate(crate::UD);
    } else if m == M::Hlt {
        b.terminate(crate::GP);
    } else if matches!(i.code(), Code::Mfence | Code::Lfence | Code::Sfence) {
        b.barrier(BarrierReason::Fence);
    } else if matches!(
        i.code(),
        Code::Prefetcht0_m8
            | Code::Prefetcht1_m8
            | Code::Prefetcht2_m8
            | Code::Prefetchnta_m8
            | Code::Prefetchw_m8
            | Code::Prefetchwt1_m8
    ) {
        // Architectural prefetch hints have no visible state change and never fault
        // (even on unseeded, non-canonical, or unmapped addresses).
    } else if i.code() == Code::Lahf {
        let cf = b.read(CF, Width::B1);
        let pf = b.read(PF, Width::B1);
        let af = b.read(AF, Width::B1);
        let zf = b.read(ZF, Width::B1);
        let sf = b.read(SF, Width::B1);
        let lo2 = b.concat(lit(Width::B1, 1), cf);
        let mid_lo = b.concat(lit(Width::B1, 0), pf);
        let lo4 = b.concat(mid_lo, lo2);
        let hi2 = b.concat(lit(Width::B1, 0), af);
        let mid_hi = b.concat(sf, zf);
        let hi4 = b.concat(mid_hi, hi2);
        let ah = b.concat(hi4, lo4);
        b.store_register(R::AH, ah)?;
    } else if i.code() == Code::Sahf {
        let ah = b.gpr(R::AH)?;
        let cf = b.extract(ah, 0, Width::B1);
        let pf = b.extract(ah, 2, Width::B1);
        let af = b.extract(ah, 4, Width::B1);
        let zf = b.extract(ah, 6, Width::B1);
        let sf = b.extract(ah, 7, Width::B1);
        b.write(CF, cf);
        b.write(PF, pf);
        b.write(AF, af);
        b.write(ZF, zf);
        b.write(SF, sf);
    } else if !matches!(m, M::Nop | M::Endbr64 | M::Pause) {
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
