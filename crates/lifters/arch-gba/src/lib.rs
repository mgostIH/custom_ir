//! ARM7TDMI L0 lifter. GPRs are bv32; NZCV and T are separate bv1 registers.
//! Context and R15 identify the current instruction. Architectural PC reads include the pipeline bias.
//! Privileged state transitions and unmapped devices are never approximated.
use arch_common::{Lifted, Lifter, RegDesc, Window};
use build::{Builder, Val, word};
use ir_core::{ast::*, provenance::*};
use unarm::{Cond, Ins, Options, Reg, Version};
mod alu;
mod build;
pub mod bus;
pub mod cpu;
mod multiply;
mod shift;
mod transfer;

pub const ARM: ContextId = ContextId(0);
pub const THUMB: ContextId = ContextId(1);
pub const SP: RegId = RegId(13);
pub const LR: RegId = RegId(14);
pub const PC: RegId = RegId(15);
pub const N: RegId = RegId(16);
pub const Z: RegId = RegId(17);
pub const C: RegId = RegId(18);
pub const V: RegId = RegId(19);
pub const T: RegId = RegId(20);
pub const UNIMPLEMENTED: u32 = 1;
pub struct Gba;

impl Gba {
    /// Decode optional call metadata from the original bytes, including fused Thumb BL.
    /// A lone suffix depends on runtime LR and therefore has no statically known target.
    pub fn direct_call(unit: &Lifted) -> Option<arch_common::DirectCall> {
        let bundle = unit.provenance.get(&Site::Term(BlockId(0)))?;
        let first = bundle.first()?;
        let here = first.address;
        let pc = u32::try_from(here.pc).ok()?;
        let options = Options {
            version: Version::V4T,
            ..Options::default()
        };
        let ins = match (here.context, bundle.as_ref()) {
            (ARM, [inst]) => unarm::parse_arm(
                u32::from_le_bytes(inst.bytes.as_ref().try_into().ok()?),
                pc,
                &options,
            ),
            (THUMB, [lo, hi]) => {
                let lo = u16::from_le_bytes(lo.bytes.as_ref().try_into().ok()?);
                let hi = u16::from_le_bytes(hi.bytes.as_ref().try_into().ok()?);
                unarm::parse_thumb(u32::from(lo) | (u32::from(hi) << 16), pc, &options).0
            }
            _ => return None,
        };
        let Ins::Bl { target, .. } = ins else {
            return None;
        };
        let block = unit.function.blocks.iter().position(|b| {
            matches!(b.term, Term::IndirectJump { .. })
                && b.insts.iter().any(|i| matches!(i.op, Op::WriteReg(LR, _)))
        })?;
        Some(arch_common::DirectCall {
            block: BlockId(block as u32),
            target: Address {
                pc: target.addr.into(),
                ..here
            },
            resume: Address {
                pc: pc.wrapping_add(unit.len as u32).into(),
                ..here
            },
        })
    }
}

pub const AAPCS: arch_common::Abi<'static> = arch_common::Abi {
    stack_pointer: SP,
    stack_alignment: 8,
    pointer_width: Width::B32,
    args: &[RegId(0), RegId(1), RegId(2), RegId(3)],
    results: &[RegId(0), RegId(1)],
    callee_saved: &[
        RegId(4),
        RegId(5),
        RegId(6),
        RegId(7),
        RegId(8),
        RegId(9),
        RegId(10),
        RegId(11),
        SP,
    ],
};

fn predicate(b: &mut Builder, cond: Cond) -> Option<Val> {
    // Odd-numbered conditions invert the immediately preceding condition.
    let x = match cond {
        Cond::Al => return None,
        Cond::Eq | Cond::Ne => b.flag(Z),
        Cond::Hs | Cond::Lo => b.flag(C),
        Cond::Mi | Cond::Pl => b.flag(N),
        Cond::Vs | Cond::Vc => b.flag(V),
        Cond::Hi | Cond::Ls => {
            let c = b.flag(C);
            let z = b.flag(Z);
            let nz = b.un(Unary::Not, z);
            b.bin(Binary::And, c, nz)
        }
        Cond::Ge | Cond::Lt | Cond::Gt | Cond::Le => {
            let n = b.flag(N);
            let v = b.flag(V);
            let ge = b.bin(Binary::Eq, n, v);
            if matches!(cond, Cond::Gt | Cond::Le) {
                let z = b.flag(Z);
                let nz = b.un(Unary::Not, z);
                b.bin(Binary::And, ge, nz)
            } else {
                ge
            }
        }
    };
    Some(
        if matches!(
            cond,
            Cond::Ne | Cond::Lo | Cond::Pl | Cond::Vc | Cond::Ls | Cond::Lt | Cond::Le
        ) {
            b.un(Unary::Not, x)
        } else {
            x
        },
    )
}
const CONDITIONS: [Cond; 15] = [
    Cond::Eq,
    Cond::Ne,
    Cond::Hs,
    Cond::Lo,
    Cond::Mi,
    Cond::Pl,
    Cond::Vs,
    Cond::Vc,
    Cond::Hi,
    Cond::Ls,
    Cond::Ge,
    Cond::Lt,
    Cond::Gt,
    Cond::Le,
    Cond::Al,
];

fn branch(b: &mut Builder, ins: &Ins, len: u32) -> bool {
    // ARMv4T BL really is two separately executable halfwords. The first write is visible even
    // when the pair is lifted together; entering the suffix separately uses the incoming LR.
    let first = b.raw as u16;
    if b.thumb && (first & 0xf800 == 0xf000 || first & 0xf800 == 0xf800) {
        let prefix = first & 0xf800 == 0xf000;
        if prefix {
            let delta = ((i32::from(first & 0x7ff) << 21) >> 9) as u32;
            b.write(Reg::Lr, word(b.pc.wrapping_add(4).wrapping_add(delta)));
            if len == 2 {
                return true;
            }
            b.effect(
                Op::WriteReg(RegId(15), Width::B32),
                &[word(b.pc.wrapping_add(2))],
            );
        }
        let suffix = if prefix {
            b.raw >> 16
        } else {
            u32::from(first)
        };
        let lr = b.read(Reg::Lr);
        let dest = b.bin(Binary::Add, lr, word((suffix & 0x7ff) << 1));
        b.write(Reg::Lr, word(b.pc.wrapping_add(len) | 1));
        b.write(Reg::Pc, dest);
        return true;
    }
    if let Ins::Bx { rm, .. } = *ins {
        let dest = b.read(rm);
        let t = b.bit(dest, 0);
        b.set_flag(T, t);
        let mask = b.select(t, word(!1), word(!3));
        let dest = b.bin(Binary::And, dest, mask);
        let context = b.emit(Op::ZExt(Width::B32), Width::B32, &[t]);
        b.target(context, dest);
        true
    } else if let Ins::B { target, .. } | Ins::Bl { target, .. } = *ins {
        if matches!(ins, Ins::Bl { .. }) {
            b.write(Reg::Lr, word(b.pc.wrapping_add(4)));
        }
        b.write(Reg::Pc, word(target.addr));
        true
    } else {
        false
    }
}
impl Lifter for Gba {
    fn register(&self, id: RegId) -> Option<RegDesc> {
        const NAMES: [&str; 21] = [
            "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp",
            "lr", "pc", "n", "z", "c", "v", "t",
        ];
        Some(RegDesc {
            id,
            width: if id.0 < 16 { Width::B32 } else { Width::B1 },
            name: NAMES.get(usize::from(id.0))?,
        })
    }
    fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
        let thumb = match w.address.context {
            ARM => false,
            THUMB => true,
            _ => return Err("unknown ARM7 execution context".into()),
        };
        let pc = u32::try_from(w.address.pc).map_err(|_| "address outside GBA address space")?;
        let unit = if thumb { 2 } else { 4 };
        if !(pc as usize).is_multiple_of(unit) {
            return Err("misaligned instruction address".into());
        }
        if w.bytes.len() < unit {
            return Err("truncated instruction".into());
        }
        let options = Options {
            version: Version::V4T,
            extensions: unarm::Extensions::none(),
            ual: false,
            ..Options::default()
        };
        let (raw, ins, len) = if thumb {
            let first = u16::from_le_bytes([w.bytes[0], w.bytes[1]]);
            let second = w.bytes.get(2..4).map(|p| u16::from_le_bytes([p[0], p[1]]));
            // Pair only valid v4T BL halves. Otherwise ignore lookahead for this instruction.
            let pair = first & 0xf800 == 0xf000 && second.is_some_and(|s| s & 0xf800 == 0xf800);
            let raw = u32::from(first)
                | if pair {
                    u32::from(second.unwrap_or(0)) << 16
                } else {
                    0
                };
            let (ins, _) = unarm::parse_thumb(raw, pc, &options);
            (raw, ins, if pair { 4 } else { 2 })
        } else {
            let raw = u32::from_le_bytes([w.bytes[0], w.bytes[1], w.bytes[2], w.bytes[3]]);
            (raw, unarm::parse_arm(raw, pc, &options), 4)
        };
        let mut b = Builder::new(pc, thumb, raw);
        // Unlike the decoded Illegal variant, the raw ARM predicate still exists on an unknown opcode.
        let cond = if thumb {
            Some(ins.cond())
        } else {
            CONDITIONS.get((raw >> 28) as usize).copied()
        };
        let next = pc.wrapping_add(len);
        if let Some(pred) = cond.and_then(|c| predicate(&mut b, c)) {
            b.guard(pred, next);
        }
        if cond.is_none()
            || (thumb && raw as u16 & 0xff00 == 0xde00)
            || !(branch(&mut b, &ins, len)
                || alu::lift(&mut b, &ins)
                || multiply::lift(&mut b, &ins)
                || transfer::lift(&mut b, &ins))
        {
            b.unimplemented();
        }
        let blocks = b.finish(next);
        let function = Function {
            name: format!("{}_{pc:08x}", if thumb { "thumb" } else { "arm" }),
            params: vec![],
            returns: vec![],
            blocks,
        };
        let bundle: Bundle = w.bytes[..len as usize]
            .chunks_exact(unit)
            .enumerate()
            .map(|(i, bytes)| SourceInst {
                address: Address {
                    context: w.address.context,
                    pc: u64::from(pc.wrapping_add((i * unit) as u32)),
                },
                bytes: bytes.into(),
            })
            .collect();
        let mut provenance = Provenance::new();
        for (i, bb) in function.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            for j in 0..bb.insts.len() {
                provenance.insert(Site::Inst(id, j), bundle.clone());
            }
            provenance.insert(Site::Term(id), bundle.clone());
        }
        Ok(Lifted {
            function,
            provenance,
            len: len as usize,
        })
    }
}
