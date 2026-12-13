//! ARM7TDMI L0 lifter. GPRs are bv32; NZCV and T are separate bv1 registers.
//! Context and R15 identify the current instruction. Architectural PC reads include the pipeline bias.
//! Privileged state transitions and unmapped devices are never approximated.
use arch_common::{DirectCall, Lifted, Lifter, RegDesc, Window};
use build::{Builder, Val, word};
use ir_core::{ast::*, provenance::*};
use unarm::{Cond, Ins, Options, Reg, Version};
mod alu;
mod build;
pub mod bus;
pub mod cpu;
pub mod hardware;
pub mod trace;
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
/// Lossless ARM7TDMI lifter. Use this to retain the original L0 and byte provenance.
pub struct Gba;

/// Lift a separate analysis view under the precondition that dynamic `LDR`,
/// `LDRH`, `LDRSH`, and word `SWP` effective addresses are naturally aligned
/// (four bytes for words, two for halfwords).
///
/// Only word and unsigned halfword load rotations and the odd-address `LDRSH`
/// byte fallback are omitted. Loads with literal effective addresses retain
/// their exact behavior, even when misaligned. Signed loads still sign-extend.
/// Memory events still carry the original CPU address to the host; this does not
/// assume mapping or permissions, bypass MMIO, or preserve behavior outside the
/// alignment precondition.
///
/// Keep the original lift and byte provenance from [`Gba`] as L0; lift the same
/// source windows with this lifter to obtain the specialized analysis view.
pub fn assume_aligned_loads() -> impl Lifter {
    GbaLifter { load_alignment: LoadAlignment::Assumed }
}

/// Like [`assume_aligned_loads`], but marks dynamic specialized reads with
/// their natural IR access alignment. Use a host that checks `Access::align`
/// against the original CPU address to enforce the view's precondition.
pub fn checked_assume_aligned_loads() -> impl Lifter {
    GbaLifter { load_alignment: LoadAlignment::Checked }
}

#[derive(Clone, Copy)]
pub(crate) enum LoadAlignment { Lossless, Assumed, Checked }

impl LoadAlignment {
    const fn specializes(self) -> bool {
        matches!(self, Self::Assumed | Self::Checked)
    }
}

struct GbaLifter {
    load_alignment: LoadAlignment,
}

pub const AAPCS: arch_common::Abi<'static> = arch_common::Abi {
    name: "aapcs",
    stack_pointer: SP,
    program_counter: Some(PC),
    stack_alignment: 8,
    call_return_stack_adjust: 0,
    call_stack_home: 0,
    pointer_width: Width::B32,
    pointer_displacement: arch_common::PointerDisplacement::Native,
    return_address: arch_common::ReturnAddress::Interwork { reg: LR },
    literal_pool_address: Some(literal_pool_address),
    code_pointer: interwork_code_pointer,
    args: &[RegId(0), RegId(1), RegId(2), RegId(3)],
    results: &[RegId(0), RegId(1)],
    fp_args: &[],
    fp_results: &[],
    arg_banks: arch_common::ArgBankLayout::Independent,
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

/// An interworking branch target: bit 0 selects Thumb (halfword-aligned code), a
/// clear bit 0 needs a word-aligned ARM entry. Values beyond the 32-bit address space
/// are not pointers.
fn interwork_code_pointer(value: u64) -> Option<ir_core::provenance::Address> {
    use ir_core::provenance::Address;
    if value > u64::from(u32::MAX) {
        None
    } else if value & 1 == 1 {
        Some(Address { context: THUMB, pc: value & !1 })
    } else if value & 3 == 0 {
        Some(Address { context: ARM, pc: value })
    } else {
        None
    }
}

/// Identify the actual PC-relative word load, not a nearby ROM address that
/// happens to look like a literal pool. PC-relative Thumb loads align PC+4.
fn literal_pool_address(source: &ir_core::provenance::SourceInst, access: Access) -> Option<u64> {
    if access.width != Width::B32 || access.endian != Endian::Little {
        return None;
    }
    let pc = u32::try_from(source.address.pc).ok()?;
    let addr = match (source.address.context, &*source.bytes) {
        (THUMB, &[lo, hi]) if pc & 1 == 0 && hi & 0xf8 == 0x48 =>
            (pc.wrapping_add(4) & !3).wrapping_add(u32::from(lo) << 2),
        (ARM, &[a,b,c,d]) if pc & 3 == 0 => {
            let ins = u32::from_le_bytes([a,b,c,d]);
            // LDR Rd,[PC, +/-imm12]: immediate, pre-indexed word, no writeback.
            if ins >> 28 == 15 || ins & 0x0f7f_0000 != 0x051f_0000 { return None; }
            let base = pc.wrapping_add(8);
            let offset = ins & 0xfff;
            if ins & (1 << 23) == 0 { base.wrapping_sub(offset) } else { base.wrapping_add(offset) }
        }
        _ => return None,
    };
    Some(u64::from(addr))
}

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

/// Match a branch rather than an unrelated instruction's implicit next PC.
/// A register exchange may change instruction sets; a direct branch cannot.
pub fn matches_tail_jump(source: &SourceInst, target: Address) -> bool {
    let at = source.address;
    let Ok(pc) = u32::try_from(at.pc) else { return false };
    let pointer = target.pc | u64::from(target.context == THUMB);
    if interwork_code_pointer(pointer) != Some(target) { return false; }
    let options = Options { version: Version::V4T, extensions: unarm::Extensions::none(), ual: false, ..Options::default() };
    let ins = match (at.context, source.bytes.as_ref()) {
        (ARM, &[a,b,c,d]) => unarm::parse_arm(u32::from_le_bytes([a,b,c,d]), pc, &options),
        (THUMB, &[a,b]) => unarm::parse_thumb(u32::from(u16::from_le_bytes([a,b])), pc, &options).0,
        _ => return false,
    };
    if let Ins::B { target: branch, .. } = ins {
        target.context == at.context && (target.pc == u64::from(branch.addr)
            || ins.cond() != Cond::Al && target.pc == at.pc + source.bytes.len() as u64)
    } else { matches!(ins, Ins::Bx { .. }) }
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
        GbaLifter { load_alignment: LoadAlignment::Lossless }.lift(w)
    }
}

impl Lifter for GbaLifter {
    fn register(&self, id: RegId) -> Option<RegDesc> {
        Gba.register(id)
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
        let mut b = Builder::new(pc, thumb, raw, self.load_alignment);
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
        // A Thumb halfword on its own is not a direct call: the suffix uses incoming LR.
        let direct_call = if let Ins::Bl { target, .. } = ins
            && cond.is_some()
            && (!thumb || len == 4)
        {
            Some(DirectCall {
                block: b.current_block(),
                target: Address {
                    pc: target.addr.into(),
                    ..w.address
                },
                resume: Address {
                    pc: next.into(),
                    ..w.address
                },
            })
        } else {
            None
        };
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
        Ok(Lifted::new(function, provenance, len as usize).with_direct_call(direct_call))
    }
}
