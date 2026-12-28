//! ARM7TDMI L0 lifter. GPRs are bv32; NZCV and T are separate bv1 registers.
//! Context and R15 identify the current instruction. Architectural PC reads include the pipeline bias.
//! Privileged state transitions and unmapped devices are never approximated.
use arch_common::{InteriorFacts, DirectCall, Exits, Lifted, Lifter, RegDesc, Transfer, Window};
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

use arch_common::registers::gba::*;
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

fn thumb_interior(unit: &Lifted, ins: &Ins, raw: u32) -> InteriorFacts {
    use InteriorFacts::*;
    let blocks = &unit.function.blocks;
    let direct = unit.exits.direct_call();
    let mut reads_incoming_link = false;
    let mut written = false;
    for inst in blocks.iter().flat_map(|b| &b.insts) {
        match inst.op {
            Op::Barrier(_) | Op::Trap(_) | Op::DeviceRead(..) | Op::DeviceWrite(..)
            | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) => return Unsupported,
            Op::ReadReg(LR, _) if !written => reads_incoming_link = true,
            Op::WriteReg(LR, _) if direct.is_some() => written = true,
            Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
            | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_)
            | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect
            | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_)
            | Op::WriteMem(_) => {}
        }
    }
    if let Some(call) = direct {
        // A paired Thumb BL internally reads the prefix it just wrote. No
        // other write to LR is evidence for following a call continuation.
        return DirectLink { resume: call.resume,
            overwrites_before_read: blocks.len() == 1 && written && !reads_incoming_link };
    }
    if let Ins::Bx { rm, .. } = *ins && let [block] = blocks.as_slice() {
        let reg = RegId(rm as u16);
        if !reads_incoming_link && unit.exits.is_jump() && matches!(block.term, Term::IndirectJump { .. })
            && bare_exchange(block, reg) { return RegisterExit { reg }; }
    }
    // Only a contiguous singleton POP into a low register can feed BX.
    let popped = if let [block] = blocks.as_slice() && !unit.exits.is_jump()
        && raw & 0xff00 == 0xbc00 && (raw & 0xff).is_power_of_two()
    {
        let reg = RegId(raw.trailing_zeros() as u16);
        let mut sp = None;
        let mut loaded = None;
        let mut pop = None;
        for inst in &block.insts {
            if inst.op == Op::ReadReg(SP, Width::B32) { sp = inst.results.first().map(|r| r.id); }
            if let Op::ReadMem(access) = inst.op && access.width == Width::B32
                && let [Operand::Value(addr)] = inst.args.as_slice() && Some(*addr) == sp
            { loaded = inst.results.first().map(|r| r.id); }
            if let Op::WriteReg(r, _) = inst.op && r != SP && r != PC {
                if r != reg || pop.is_some() || !matches!(inst.args.as_slice(), [Operand::Value(v)] if Some(*v) == loaded) {
                    return Unsupported;
                }
                pop = Some(r);
            }
            if matches!(inst.op, Op::WriteMem(_)) { return Unsupported; }
        }
        pop
    } else { None };
    Ordinary { reads_incoming_link, popped }
}

fn bare_exchange(block: &Block, reg: RegId) -> bool {
    let mut read_target = false;
    for inst in &block.insts {
        match inst.op {
            Op::ReadReg(r, _) if r == reg => read_target = true,
            Op::WriteReg(r, _) if r == PC => {}
            Op::WriteReg(r, w) if r != reg && r != LR && r != SP && w == Width::B1 => {}
            Op::Extract { .. } | Op::Select | Op::Binary(_) | Op::ZExt(_) | Op::Const(_) => {}
            Op::Unary(_) | Op::Adc | Op::Sbb | Op::Concat | Op::SExt(_) | Op::Trunc(_)
            | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..)
            | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..)
            | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..)
            | Op::DeviceWrite(..) => return false,
        }
    }
    read_target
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

fn svc(b: &mut Builder, ins: &Ins) -> bool {
    if let Ins::Svc { imm, .. } = *ins {
        // GBA BIOS SWI executes synchronously and resumes at pc + len;
        // Barrier conservatively models opaque host/BIOS effects.
        b.effect(Op::Barrier(BarrierReason::Arch(imm)), &[]);
        true
    } else {
        false
    }
}

fn format_instruction_gba(w: Window<'_>) -> Option<(usize, String)> {
    let thumb = match w.address.context {
        ARM => false,
        THUMB => true,
        _ => return None,
    };
    let pc = u32::try_from(w.address.pc).ok()?;
    let unit = if thumb { 2 } else { 4 };
    if !(pc as usize).is_multiple_of(unit) || w.bytes.len() < unit {
        return None;
    }
    let options = Options {
        version: Version::V4T,
        extensions: unarm::Extensions::none(),
        ual: false,
        ..Options::default()
    };
    let (ins, len) = if thumb {
        let first = u16::from_le_bytes([w.bytes[0], w.bytes[1]]);
        let second = w.bytes.get(2..4).map(|p| u16::from_le_bytes([p[0], p[1]]));
        let pair = first & 0xf800 == 0xf000 && second.is_some_and(|s| s & 0xf800 == 0xf800);
        let raw = u32::from(first) | if pair { u32::from(second.unwrap_or(0)) << 16 } else { 0 };
        let (ins, _) = unarm::parse_thumb(raw, pc, &options);
        (ins, if pair { 4 } else { 2 })
    } else {
        let raw = u32::from_le_bytes([w.bytes[0], w.bytes[1], w.bytes[2], w.bytes[3]]);
        (unarm::parse_arm(raw, pc, &options), 4)
    };
    Some((len, ins.display(&options).to_string()))
}

impl Lifter for Gba {
    fn register(&self, id: RegId) -> Option<RegDesc> {
        BANK.register(id)
    }
    fn format_instruction(&self, w: Window<'_>) -> Option<(usize, String)> {
        format_instruction_gba(w)
    }
    fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
        GbaLifter { load_alignment: LoadAlignment::Lossless }.lift(w)
    }
}

impl Lifter for GbaLifter {
    fn specialized(&self) -> bool {
        self.load_alignment.specializes()
    }

    fn register(&self, id: RegId) -> Option<RegDesc> {
        Gba.register(id)
    }

    fn format_instruction(&self, w: Window<'_>) -> Option<(usize, String)> {
        format_instruction_gba(w)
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
                || transfer::lift(&mut b, &ins)
                || svc(&mut b, &ins))
        {
            b.unimplemented();
        }
        // A Thumb halfword on its own is not a direct call: the suffix uses incoming LR.
        let transfer = if let Ins::Bl { target, .. } = ins
            && cond.is_some()
            && (!thumb || len == 4)
        {
            Transfer::DirectCall(DirectCall {
                block: b.current_block(),
                original_target: None,
                target: Address {
                    pc: target.addr.into(),
                    ..w.address
                },
                resume: Address {
                    pc: next.into(),
                    ..w.address
                },
            })
        } else if b.has_target() && !(thumb && raw as u16 & 0xf800 == 0xf800) {
            // All writes to PC set Flow::Target. Exclude a standalone BL
            // suffix: it links, but its destination depends on incoming LR.
            Transfer::Jump
        } else {
            Transfer::Other
        };
        let (blocks, fallthroughs) = b.finish(next);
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
        let mut unit = Lifted::new(function, provenance, len as usize)
            .with_exits(Exits::new(transfer, fallthroughs))
            .with_traps(|_| false);
        if thumb { unit.facts.interior = thumb_interior(&unit, &ins, raw); }
        Ok(unit)
    }
}
