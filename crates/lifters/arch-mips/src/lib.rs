//! Big-endian VR4300 in 64-bit operating mode. A control transfer is an eight-byte
//! instruction bundle: its target, predicate and link belong to the first instruction;
//! the second instruction runs before the transfer (unless annulled). Traps are host
//! boundaries, not a simulation of the CP0 exception vector, EPC/BD, caches or TLB.
//! COP1 contexts assume CU1 is enabled. `MIPS` selects Status.FR=0 (O32 pairs);
//! `MIPS_FR1` selects FR=1. A privileged status transition requires a new context.
use arch_common::{ComputedCall, DirectCall, Exits, Lifted, Lifter, Loads, RegDesc, Transfer, Window};
use build::{Builder, Val, lit};
use ir_core::{
    ast::*,
    provenance::{Address, Bundle, SourceInst},
};
mod build;
mod cop1;
mod integer;
mod memory;
pub use integer::{UNPREDICTABLE_HI, UNPREDICTABLE_LO};

pub struct Vr4300;
use arch_common::registers::mips::*;
#[derive(Clone, Copy)]
enum Test {
    Always,
    Eq,
    Ne,
    LeZero,
    GtZero,
    LtZero,
    GeZero,
    Cop1(bool),
}
enum Target {
    Direct(u64),
    Register(u32),
}
struct Control {
    test: Test,
    target: Target,
    link: Option<u32>,
    likely: bool,
}
impl Control {
    fn decode(pc: u64, w: u32) -> Option<Self> {
        let op = w >> 26;
        let rs = (w >> 21) & 31;
        let rt = (w >> 16) & 31;
        let rd = (w >> 11) & 31;
        let relative = Target::Direct(
            pc.wrapping_add(4)
                .wrapping_add_signed(i64::from(w as i16) * 4),
        );
        let (test, target, link, likely) = match op {
            2 | 3 => (
                Test::Always,
                Target::Direct(
                    ((pc.wrapping_add(4)) & !0x0fff_ffff) | (u64::from(w & 0x03ff_ffff) << 2),
                ),
                (op == 3).then_some(31),
                false,
            ),
            0 if (w & 63 == 8 || w & 63 == 9)
                && rt == 0
                && (w >> 6) & 31 == 0
                && (w & 63 == 9 || rd == 0) =>
            {
                (
                    Test::Always,
                    Target::Register(rs),
                    (w & 63 == 9).then_some(rd),
                    false,
                )
            }
            0x11 if rs == 8 && rt < 4 => (Test::Cop1(rt & 1 != 0), relative, None, rt & 2 != 0),
            4 | 20 => (Test::Eq, relative, None, op >= 20),
            5 | 21 => (Test::Ne, relative, None, op >= 20),
            6 | 22 if rt == 0 => (Test::LeZero, relative, None, op >= 20),
            7 | 23 if rt == 0 => (Test::GtZero, relative, None, op >= 20),
            1 if matches!(rt,0..=3|16..=19) => (
                if rt & 1 == 0 {
                    Test::LtZero
                } else if rs == 0 {
                    Test::Always
                } else {
                    Test::GeZero
                },
                relative,
                (rt & 16 != 0).then_some(31),
                rt & 2 != 0,
            ),
            _ => return None,
        };
        Some(Self {
            test,
            target,
            link,
            likely,
        })
    }
    fn condition(&self, b: &mut Builder, w: u32) -> Option<Val> {
        let lhs = |b: &mut Builder| b.gpr((w >> 21) & 31);
        let rhs = |b: &mut Builder| b.gpr((w >> 16) & 31);
        let zero = lit(Width::B64, 0);
        let (op, l, r) = match self.test {
            Test::Always => return None,
            Test::Cop1(on_true) => {
                let fcsr = b.reg(FCSR, Width::B32);
                let c = b.extract(fcsr, 23, Width::B1);
                return Some(if on_true { c } else { b.un(Unary::Not, c) });
            }
            Test::Eq => (Binary::Eq, lhs(b), rhs(b)),
            Test::Ne => (Binary::Ne, lhs(b), rhs(b)),
            Test::LtZero => (Binary::SLt, lhs(b), zero),
            Test::LeZero => (Binary::SLe, lhs(b), zero),
            Test::GeZero => (Binary::SLe, zero, lhs(b)),
            Test::GtZero => (Binary::SLt, zero, lhs(b)),
        };
        Some(b.bin(op, l, r))
    }
}
fn bundle(address: Address, bytes: &[u8]) -> Bundle {
    vec![SourceInst {
        address,
        bytes: bytes.into(),
    }]
    .into()
}
fn scalar(b: &mut Builder, w: u32) {
    if !integer::lower(b, w) && !memory::lower(b, w) && !cop1::lower(b, w) {
        b.trap(TrapReason::Unimplemented);
    }
}
fn word(bytes: &[u8]) -> Result<u32, String> {
    Ok(u32::from_be_bytes(
        bytes
            .get(..4)
            .and_then(|b| b.try_into().ok())
            .ok_or("truncated MIPS instruction or delay slot")?,
    ))
}
/// The calls the control transfer makes: a direct call (`jal`, `bal`, ... linking `$ra`)
/// or a computed call (`jalr` linking `$ra`, through the target register's value read
/// before the delay slot).
fn lift_control(
    b: &mut Builder,
    w: u32,
    ctrl: Control,
    slot: u32,
    slot_source: Bundle,
) -> Transfer {
    let non_call = if matches!(ctrl.link, None | Some(0)) {
        Transfer::Jump
    } else {
        Transfer::Other
    };
    let branch = b.source.clone();
    let address = branch[0].address;
    let pc = address.pc;
    let cond = ctrl.condition(b, w);
    let (target, direct) = match ctrl.target {
        Target::Direct(pc) => (lit(Width::B64, pc), Some(Address { pc, ..address })),
        Target::Register(r) => (b.gpr(r), None),
    };
    let resume = Address {
        pc: pc.wrapping_add(8),
        ..address
    };
    let next = lit(Width::B64, resume.pc);
    if let Some(rd) = ctrl.link {
        b.set_gpr(rd, next);
    }
    if let Some(c) = cond
        && ctrl.likely
    {
        let (taken, skip) = b.split(c);
        b.at(skip);
        b.sequential_exit(next);
        b.at(taken);
    }
    // Normal branches can share the entire slot and still split to statically linkable exits:
    // the predicate is an immutable SSA snapshot, not a post-slot register read.
    let slot_bundle = slot_source.clone();
    b.source = slot_source;
    b.set_reg(PC, lit(Width::B64, pc.wrapping_add(4)));
    // scalar() also rejects unimplemented control encodings (including coprocessor branches).
    if Control::decode(pc.wrapping_add(4), slot).is_some() {
        b.trap(TrapReason::Unimplemented)
    } else {
        scalar(b, slot)
    }
    if !b.live() {
        return non_call;
    }
    b.source = branch;
    if let Some(c) = cond
        && !ctrl.likely
    {
        let (taken, skip) = b.split(c);
        b.at(skip);
        b.sequential_exit(next);
        b.at(taken);
    }
    let block = b.current();
    b.exit(target);
    // A call returns to the link it passes; a delay slot that rewrites `$ra` passes
    // another return address, so the transfer stays a plain machine jump.
    if ctrl.link != Some(31) || b.source_writes(&slot_bundle, RegId(31)) {
        return non_call;
    }
    match direct {
        Some(target) => Transfer::DirectCall(DirectCall { block, target, original_target: None, resume }),
        None => Transfer::ComputedCall(ComputedCall { block, resume }),
    }
}
impl Lifter for Vr4300 {
    fn register(&self, id: RegId) -> Option<RegDesc> {
        BANK.register(id)
    }
    fn format_instruction(&self, w: Window<'_>) -> Option<(usize, String)> {
        if !matches!(w.address.context, MIPS | MIPS_FR1) || w.bytes.len() < 4 {
            return None;
        }
        let raw = word(w.bytes).ok()?;
        if w.address.pc & 3 != 0 {
            return Some((4, format!("word {raw:#010x} (unaligned)")));
        }
        if let Some(ctrl) = Control::decode(w.address.pc, raw) {
            let slot_note = if ctrl.likely { "delay-slot likely" } else { "delay-slot" };
            if w.bytes.len() >= 8
                && let Ok(slot) = word(&w.bytes[4..])
            {
                return Some((4, format!("word {raw:#010x} (branch/jump; next {slot_note} word {slot:#010x})")));
            }
            return Some((4, format!("word {raw:#010x} (branch/jump; {slot_note} truncated)")));
        }
        Some((4, format!("word {raw:#010x}")))
    }
    fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
        self.lift_with_load_contract(w, Loads::Architectural)
    }
}

impl Vr4300 {
    /// A non-linking jump via the ABI return register, not a proof of its value.
    pub fn is_return_encoding(source: &SourceInst, link: RegId) -> bool {
        matches!(source.address.context, MIPS | MIPS_FR1) && source.bytes.len() == 4
            && matches!(word(&source.bytes).ok().and_then(|w| Control::decode(source.address.pc, w)),
                Some(Control { target: Target::Register(r), link: None | Some(0), .. }) if r == u32::from(link.0))
    }

    /// Whether this control instruction's delay slot may be annulled.
    /// Non-control instructions have no slot.
    pub fn delay_slot(address: Address, bytes: &[u8]) -> Option<bool> {
        Some(Control::decode(address.pc, word(bytes).ok()?)?.likely)
    }

    /// Omit the dynamic Address Error (load) branch only under an explicit
    /// naturally-aligned-load precondition. Stores and fetches keep their traps.
    pub fn lift_with_load_contract(&self, w: Window<'_>, loads: Loads) -> Result<Lifted, String> {
        if !matches!(w.address.context, MIPS | MIPS_FR1) {
            return Err("unknown VR4300 execution context".into());
        }
        let raw = word(w.bytes)?;
        let pc = w.address.pc;
        let mut b = Builder::new(bundle(w.address, &w.bytes[..4]), loads);
        let (len, transfer) = if pc & 3 != 0 {
            b.trap(TrapReason::Arch(4));
            (4, Transfer::Other)
        } else if let Some(ctrl) = Control::decode(pc, raw) {
            let slot = word(&w.bytes[4..])?;
            let source = bundle(
                Address {
                    pc: pc.wrapping_add(4),
                    ..w.address
                },
                &w.bytes[4..8],
            );
            (8, lift_control(&mut b, raw, ctrl, slot, source))
        } else {
            scalar(&mut b, raw);
            if b.live() {
                b.sequential_exit(lit(Width::B64, pc.wrapping_add(4)));
            }
            (4, Transfer::Other)
        };
        let (function, provenance, fallthrough) = b.finish();
        let mut unit = Lifted::new(function, provenance, len)
            .with_exits(Exits::new(transfer, [fallthrough, None]))
            .with_traps(|reason| reason == integer::SYSCALL);
        if len == 8 { unit.facts.instruction_phases = arch_common::InstructionPhases::Delayed; }
        Ok(unit)
    }
}
