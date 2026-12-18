//! Big-endian VR4300 in 64-bit operating mode. A control transfer is an eight-byte
//! instruction bundle: its target, predicate and link belong to the first instruction;
//! the second instruction runs before the transfer (unless annulled). Traps are host
//! boundaries, not a simulation of the CP0 exception vector, EPC/BD, caches or TLB.
//! COP1 contexts assume CU1 is enabled. `MIPS` selects Status.FR=0 (O32 pairs);
//! `MIPS_FR1` selects FR=1. A privileged status transition requires a new context.
use arch_common::{Abi, ComputedCall, DirectCall, Lifted, Lifter, RegDesc, Window};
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
pub const MIPS: ContextId = ContextId(0);
pub const MIPS_FR1: ContextId = ContextId(1);
pub const HI: RegId = RegId(32);
pub const LO: RegId = RegId(33);
pub const PC: RegId = RegId(34);
pub const FPR0: RegId = RegId(35);
pub const FCSR: RegId = RegId(67);
/// O32 argument registers and stack layout, viewed through the CPU's 64-bit registers.
/// Pointers in this ABI are sign-extended words, not arbitrary 64-bit C pointers. `$gp`
/// is caller-saved under O32 PIC. `$ra` is written by link instructions, before the slot.
/// An O32 `sw`/`lw` spill round trip preserves the low word of a GPR and
/// sign-extends it; it does not preserve arbitrary 64-bit entry data.
pub const O32: Abi<'static> = Abi {
    name: "o32",
    stack_pointer: RegId(29),
    program_counter: Some(PC),
    stack_alignment: 8,
    entry_stack: None,
    open_call_flags: &[],
    call_return_stack_adjust: 0,
    pointer_width: Width::B64,
    pointer_displacement: arch_common::PointerDisplacement::SignExtended(Width::B32),
    call_stack_home: 16,
    return_address: arch_common::ReturnAddress::Link { reg: RegId(31), contexts: &[MIPS, MIPS_FR1] },
    literal_pool_address: None,
    code_pointer: o32_code_pointer,
    args: &[RegId(4), RegId(5), RegId(6), RegId(7)],
    results: &[RegId(2), RegId(3)],
    // In FR=0 each even cell holds both halves of a double; the odd names
    // alias the upper halves rather than adding separate O32 lanes.
    fp_args: &[RegId(FPR0.0 + 12), RegId(FPR0.0 + 14)],
    fp_results: &[FPR0, RegId(FPR0.0 + 2)],
    arg_banks: arch_common::ArgBankLayout::LeadingFpPrefix,
    callee_saved: &[
        RegId(16),
        RegId(17),
        RegId(18),
        RegId(19),
        RegId(20),
        RegId(21),
        RegId(22),
        RegId(23),
        RegId(29),
        RegId(30),
    ],
};

/// An O32 code pointer: a word-aligned 32-bit address, sign-extended into the 64-bit
/// register view (a stored word reads back zero-extended, so both forms are accepted).
/// Calls through it stay in the caller's mode, taken as the default `MIPS` context.
fn o32_code_pointer(value: u64) -> Option<ir_core::provenance::Address> {
    let pc = if value <= u64::from(u32::MAX) { i64::from(value as u32 as i32) as u64 } else { value };
    let sign_extended = i64::from(pc as u32 as i32) as u64 == pc;
    (sign_extended && pc & 3 == 0).then_some(ir_core::provenance::Address { context: MIPS, pc })
}

const NAMES: [&str; 68] = [
    "$zero", "$at", "$v0", "$v1", "$a0", "$a1", "$a2", "$a3", "$t0", "$t1", "$t2", "$t3", "$t4",
    "$t5", "$t6", "$t7", "$s0", "$s1", "$s2", "$s3", "$s4", "$s5", "$s6", "$s7", "$t8", "$t9",
    "$k0", "$k1", "$gp", "$sp", "$fp", "$ra", "$hi", "$lo", "$pc", "$f0", "$f1", "$f2", "$f3",
    "$f4", "$f5", "$f6", "$f7", "$f8", "$f9", "$f10", "$f11", "$f12", "$f13", "$f14", "$f15",
    "$f16", "$f17", "$f18", "$f19", "$f20", "$f21", "$f22", "$f23", "$f24", "$f25", "$f26", "$f27",
    "$f28", "$f29", "$f30", "$f31", "$fcsr",
];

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
) -> (Option<DirectCall>, Option<ComputedCall>) {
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
        return (None, None);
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
        return (None, None);
    }
    match direct {
        Some(target) => (Some(DirectCall { block, target, resume }), None),
        None => (None, Some(ComputedCall { block, resume })),
    }
}
impl Lifter for Vr4300 {
    fn register(&self, id: RegId) -> Option<RegDesc> {
        Some(RegDesc {
            id,
            name: NAMES.get(usize::from(id.0))?,
            width: if id == FCSR { Width::B32 } else { Width::B64 },
        })
    }
    fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
        self.lift_with_load_contract(w, false)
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
    pub fn lift_with_load_contract(&self, w: Window<'_>, aligned_loads: bool) -> Result<Lifted, String> {
        if !matches!(w.address.context, MIPS | MIPS_FR1) {
            return Err("unknown VR4300 execution context".into());
        }
        let raw = word(w.bytes)?;
        let pc = w.address.pc;
        let mut b = Builder::new(bundle(w.address, &w.bytes[..4]), aligned_loads);
        let mut jump = false;
        let (len, (direct_call, computed_call)) = if pc & 3 != 0 {
            b.trap(TrapReason::Arch(4));
            (4, (None, None))
        } else if let Some(ctrl) = Control::decode(pc, raw) {
            jump = matches!(ctrl.link, None | Some(0));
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
            (4, (None, None))
        };
        let (function, provenance, fallthrough) = b.finish();
        Ok(Lifted::new(function, provenance, len).with_direct_call(direct_call)
            .with_computed_call(computed_call).with_explicit_jump(jump).with_fallthroughs([fallthrough, None]))
    }
}
