//! Architectural status lanes. Recognition requires both the ISA register
//! identity and the register dictionary of the selected view. No floating
//! operation, exception predicate, or callback is itself removable here.
use super::facts::{Def, Values};
use crate::dossier::Input;
use arch_common::registers::{mips, x86};
use ir_core::ast::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct StatusRegisterModel {
    pub reg: RegId,
    pub name: &'static str,
    pub control: u64,
    pub sticky: u64,
    pub causes: u64,
    pub enables: u64,
    pub condition: u64,
    pub flag_lane: u8,
}

impl StatusRegisterModel {
    pub const MXCSR: Self = Self {
        reg: x86::MXCSR, name: "mxcsr", control: 0xffff_ffc0, sticky: 0x3f,
        causes: 0, enables: 0x1f80, condition: 0, flag_lane: 0,
    };
    pub const FCSR: Self = Self {
        reg: mips::FCSR, name: "$fcsr", control: 0x0100_0f83, sticky: 0x7c,
        causes: 0x3f000, enables: 0xf80, condition: 1 << 23, flag_lane: 0,
    };

    pub fn fp(input: &Input<'_>) -> Option<Self> {
        let model = match input.isa {
            "x86" => Self::MXCSR,
            "mips" => Self::FCSR,
            _ => return None,
        };
        (input.supplements.reg_names?(model.reg)? == model.name).then_some(model)
    }

    pub fn for_register(input: &Input<'_>, reg: RegId, width: Width) -> Option<Self> {
        match width {
            Width::B32 => Self::fp(input).filter(|m| m.reg == reg),
            Width::B1 => {
                let bit = input.abi.open_call_flags.iter().position(|&r| r == reg)?;
                Some(Self { reg, name: "flag", control: 0, sticky: 0, causes: 0,
                    enables: 0, condition: 1, flag_lane: 1 << bit })
            }
            _ => None,
        }
    }

    pub fn status(self) -> u64 { self.sticky | self.causes | self.condition }

    /// x86 masks are active-high *disable* bits. Rounding bits are dynamic.
    pub fn default_guard(self) -> Option<(u64, u64)> {
        (self == Self::MXCSR).then_some((self.control & !0x6000, self.enables))
    }

    /// Only strip a word operation if it provably preserves every checked
    /// bit. In particular a trap computed from flags AND enables is not an
    /// invariant. The canonical base is an SSA capture, not a register name.
    pub fn control_origin<'a>(self, values: &Values<'a>, mut arg: &'a Operand, mask: u64) -> Option<&'a Operand> {
        if mask == 0 || mask & !self.control != 0 { return None; }
        loop {
            let Def { inst, lane: 0, .. } = values.def(arg)? else { return None; };
            match (&inst.op, inst.args.as_slice()) {
                (Op::ReadReg(reg, Width::B32), []) if *reg == self.reg => return Some(arg),
                (Op::Binary(Binary::And), [a, b]) => {
                    arg = [(a, b), (b, a)].into_iter().find_map(|(base, k)| {
                        (values.small(k)? & mask == mask).then_some(base)
                    })?;
                }
                (Op::Binary(Binary::Or), _) => arg = self.sticky_parts(values, arg)?.0,
                (Op::Select, _) => arg = self.completion(values, inst)?.base,
                _ => return None,
            }
        }
    }

    /// Sufficient proof for a sticky OR, not a general write-mask guess.
    pub fn sticky_parts<'a>(self, values: &Values<'a>, arg: &Operand) -> Option<(&'a Operand, &'a Operand)> {
        let Def { inst, lane: 0, .. } = values.def(arg)? else { return None; };
        let (Op::Binary(Binary::Or), [a, b]) = (&inst.op, inst.args.as_slice()) else { return None; };
        [(a, b), (b, a)].into_iter().find_map(|(base, status)| {
            let bits = if let Some(bits) = values.small(status) { bits } else {
                let def = values.def(status)?;
                if def.inst.op != Op::ZExt(Width::B32) { return None; }
                (1u64 << values.width(&def.inst.args[0]).bits()) - 1
            };
            (values.width(base) == Width::B32 && bits & !self.sticky == 0).then_some((base, status))
        })
    }

    pub fn sticky_base<'a>(self, values: &Values<'a>, mut arg: &'a Operand) -> Option<&'a Operand> {
        while let Some((base, _)) = self.sticky_parts(values, arg) { arg = base; }
        (values.def(arg)?.inst.op == Op::ReadReg(self.reg, Width::B32)).then_some(arg)
    }

    /// Exact VR4300 completion, including the *taken* exception state.
    /// A trapping completion replaces Cause but neither sticky flags nor C.
    /// Keep the actual condition and flags, never infer them from an FP op.
    pub fn completion<'a>(self, values: &Values<'a>, root: &'a Inst) -> Option<FpUpdate<'a>> {
        if self != Self::FCSR { return None; }
        let (Op::Select, [trap, raised, done]) = (&root.op, root.args.as_slice()) else { return None; };
        let binary = |arg: &Operand, op| {
            let def = values.def(arg)?;
            let [a, b] = def.inst.args.as_slice() else { return None; };
            (def.lane == 0 && def.inst.op == Op::Binary(op)).then_some((a, b))
        };
        let shifted = |arg: &Operand, mask: u64, width: Width| {
            let (wide, count) = binary(arg, Binary::Shl)?;
            if values.small(count)? != u64::from(mask.trailing_zeros()) { return None; }
            let def = values.def(wide)?;
            let [source] = def.inst.args.as_slice() else { return None; };
            (def.inst.op == Op::ZExt(Width::B32) && values.width(source) == width).then_some(source)
        };
        let (cleared, cause) = binary(raised, Binary::Or)?;
        let flags = shifted(cause, self.causes, Width::B5)?;
        let (base, mask) = binary(cleared, Binary::And)?;
        if values.small(mask)? != u64::from(u32::MAX) ^ self.causes { return None; }
        let (mut status, mut sticky) = binary(done, Binary::Or)?;
        let mut condition = None;
        if status != raised {
            condition = Some(shifted(sticky, self.condition, Width::B1)?);
            let (completed, clear) = binary(status, Binary::And)?;
            if values.small(clear)? != u64::from(u32::MAX) ^ self.condition { return None; }
            (status, sticky) = binary(completed, Binary::Or)?;
        }
        if status != raised || shifted(sticky, self.sticky, Width::B5)? != flags { return None; }
        Some(FpUpdate { base, flags, trap, condition })
    }
}

#[derive(Clone, Copy)]
pub(super) struct FpUpdate<'a> {
    pub base: &'a Operand,
    pub flags: &'a Operand,
    pub trap: &'a Operand,
    pub condition: Option<&'a Operand>,
}

impl StatusRegisterModel {
    /// x86 RC bits 14:13 encode nearest/down/up/chop; the IR's bv3
    /// rounding mode needs the exact permutation 000/010/011/001.
    pub fn rounding<'a>(
        self, values: &Values<'a>, root: &'a Inst,
    ) -> Option<&'a Operand> {
        if self != Self::MXCSR { return None; }
        let [out] = root.results.as_slice() else { return None; };
        if out.width != Width::B3 { return None; }
        let mode = match (&root.op, root.args.as_slice()) {
            (Op::Concat, [zero, mode]) if values.width(zero) == Width::B1 && values.small(zero) == Some(0) => mode,
            (Op::ZExt(Width::B3), [mode]) => mode,
            _ => return None,
        };
        if values.width(mode).bits() != 2 { return None; }
        let mode = values.def(mode)?;
        let (Op::Concat, [directed, high]) = (&mode.inst.op, mode.inst.args.as_slice()) else {
            return None;
        };
        let polarity = |arg: &'a Operand, bit| {
            let def = values.def(arg)?;
            let (Op::Extract { lo, width: Width::B1 }, [capture]) = (&def.inst.op, def.inst.args.as_slice()) else {
                return None;
            };
            (def.lane == 0 && *lo == bit && values.width(arg) == Width::B1 && values.width(capture) == Width::B32)
                .then_some(capture)
        };
        let capture = polarity(high, 14)?;
        self.control_origin(values, capture, 0x6000)?;
        if values.width(directed) != Width::B1 { return None; }
        let directed = values.def(directed)?;
        let (Op::Binary(Binary::Xor), [a, b]) = (&directed.inst.op, directed.inst.args.as_slice()) else { return None; };
        for (low, high) in [(a, b), (b, a)] {
            if polarity(low, 13) == Some(capture) && polarity(high, 14) == Some(capture) {
                return Some(capture);
            }
        }
        None
    }

}
