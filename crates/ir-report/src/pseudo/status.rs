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
                if def.lane != 0 { return None; }
                match (&def.inst.op, def.inst.args.as_slice()) {
                    (Op::ZExt(Width::B32), [inner]) => (1u64 << values.width(inner).bits()) - 1,
                    (Op::Binary(Binary::And), [x, y]) => [(x, y), (y, x)]
                        .into_iter()
                        .find_map(|(_, k)| values.small(k).filter(|&b| b & !self.sticky == 0))?,
                    _ => return None,
                }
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

#[derive(Clone, Copy)]
pub(super) enum SseDenormal<'a> {
    None,
    Always,
    One(FpFormat, &'a Operand),
    Two(FpFormat, &'a Operand, &'a Operand),
    Other(&'a Operand),
}

#[derive(Clone, Copy)]
pub(super) struct SseStatus<'a> {
    pub flags: &'a Operand,
    pub denormal: SseDenormal<'a>,
}

#[derive(Clone, Copy)]
pub(super) struct SseComplete<'a> {
    pub base: &'a Operand,
    pub status: SseStatus<'a>,
}

impl SseDenormal<'_> {
    pub(super) fn normalized(self, values: &Values<'_>) -> Self {
        let classify = |f: FpFormat, x: &Operand| {
            let mag = values.small(x)? & !f.sign_mask();
            Some((mag > f.exp_mask(), mag != 0 && mag <= f.frac_mask()))
        };
        match self {
            Self::One(f, x) => match classify(f, x) {
                Some((_, true)) => Self::Always,
                Some(_) => Self::None,
                None => self,
            },
            Self::Two(f, x, y) => match (classify(f, x), classify(f, y)) {
                (Some((true, _)), _) | (_, Some((true, _))) => Self::None,
                (Some((_, a)), Some((_, b))) => if a || b { Self::Always } else { Self::None },
                (Some((_, false)), _) => Self::One(f, y),
                (_, Some((_, false))) => Self::One(f, x),
                // A constant subnormal does not suppress the other input's NaN test.
                _ => self,
            },
            Self::Other(x) => match values.small(x) {
                Some(0) => Self::None,
                Some(1) => Self::Always,
                _ => self,
            },
            Self::None | Self::Always => self,
        }
    }
}

impl StatusRegisterModel {
    fn binary_args<'a>(values: &Values<'a>, arg: &Operand, op: Binary) -> Option<(&'a Operand, &'a Operand)> {
        let def = values.def(arg)?;
        let [a, b] = def.inst.args.as_slice() else { return None; };
        (def.lane == 0 && def.inst.op == Op::Binary(op)).then_some((a, b))
    }

    fn magnitude_base<'a>(values: &Values<'a>, arg: &'a Operand, format: FpFormat) -> Option<&'a Operand> {
        let width = format.width();
        let mask = Bits::from_u64(width, !format.sign_mask()).low_u64();
        let (a, b) = Self::binary_args(values, arg, Binary::And)?;
        [(a, b), (b, a)].into_iter().find_map(|(base, k)| {
            (values.width(base) == width && values.small(k) == Some(mask)).then_some(base)
        })
    }

    fn sse_denormal<'a>(values: &Values<'a>, arg: &'a Operand, flags: &'a Operand) -> Option<SseDenormal<'a>> {
        if values.width(arg) != Width::B1 {
            return None;
        }
        if values.small(arg) == Some(0) {
            return Some(SseDenormal::None);
        }
        let (a, b) = Self::binary_args(values, arg, Binary::And)?;
        let is_neither = |op: &Operand| -> bool {
            let Some((x, y)) = Self::binary_args(values, op, Binary::Eq) else { return false; };
            [(x, y), (y, x)].into_iter().any(|(hi, z)| {
                values.small(z) == Some(0)
                    && values.width(z).bits() == 2
                    && values.def(hi).is_some_and(|def| {
                        def.lane == 0
                            && matches!(def.inst.op, Op::Extract { lo: 3, width } if width.bits() == 2)
                            && def.inst.args.len() == 1
                            && def.inst.args.first() == Some(flags)
                    })
            })
        };
        let raw = [(a, b), (b, a)].into_iter().find_map(|(de, gate)| is_neither(gate).then_some(de))?;
        // Constant FP operands can leave one half of the two-source
        // denormal expression gated off: (subnormal(x) & 1) | (0 & finite(x)).
        let raw = if let Some((a, b)) = Self::binary_args(values, raw, Binary::Or) {
            let (a, b) = (values.boolean(a), values.boolean(b));
            values.zero_side(a, b).unwrap_or(raw)
        } else { values.boolean(raw) };
        let source = Self::match_denormal_source(values, raw).unwrap_or(SseDenormal::Other(raw));
        Some(source.normalized(values))
    }

    fn match_denormal_source<'a>(values: &Values<'a>, arg: &'a Operand) -> Option<SseDenormal<'a>> {
        let match_subnormal = |op: &'a Operand, format: FpFormat| -> Option<&'a Operand> {
            let (diff, limit) = Self::binary_args(values, op, Binary::ULe)?;
            if values.width(diff) != format.width() || values.small(limit) != Some(format.frac_mask() - 1) {
                return None;
            }
            let (mag, one) = Self::binary_args(values, diff, Binary::Sub)?;
            (values.small(one) == Some(1)).then_some(mag)
        };
        let match_below_nan = |op: &'a Operand, format: FpFormat| -> Option<&'a Operand> {
            let (mag, limit) = Self::binary_args(values, op, Binary::ULe)?;
            (values.width(mag) == format.width() && values.small(limit) == Some(format.exp_mask())).then_some(mag)
        };
        for format in [FpFormat::F32, FpFormat::F64] {
            if let Some(mag) = match_subnormal(arg, format)
                && let Some(rhs) = Self::magnitude_base(values, mag, format)
            {
                return Some(SseDenormal::One(format, rhs));
            }
            if let Some((left, right)) = Self::binary_args(values, arg, Binary::Or) {
                let arm = |op: &'a Operand| -> Option<(&'a Operand, &'a Operand)> {
                    let (a, b) = Self::binary_args(values, op, Binary::And)?;
                    [(a, b), (b, a)].into_iter().find_map(|(sub, non_nan)| {
                        Some((match_subnormal(sub, format)?, match_below_nan(non_nan, format)?))
                    })
                };
                if let (Some((r_mag, l_mag_a)), Some((l_mag_b, r_mag_b))) = (arm(left), arm(right))
                    && r_mag == r_mag_b
                    && l_mag_a == l_mag_b
                    && let Some(rhs) = Self::magnitude_base(values, r_mag, format)
                    && let Some(lhs) = Self::magnitude_base(values, l_mag_a, format)
                {
                    return Some(SseDenormal::Two(format, rhs, lhs));
                }
            }
        }
        None
    }

    /// Exact x86 lifter 6-bit sticky pack (`arch-x86/src/float.rs:246-264`):
    /// `{flags[0], flags[1], flags[2], flags[3], de, flags[4]}` with IV/DZ
    /// precedence over denormal operand reporting.
    pub fn sse_status<'a>(self, values: &Values<'a>, root: &'a Inst) -> Option<SseStatus<'a>> {
        if self != Self::MXCSR {
            return None;
        }
        let [out] = root.results.as_slice() else { return None; };
        if out.width.bits() != 6 {
            return None;
        }
        let concat = |op: &'a Operand, bits: u16| -> Option<(&'a Operand, &'a Operand)> {
            let def = values.def(op)?;
            let [hi, lo] = def.inst.args.as_slice() else { return None; };
            (def.lane == 0 && def.inst.op == Op::Concat && values.width(op).bits() == bits).then_some((hi, lo))
        };
        let extract_bit = |op: &Operand, lo: u16, expected_flags: Option<&'a Operand>| -> Option<&'a Operand> {
            let def = values.def(op)?;
            let [src] = def.inst.args.as_slice() else { return None; };
            if def.lane != 0
                || def.inst.op != (Op::Extract { lo, width: Width::B1 })
                || values.width(src) != Width::B5
            {
                return None;
            }
            if expected_flags.is_some_and(|expected| expected != src) {
                return None;
            }
            Some(src)
        };
        let (Op::Concat, [s5, invalid]) = (&root.op, root.args.as_slice()) else { return None; };
        let flags = extract_bit(invalid, 4, None)?;
        let (s4, de) = concat(s5, 5)?;
        let (s3, f3) = concat(s4, 4)?;
        let (s2, f2) = concat(s3, 3)?;
        let (f0, f1) = concat(s2, 2)?;
        extract_bit(f3, 3, Some(flags))?;
        extract_bit(f2, 2, Some(flags))?;
        extract_bit(f1, 1, Some(flags))?;
        extract_bit(f0, 0, Some(flags))?;
        let denormal = Self::sse_denormal(values, de, flags)?;
        Some(SseStatus { flags, denormal })
    }

    /// Exact x86 lifter MXCSR sticky update (`mxcsr | zext32(sse_status)`).
    pub fn sse_completion<'a>(self, values: &Values<'a>, root: &'a Inst) -> Option<SseComplete<'a>> {
        if self != Self::MXCSR {
            return None;
        }
        let [out] = root.results.as_slice() else { return None; };
        let (Op::Binary(Binary::Or), [a, b]) = (&root.op, root.args.as_slice()) else { return None; };
        if out.width != Width::B32 {
            return None;
        }
        [(a, b), (b, a)].into_iter().find_map(|(base, wide)| {
            if values.width(base) != Width::B32 {
                return None;
            }
            let zext = values.def(wide)?;
            let [status_op] = zext.inst.args.as_slice() else { return None; };
            if zext.lane != 0 || zext.inst.op != Op::ZExt(Width::B32) {
                return None;
            }
            let status_def = values.def(status_op)?;
            if status_def.lane != 0 {
                return None;
            }
            let status = self.sse_status(values, status_def.inst)?;
            Some(SseComplete { base, status })
        })
    }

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
        let origin = self.control_origin(values, capture, 0x6000)?;
        if values.width(directed) != Width::B1 { return None; }
        let directed = values.def(directed)?;
        let (Op::Binary(Binary::Xor), [a, b]) = (&directed.inst.op, directed.inst.args.as_slice()) else { return None; };
        for (low, high) in [(a, b), (b, a)] {
            if polarity(low, 13) == Some(capture) && polarity(high, 14) == Some(capture) {
                return Some(origin);
            }
        }
        None
    }

}
