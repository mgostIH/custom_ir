#![allow(clippy::unwrap_used)]

use ir_core::{
    ast::{Bits, FpFormat, FpInst, FpKind, FpPolicy, NanPolicy, Op, Tininess, TrapReason, Width},
    text::parse,
};
use ir_eval::{
    Event, Executable, Exit, MachineEnv,
    pure::{PureError, eval_pure},
};

use FpKind::{Add, Div, Fma, Mul, Sqrt, Sub};

const BV3: Width = Width::new(3).unwrap();
const BV5: Width = Width::new(5).unwrap();
const NEAREST: u64 = 0;
const ZERO: u64 = 1;
const DOWN: u64 = 2;
const UP: u64 = 3;
const MODES: [u64; 4] = [NEAREST, ZERO, DOWN, UP];
const INVALID: u64 = 0b1_0000;
const DIVZERO: u64 = 0b0_1000;
const OVERFLOW: u64 = 0b0_0100;
const UNDERFLOW: u64 = 0b0_0010;
const INEXACT: u64 = 0b0_0001;

// Keep the test's bit encodings independent of the evaluator's format implementation.
#[derive(Clone, Copy)]
struct Layout {
    format: FpFormat,
    width: Width,
    fraction: i32,
    bias: i32,
}

impl Layout {
    const F32: Self = Self {
        format: FpFormat::F32,
        width: Width::B32,
        fraction: 23,
        bias: 127,
    };
    const F64: Self = Self {
        format: FpFormat::F64,
        width: Width::B64,
        fraction: 52,
        bias: 1023,
    };
    const ALL: [Self; 2] = [Self::F32, Self::F64];

    fn sign(self) -> u64 {
        1 << (self.width.bits() - 1)
    }

    fn power_of_two(self, exponent: i32) -> u64 {
        ((self.bias + exponent) as u64) << self.fraction
    }

    fn min_normal(self) -> u64 {
        1 << self.fraction
    }

    fn inf(self) -> u64 {
        self.sign() - self.min_normal()
    }

    fn canonical_nan(self) -> u64 {
        self.inf() | (self.min_normal() >> 1)
    }
}

struct Harness {
    layout: Layout,
    policy: FpPolicy,
    out: Vec<Bits>,
}

impl Harness {
    fn new(layout: Layout) -> Self {
        Self {
            layout,
            policy: FpPolicy::default(),
            out: Vec::new(),
        }
    }

    fn run<const N: usize>(
        &mut self,
        kind: FpKind,
        inputs: [u64; N],
        mode: u64,
    ) -> Result<&[Bits], PureError> {
        let inst = FpInst {
            kind,
            format: self.layout.format,
            policy: self.policy,
        };
        let operands = inputs.map(|input| Bits::from_u64(self.layout.width, input));
        let rounding = Bits::from_u64(BV3, mode);
        let mut args = [&rounding; 4];
        for (arg, operand) in args.iter_mut().zip(&operands) {
            *arg = operand;
        }
        self.out.clear();
        eval_pure(&Op::Fp(inst), &args[..=N], &mut self.out)?;
        Ok(&self.out)
    }

    fn check<const N: usize>(
        &mut self,
        kind: FpKind,
        inputs: [u64; N],
        mode: u64,
        (result, flags): (u64, u64),
    ) {
        let Layout { format, width, .. } = self.layout;
        let policy = self.policy;
        let actual = self.run(kind, inputs, mode).unwrap();
        assert_eq!(
            actual,
            [Bits::from_u64(width, result), Bits::from_u64(BV5, flags)],
            "{format:?} {kind:?}({inputs:x?}), mode {mode}, {policy:?}"
        );
    }

    fn check_host<const N: usize>(&mut self, kind: FpKind, inputs: [u64; N], result: u64) {
        let Layout { format, width, .. } = self.layout;
        let actual = self.run(kind, inputs, NEAREST).unwrap();
        let [value, flags] = actual else {
            panic!("expected a result and flags for {format:?} {kind:?}");
        };
        assert_eq!(
            value,
            &Bits::from_u64(width, result),
            "{format:?} {kind:?}({inputs:x?}), nearest-even"
        );
        assert_eq!(flags.width(), BV5);
    }

    fn fault<const N: usize>(
        &mut self,
        kind: FpKind,
        inputs: [u64; N],
        mode: u64,
        reason: TrapReason,
    ) {
        assert_eq!(self.run(kind, inputs, mode), Err(PureError::Trap(reason)));
        assert!(
            self.out.is_empty(),
            "a fault must not publish either result"
        );
    }
}

fn finite_sample(layout: Layout, seed: &mut u64, bucket: usize) -> u64 {
    // xorshift64: fixed seed and no dependence on platform random state.
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    let sign = layout.sign();
    let one = layout.power_of_two(0);
    let min = layout.min_normal();
    let inf = layout.inf();
    let raw = *seed & (sign | (sign - 1));
    let sign_fraction = raw & (sign | (min - 1));
    match bucket % 16 {
        0 => sign_fraction,                 // subnormal or zero
        1 => sign_fraction | min,           // least normal binade
        2 => sign_fraction | one,           // [1, 2) in magnitude
        3 => sign_fraction | (one - min),   // [1/2, 1) in magnitude
        4 => sign_fraction | (inf - min),   // greatest finite binade
        _ if raw & inf == inf => raw ^ min, // exclude NaNs and infinity
        _ => raw,
    }
}

fn check_seeded(layout: Layout, hardware: impl Fn(u64, u64, u64) -> [u64; 6]) {
    let mut h = Harness::new(layout);
    let mut seed = 0x91e1_22ad_0745_0823;
    let sign = layout.sign();
    let max = layout.inf() - 1;
    for i in 0..2048 {
        let a = finite_sample(layout, &mut seed, i);
        let mut b = finite_sample(layout, &mut seed, i + 5);
        let c = finite_sample(layout, &mut seed, i + 11);
        // Include exact and near cancellation, not just independently sampled exponents.
        match i % 16 {
            6 => b = a ^ sign,
            7 if a & (sign - 1) != max => b = a + 1,
            _ => (),
        }
        if b & (sign - 1) == 0 {
            b |= 1; // keep the differential case out of 0/0 (NaN payloads are tested separately)
        }
        let [add, sub, mul, div, sqrt, fma] = hardware(a, b, c);
        for (kind, result) in [(Add, add), (Sub, sub), (Mul, mul), (Div, div)] {
            h.check_host(kind, [a, b], result);
        }
        h.check_host(Sqrt, [a & (sign - 1)], sqrt);
        h.check_host(Fma, [a, b, c], fma);
    }
}

#[test]
fn seeded_nearest_f32_matches_hardware() {
    check_seeded(Layout::F32, |a, b, c| {
        let [a, b, c] = [a, b, c].map(|raw| f32::from_bits(raw as u32));
        [a + b, a - b, a * b, a / b, a.abs().sqrt(), a.mul_add(b, c)]
            .map(|x| u64::from(x.to_bits()))
    });
}

#[test]
fn seeded_nearest_f64_matches_hardware() {
    check_seeded(Layout::F64, |a, b, c| {
        let [a, b, c] = [a, b, c].map(f64::from_bits);
        [a + b, a - b, a * b, a / b, a.abs().sqrt(), a.mul_add(b, c)].map(f64::to_bits)
    });
}

#[test]
fn directed_rounding_and_nearest_even_ties() {
    for f in Layout::ALL {
        let mut h = Harness::new(f);
        let one = f.power_of_two(0);
        let half_ulp = f.power_of_two(-f.fraction - 1);
        let sign = f.sign();
        for (kind, args, results) in [
            (Add, [one, half_ulp], [one, one, one, one + 1]),
            (
                Add,
                [one + 1, half_ulp],
                [one + 2, one + 1, one + 1, one + 2],
            ),
            (Sub, [one, sign | half_ulp], [one, one, one, one + 1]),
            (
                Add,
                [sign | one, sign | half_ulp],
                [sign | one, sign | one, sign | (one + 1), sign | one],
            ),
        ] {
            for (mode, result) in MODES.into_iter().zip(results) {
                h.check(kind, args, mode, (result, INEXACT));
            }
        }
        for (mode, result) in MODES.into_iter().zip([one, one, one, one + 1]) {
            // sqrt(1 + ulp) is strictly between 1 and the midpoint to its next neighbor.
            h.check(Sqrt, [one + 1], mode, (result, INEXACT));
            h.check(Fma, [one, one, half_ulp], mode, (result, INEXACT));
        }
    }
}

#[test]
fn signed_zeros_and_exact_fused_cancellation() {
    for f in Layout::ALL {
        let mut h = Harness::new(f);
        let sign = f.sign();
        let one = f.power_of_two(0);
        let two = f.power_of_two(1);
        let max = f.inf() - 1;
        for mode in MODES {
            let cancel = if mode == DOWN { sign } else { 0 };
            h.check(Add, [0, sign], mode, (cancel, 0));
            h.check(Add, [sign, sign], mode, (sign, 0));
            h.check(Sub, [0, 0], mode, (cancel, 0));
            h.check(Sub, [one, one], mode, (cancel, 0));
            h.check(Mul, [sign, sign | two], mode, (0, 0));
            h.check(Div, [sign, two], mode, (sign, 0));
            h.check(Sqrt, [sign], mode, (sign, 0));
            h.check(Sqrt, [f.power_of_two(2)], mode, (two, 0));
            h.check(Fma, [one, one, sign | one], mode, (cancel, 0));
            h.check(Fma, [sign, one, sign], mode, (sign, 0));
            // (1 + u)(1 - u) - 1 = -u², even though the nearest product rounds to 1.
            h.check(
                Fma,
                [one + 1, one - 2, sign | one],
                mode,
                (sign | f.power_of_two(-2 * f.fraction), 0),
            );
            // A fused intermediate may exceed max finite without the final result overflowing.
            h.check(Fma, [max, two, sign | max], mode, (max, 0));
        }
        h.check(Mul, [one + 1, one - 2], NEAREST, (one, INEXACT));
    }
}

#[test]
fn overflow_and_gradual_underflow_flags() {
    for f in Layout::ALL {
        let mut h = Harness::new(f);
        let sign = f.sign();
        let min = f.min_normal();
        let inf = f.inf();
        let max = inf - 1;
        let two = f.power_of_two(1);
        let half_ulp_max = f.power_of_two(f.bias - f.fraction - 1);
        let half_subnormal_divisor = f.power_of_two(f.fraction + 1);
        h.check(Mul, [min, f.power_of_two(-1)], NEAREST, (min >> 1, 0));
        for (mode, positive, negative) in [
            (NEAREST, inf, sign | inf),
            (ZERO, max, sign | max),
            (DOWN, max, sign | inf),
            (UP, inf, sign | max),
        ] {
            h.check(Mul, [max, two], mode, (positive, OVERFLOW | INEXACT));
            h.check(Mul, [sign | max, two], mode, (negative, OVERFLOW | INEXACT));
            // Half an ulp above max crosses the exponent limit only when rounded up.
            let flags = INEXACT | if positive == inf { OVERFLOW } else { 0 };
            h.check(Add, [max, half_ulp_max], mode, (positive, flags));
            // Half of the least subnormal rounds to an even zero, or away from zero
            // to the least subnormal under the directed mode for that sign.
            h.check(
                Div,
                [min, half_subnormal_divisor],
                mode,
                (u64::from(mode == UP), UNDERFLOW | INEXACT),
            );
            h.check(
                Div,
                [sign | min, half_subnormal_divisor],
                mode,
                (sign | u64::from(mode == DOWN), UNDERFLOW | INEXACT),
            );
        }
    }
}

#[test]
fn tininess_before_and_after_unbounded_exponent_rounding() {
    for f in Layout::ALL {
        let mut h = Harness::new(f);
        let one = f.power_of_two(0);
        let min = f.min_normal();
        for (tininess, near_normal_flags) in [
            (Tininess::Before, UNDERFLOW | INEXACT),
            (Tininess::After, INEXACT),
        ] {
            h.policy.tininess = tininess;
            // min_normal*(1+u)*(1-u) is just below min_normal. Unbounded-exponent
            // nearest rounding to the target precision already brings it up to min_normal.
            h.check(Mul, [min + 1, one - 2], NEAREST, (min, near_normal_flags));
            h.check(
                Mul,
                [min + 1, one - 2],
                ZERO,
                (min - 1, UNDERFLOW | INEXACT),
            );
            // The midpoint between max subnormal and min normal is representable with
            // an unbounded exponent. It is still tiny even though its final bits are normal.
            h.check(Mul, [min, one - 1], NEAREST, (min, UNDERFLOW | INEXACT));
        }
    }
}

#[test]
fn infinities_and_nan_payload_policies() {
    for f in Layout::ALL {
        let mut h = Harness::new(f);
        let sign = f.sign();
        let one = f.power_of_two(0);
        let inf = f.inf();
        let canonical = f.canonical_nan();
        let quiet = sign | canonical | 0x51;
        let signaling = inf | 0x137;
        let quieted = canonical | 0x137;
        for (kind, operands) in [
            (Add, [inf, sign | inf]),
            (Sub, [inf, inf]),
            (Mul, [sign, inf]),
            (Div, [0, sign]),
            (Div, [inf, inf]),
        ] {
            h.check(kind, operands, NEAREST, (canonical, INVALID));
        }
        h.check(Div, [one, sign], NEAREST, (sign | inf, DIVZERO));
        h.check(Div, [sign | inf, sign], NEAREST, (inf, 0));
        h.check(Div, [sign | one, inf], NEAREST, (sign, 0));
        h.check(Sqrt, [inf], NEAREST, (inf, 0));
        h.check(Sqrt, [sign | one], NEAREST, (canonical, INVALID));
        h.check(Fma, [0, inf, one], NEAREST, (canonical, INVALID));
        h.check(Fma, [inf, one, sign | inf], NEAREST, (canonical, INVALID));
        h.check(Add, [quiet, signaling], NEAREST, (quiet, INVALID));
        h.check(Add, [signaling, quiet], NEAREST, (quieted, INVALID));
        h.check(Sub, [one, quiet], NEAREST, (quiet, 0));
        h.check(Fma, [one, quiet, quieted], NEAREST, (quiet, 0));
        h.policy.nan = NanPolicy::FirstNegative;
        h.check(Add, [inf, sign | inf], NEAREST, (sign | canonical, INVALID));
        h.check(Sqrt, [sign | one], NEAREST, (sign | canonical, INVALID));
        h.check(Fma, [0, inf, one], NEAREST, (sign | canonical, INVALID));
        h.check(Fma, [0, inf, quieted], NEAREST, (quieted, INVALID));
        h.check(Add, [quiet, signaling], NEAREST, (quiet, INVALID));
        h.check(Add, [signaling, quiet], NEAREST, (quieted, INVALID));
        h.check(Sqrt, [quieted], NEAREST, (quieted, 0));
        h.policy.nan = NanPolicy::Canonical;
        h.check(Add, [quiet, signaling], NEAREST, (canonical, INVALID));
        h.check(Sqrt, [quiet], NEAREST, (canonical, 0));
    }
}

#[test]
fn daz_ftz_and_subnormal_trap_precedence() {
    for f in Layout::ALL {
        let mut h = Harness::new(f);
        let sign = f.sign();
        let min = f.min_normal();
        let one = f.power_of_two(0);
        let half = f.power_of_two(-1);
        let two = f.power_of_two(1);
        let inputs = [sign | 1, two];
        let subnormal_output = [sign | min, half];
        h.check(Mul, inputs, NEAREST, (sign | 2, 0));
        h.check(Mul, subnormal_output, NEAREST, (sign | (min >> 1), 0));
        h.policy.daz = true;
        h.check(Mul, inputs, NEAREST, (sign, 0));
        h.check(Div, [one, sign | 1], NEAREST, (sign | f.inf(), DIVZERO));
        h.check(Mul, subnormal_output, NEAREST, (sign | (min >> 1), 0));
        h.policy.daz = false;
        h.policy.ftz = true;
        h.check(Mul, subnormal_output, NEAREST, (sign, UNDERFLOW | INEXACT));
        // FTZ does not flush input subnormals if the result is normal.
        h.check(Mul, [1, f.power_of_two(f.fraction)], NEAREST, (min, 0));
        h.policy.daz = true;
        h.policy.trap_subnormal = true;
        h.fault(Mul, inputs, NEAREST, TrapReason::FpSubnormal);
        h.fault(Mul, subnormal_output, NEAREST, TrapReason::FpSubnormal);
        // Traps apply to nonzero subnormals, not to an inexact zero.
        h.check(
            Mul,
            [sign | min, f.power_of_two(-f.fraction - 1)],
            NEAREST,
            (sign, UNDERFLOW | INEXACT),
        );
        for mode in 4..=7 {
            h.fault(Add, [one, one], mode, TrapReason::FpRoundingMode);
        }
    }
}

#[test]
fn text_roundtrip_executes_both_results_and_fp_faults_are_terminal() -> Result<(), String> {
    #[derive(Default)]
    struct Host(Vec<TrapReason>);
    impl MachineEnv for Host {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            let Event::Trap(reason) = event else {
                panic!("unexpected FP host event: {event:?}")
            };
            self.0.push(reason);
            Ok(None)
        }
    }

    let function = parse(
        "fn @fused(%a: bv32, %b: bv32, %c: bv32, %rm: bv3) -> (bv32, bv5) {
            bb0:
                %r: bv32, %flags: bv5 = ffma[f32, daz=off, ftz=on, nan=first, tininess=after, trap_subnormal=on] %a, %b, %c, %rm
                ret %r, %flags
        }",
    )?;
    let roundtrip = parse(&function.to_string())?;
    assert_eq!(roundtrip, function);
    let exe = Executable::new(&roundtrip)?;
    let f = Layout::F32;
    let one = f.power_of_two(0);
    let half_ulp = f.power_of_two(-f.fraction - 1);
    let args = |a, b, c, mode| {
        [
            Bits::from_u64(Width::B32, a),
            Bits::from_u64(Width::B32, b),
            Bits::from_u64(Width::B32, c),
            Bits::from_u64(BV3, mode),
        ]
    };
    for (mode, expected) in [(NEAREST, one), (UP, one + 1)] {
        assert_eq!(
            exe.start(&args(one, one, half_ulp, mode))?
                .run(&mut Host::default(), 2)?,
            Exit::Return(vec![
                Bits::from_u64(Width::B32, expected),
                Bits::from_u64(BV5, INEXACT),
            ])
        );
    }
    for (inputs, fault) in [
        (args(one, one, half_ulp, 4), TrapReason::FpRoundingMode),
        (args(1, one, 0, NEAREST), TrapReason::FpSubnormal),
        (
            args(f.min_normal(), f.power_of_two(-1), 0, NEAREST),
            TrapReason::FpSubnormal,
        ),
    ] {
        let mut machine = exe.start(&inputs)?;
        let mut host = Host::default();
        assert_eq!(machine.run(&mut host, 2)?, Exit::Trap(fault));
        assert!(machine.step(&mut host).is_err());
        assert_eq!(host.0, [fault], "fault handler must run exactly once");
        assert!(machine.site().is_none(), "FP fault must stop execution");
    }
    Ok(())
}
