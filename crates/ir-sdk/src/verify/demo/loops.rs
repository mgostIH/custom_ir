//! Built-in loop annotations for `verify --demo ... --inductive`: the fixture's
//! restoring-division loop (one cut point), and the real ROM's shift-and-subtract
//! division (three cut points: two loops aligning the divisor, one taking four quotient
//! bits per iteration).
use ir_core::ast::{Function, Op, Operand};
use ir_sat::spec::{CutValue, LoopAnnotation, Measure, Predicate, Split};

use super::*;

/// The block control enters when the guest PC becomes `pc`: the target of a jump from a
/// block whose last PC write is that constant.
pub(super) fn block_at_pc(binary: &Function, pc: u64) -> Option<usize> {
    let mut found = None;
    for block in &binary.blocks {
        let ir_core::ast::Term::Jump(edge) = &block.term else {
            continue;
        };
        let last_pc =
            block
                .insts
                .iter()
                .rev()
                .find_map(|inst| match (&inst.op, inst.args.first()) {
                    (Op::WriteReg(reg, _), Some(Operand::Imm(value))) if *reg == PC => {
                        Some(value.low_u64())
                    }
                    _ => None,
                });
        if last_pc == Some(pc) {
            let target = edge.block.0 as usize;
            if found.is_some_and(|f| f != target) {
                return None;
            }
            found = Some(target);
        }
    }
    found
}

/// The restoring loop's state at its head, after `32 - r3` steps of dividing `n` by `d`
/// (`d != 0`): `r1 = d`, `1 <= r3 <= 32`, `r2 = (n >> r3) % d` and
/// `r0 = (n << (32 - r3)) | (n >> r3) / d`. For the signed helpers `n` and `d` are the
/// entry magnitudes, `r4` holds the sign source and `r5` selects the remainder; `sp` is
/// the stack pointer the helper set up before the loop.
pub(super) fn invariant(kind: Kind) -> String {
    relation(kind, true)
}

fn relation(kind: Kind, full: bool) -> String {
    let signed = !matches!(kind, Kind::UnsignedDiv);
    let mut text = String::from(
        "fn @division_loop(%e0: bv32, %e1: bv32, %e13: bv32, %r0: bv32, %r1: bv32, %r2: bv32, %r3: bv32, \
         %r4: bv32, %r5: bv32, %sp: bv32) -> bv1 {\n  entry:\n",
    );
    if signed {
        text.push_str(
            "    %n_negative: bv1 = slt %e0, 0:bv32\n    %n_negated: bv32 = neg %e0\n    %n: bv32 = select %n_negative, %n_negated, %e0\n\
             \x20   %d_negative: bv1 = slt %e1, 0:bv32\n    %d_negated: bv32 = neg %e1\n    %d: bv32 = select %d_negative, %d_negated, %e1\n",
        );
        let (sign, select) = if matches!(kind, Kind::SignedDiv) {
            ("xor %e0, %e1", "0:bv32")
        } else {
            ("or %e0, 0:bv32", "1:bv32")
        };
        text.push_str(&format!(
            "    %sign: bv32 = {sign}\n    %sign_ok: bv1 = eq %r4, %sign\n    %mode_ok: bv1 = eq %r5, {select}\n\
             \x20   %frame: bv32 = sub %e13, 12:bv32\n"
        ));
    } else {
        text.push_str(
            "    %n: bv32 = or %e0, 0:bv32\n    %d: bv32 = or %e1, 0:bv32\n    %sign_ok: bv1 = eq 0:bv1, 0:bv1\n\
             \x20   %mode_ok: bv1 = eq 0:bv1, 0:bv1\n    %frame: bv32 = or %e13, 0:bv32\n",
        );
    }
    text.push_str(
        "    %nonzero: bv1 = ne %d, 0:bv32\n    %divisor: bv1 = eq %r1, %d\n    %low: bv1 = ule 1:bv32, %r3\n    %high: bv1 = ule %r3, 32:bv32\n\
         \x20   %t: bv32 = lshr %n, %r3\n    %q: bv32 = udiv %t, %d\n    %r: bv32 = urem %t, %d\n    %rem_ok: bv1 = eq %r2, %r\n\
         \x20   %k: bv32 = sub 32:bv32, %r3\n    %top: bv32 = shl %n, %k\n    %want: bv32 = or %top, %q\n    %quo_ok: bv1 = eq %r0, %want\n\
         \x20   %sp_ok: bv1 = eq %sp, %frame\n",
    );
    text.push_str(if full {
        "    %a1: bv1 = and %nonzero, %divisor\n    %a2: bv1 = and %a1, %low\n    %a3: bv1 = and %a2, %high\n\
         \x20   %a4: bv1 = and %a3, %rem_ok\n    %a5: bv1 = and %a4, %quo_ok\n    %a6: bv1 = and %a5, %sp_ok\n\
         \x20   %a7: bv1 = and %a6, %sign_ok\n    %ok: bv1 = and %a7, %mode_ok\n    ret %ok\n}\n"
    } else {
        "    %ok: bv1 = and %rem_ok, %quo_ok\n    ret %ok\n}\n"
    });
    text
}

/// The annotations of `kind`'s fixture loop (cut where the guest PC becomes `loop_pc`):
/// the [`invariant`] (with `full` false only its remainder and quotient relations, the
/// core a `--houdini` user states; Houdini has to find the divisor, count, frame and
/// sign clauses), the count `r3` as termination measure, and one split case per count
/// so each step's shifts are constants.
pub(super) fn division(
    kind: Kind,
    binary: &Function,
    loop_pc: u64,
    full: bool,
) -> Result<Vec<LoopAnnotation>, String> {
    let header = block_at_pc(binary, loop_pc)
        .ok_or_else(|| format!("no unique loop head at {loop_pc:#x}"))?;
    let register = |r: u16| CutValue::Register(RegId(r));
    Ok(vec![LoopAnnotation {
        header,
        invariant: Predicate {
            function: text::parse(&if full {
                invariant(kind)
            } else {
                relation(kind, false)
            })?,
            args: vec![
                CutValue::Entry(R0),
                CutValue::Entry(R1),
                CutValue::Entry(SP),
                register(0),
                register(1),
                register(2),
                register(3),
                register(4),
                register(5),
                CutValue::Register(SP),
            ],
        },
        extra: Vec::new(),
        variant: Some(Measure {
            function: text::parse("fn @count(%r3: bv32) -> bv32 {\n  entry:\n    ret %r3\n}")?,
            args: vec![register(3)],
            signed: false,
        }),
        split: Some(Split::range(register(3), 1, 32)?),
    }])
}

/// One IR predicate built clause by clause: `line` binds a value, `require` conjoins a
/// `bv1` value into the result.
struct Clauses {
    text: String,
    all: Vec<String>,
}

impl Clauses {
    fn new(signature: &str) -> Self {
        Self {
            text: format!("fn @{signature} -> bv1 {{\n  entry:\n"),
            all: Vec::new(),
        }
    }

    fn line(&mut self, name: &str, ty: &str, rhs: &str) {
        self.text.push_str(&format!("    %{name}: {ty} = {rhs}\n"));
    }

    fn require(&mut self, name: &str, rhs: &str) {
        self.line(name, "bv1", rhs);
        self.all.push(name.to_owned());
    }

    fn finish(mut self) -> String {
        let mut acc = self.all[0].clone();
        for (i, next) in self.all[1..].to_vec().iter().enumerate() {
            let name = format!("all{i}");
            self.line(&name, "bv1", &format!("and %{acc}, %{next}"));
            acc = name;
        }
        format!("{}    ret %{acc}\n}}\n", self.text)
    }
}

/// The real helpers' magnitudes: `n` and `d` are the entry `r0`/`r1` (unsigned) or their
/// absolute values (signed).
fn magnitudes(c: &mut Clauses, signed: bool) {
    if signed {
        for (name, entry) in [("n", "e0"), ("d", "e1")] {
            c.line(
                &format!("{name}_negative"),
                "bv1",
                &format!("slt %{entry}, 0:bv32"),
            );
            c.line(&format!("{name}_negated"), "bv32", &format!("neg %{entry}"));
            c.line(
                name,
                "bv32",
                &format!("select %{name}_negative, %{name}_negated, %{entry}"),
            );
        }
    } else {
        c.line("n", "bv32", "or %e0, 0:bv32");
        c.line("d", "bv32", "or %e1, 0:bv32");
    }
}

/// How a division helper's phase-3 invariant states the quotient bits done so far.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Style {
    /// Through `udiv`/`urem` of the dividend's processed high bits (round 3).
    Quotient,
    /// Division-free: `zext64(r2) * zext64(d) + zext64(r0) = zext64(n)` with `r2`'s
    /// low `k + 1` bits clear and `r0 >> (k + 1) < d`, which is equivalent.
    Multiplicative,
}

/// The real ROM's division state at the head of loop `phase` (1 and 2 shift the divisor
/// `r1 = d << k` and the bit `r3 = 1 << k` up by 4 and by 1 while `r1` is below `r4` and
/// `n`; 3 subtracts `r1 >> i` for `i < 4` and shifts both down by 4). `k = ctz(r3)`, and
/// no shift loses a divisor bit. In phase 3 the quotient bits above `k` are done: with
/// `t = n >> (k + 1)`, `r0 = (t % d) << (k + 1) | (n mod 2^(k + 1))` and (division)
/// `r2 = (t / d) << (k + 1)`. The signed helpers keep the sign source in `r12`
/// (`__divsi3`) or the pushed dividend on the stack (`__modsi3`), and push one word per
/// saved value. For `__modsi3`, phase 1's `k` is a multiple of 4, and afterwards `k`
/// exceeds 28 only if the divisor before the last shift was below `n`: facts that rule
/// out unreachable high-bit states and let its proof fit a smaller tick budget.
/// [`Style::Multiplicative`] needs the quotient register, so only the division helpers
/// take it. With `full` false, only phase 3's quotient-bit relation (the core a
/// `--houdini` user states; phases 1 and 2 state nothing): Houdini has to find the
/// divisor, bit, frame, sign and phase-1/2 clauses.
pub(super) fn real_relation(kind: Kind, phase: u8, style: Style, full: bool) -> String {
    let signed = !matches!(kind, Kind::UnsignedDiv);
    let mut c = Clauses::new(
        "real_division(%e0: bv32, %e1: bv32, %e13: bv32, %r0: bv32, %r1: bv32, %r2: bv32, %r3: bv32, %r4: bv32, \
         %r12: bv32, %sp: bv32)",
    );
    magnitudes(&mut c, signed);
    if !full {
        c.line("k", "bv32", "ctz %r3");
        if phase < 3 {
            c.require("stated", "eq 0:bv1, 0:bv1");
        }
    } else {
        c.require("nonzero", "ne %d, 0:bv32");
        c.line("r3_less", "bv32", "sub %r3, 1:bv32");
        c.line("r3_low", "bv32", "and %r3, %r3_less");
        c.line("r3_nonzero", "bv1", "ne %r3, 0:bv32");
        c.line("r3_single", "bv1", "eq %r3_low, 0:bv32");
        c.require("power", "and %r3_nonzero, %r3_single");
        c.line("k", "bv32", "ctz %r3");
        c.line("shifted", "bv32", "shl %d, %k");
        c.require("divisor", "eq %r1, %shifted");
        c.line("back", "bv32", "lshr %r1, %k");
        c.require("exact", "eq %back, %d");
        let pushed = if matches!(kind, Kind::SignedRem) {
            8
        } else {
            4
        };
        c.line("frame", "bv32", &format!("sub %e13, {pushed}:bv32"));
        c.require("stack", "eq %sp, %frame");
    }
    if full && matches!(kind, Kind::SignedDiv) {
        c.line("sign", "bv32", "xor %e0, %e1");
        c.require("sign_kept", "eq %r12, %sign");
    }
    if full && matches!(kind, Kind::SignedRem) {
        // Phase 1 advances in fours, ending at k <= 28. Any larger alignment bit
        // needed another phase-2 shift, whose old divisor was strictly below n.
        // Phase 3 cannot obtain k > 28 by shifting an existing bit down.
        if phase == 1 {
            c.line("k_low", "bv32", "and %k, 3:bv32");
            c.require("groups_of_four", "eq %k_low, 0:bv32");
        } else {
            c.line("k_small", "bv1", "ule %k, 28:bv32");
            c.line("previous", "bv32", "lshr %r1, 1:bv32");
            c.line("previous_smaller", "bv1", "ult %previous, %n");
            c.require("alignment", "or %k_small, %previous_smaller");
        }
    }
    if phase < 3 {
        if full {
            c.require("dividend", "eq %r0, %n");
            c.require("at_least", "ule %d, %n");
            let limit = if phase == 1 {
                "0x10000000:bv32"
            } else {
                "0x80000000:bv32"
            };
            c.require("limit", &format!("eq %r4, {limit}"));
            if !matches!(kind, Kind::SignedRem) {
                c.require("no_bits", "eq %r2, 0:bv32");
            }
        }
    } else if style == Style::Multiplicative {
        c.line("k1", "bv32", "add %k, 1:bv32");
        c.line("unit", "bv32", "shl 1:bv32, %k1");
        c.line("mask", "bv32", "sub %unit, 1:bv32");
        c.line("bits_low", "bv32", "and %r2, %mask");
        c.require("aligned_bits", "eq %bits_low, 0:bv32");
        c.line("high", "bv32", "lshr %r0, %k1");
        c.require("below", "ult %high, %d");
        for (wide, narrow) in [("wq", "r2"), ("wd", "d"), ("wr", "r0"), ("wn", "n")] {
            c.line(wide, "bv64", &format!("zext[bv64] %{narrow}"));
        }
        c.line("product", "bv64", "mul %wq, %wd");
        c.line("sum", "bv64", "add %product, %wr");
        c.require("euclid", "eq %sum, %wn");
    } else {
        c.line("k1", "bv32", "add %k, 1:bv32");
        c.line("t", "bv32", "lshr %n, %k1");
        if !matches!(kind, Kind::SignedRem) {
            c.line("tq", "bv32", "udiv %t, %d");
        }
        c.line("tr", "bv32", "urem %t, %d");
        c.line("unit", "bv32", "shl 1:bv32, %k1");
        c.line("mask", "bv32", "sub %unit, 1:bv32");
        c.line("low", "bv32", "and %n, %mask");
        c.line("high", "bv32", "shl %tr, %k1");
        c.line("partial", "bv32", "or %high, %low");
        c.require("remainder", "eq %r0, %partial");
        if !matches!(kind, Kind::SignedRem) {
            c.line("bits", "bv32", "shl %tq, %k1");
            c.require("quotient", "eq %r2, %bits");
        }
    }
    c.finish()
}

/// The real ROM's annotations for the loops headed where the guest PC becomes each of
/// `heads`: the invariants above, a measure ordering the phases (then `not r3`, which
/// falls as the bit rises in phases 1 and 2, or `r3`, which falls in phase 3), and one
/// split case per bit position of `r3`.
pub(super) fn real_division(
    kind: Kind,
    binary: &Function,
    heads: [u64; 3],
    style: Style,
    full: bool,
) -> Result<Vec<LoopAnnotation>, String> {
    if style == Style::Multiplicative && matches!(kind, Kind::SignedRem) {
        return Err(
            "the multiplicative invariant needs a quotient register, which __modsi3 does not keep"
                .into(),
        );
    }
    let register = |r: u16| CutValue::Register(RegId(r));
    let args = vec![
        CutValue::Entry(R0),
        CutValue::Entry(R1),
        CutValue::Entry(SP),
        register(0),
        register(1),
        register(2),
        register(3),
        register(4),
        register(12),
        CutValue::Register(SP),
    ];
    let mut out = Vec::new();
    for (phase, pc) in (1u8..).zip(heads) {
        let header =
            block_at_pc(binary, pc).ok_or_else(|| format!("no unique loop head at {pc:#x}"))?;
        let (tag, value) = match phase {
            1 => ("2:bv2", "not %r3"),
            2 => ("1:bv2", "not %r3"),
            _ => ("0:bv2", "or %r3, 0:bv32"),
        };
        let measure = format!(
            "fn @phase(%r3: bv32) -> bv34 {{\n  entry:\n    %v: bv32 = {value}\n    %m: bv34 = concat {tag}, %v\n    ret %m\n}}"
        );
        out.push(LoopAnnotation {
            header,
            invariant: Predicate {
                function: text::parse(&real_relation(kind, phase, style, full))?,
                args: args.clone(),
            },
            extra: Vec::new(),
            variant: Some(Measure {
                function: text::parse(&measure)?,
                args: vec![register(3)],
                signed: false,
            }),
            split: Some(Split {
                value: register(3),
                cases: (0..32).map(|k| 1u64 << k).collect(),
            }),
        });
    }
    Ok(out)
}
