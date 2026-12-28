use super::status::StatusRegisterModel;
use super::{
    cfg::{Cfg, index},
    facts::{Def, Values, entry_read, reaching},
};
use crate::dossier::Input;
use arch_common::PointerDisplacement;
use ir_analysis::frame::FrameContract;
use ir_core::{ast::*, provenance::Address};

const LT: u8 = 1;
const EQ: u8 = 2;
const GT: u8 = 4;
const UNORD: u8 = 8;
const ALL: u8 = LT | EQ | GT;
const FP_ALL: u8 = LT | EQ | GT | UNORD;

/// Exact IEEE-754 floating-point predicate over `{LT, EQ, GT, UNORD}`,
/// preserving NaN semantics verbatim (never collapsing ordered and unordered).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct FpPredicate<'a> {
    pub lhs: &'a Operand,
    pub rhs: &'a Operand,
    pub format: FpFormat,
    pub mask: u8,
}

impl FpPredicate<'_> {
    pub fn operator(self) -> Option<&'static str> {
        let suffix = match self.mask {
            m if m == LT => "lt",
            m if m == EQ => "eq",
            m if m == GT => "gt",
            m if m == (LT | EQ) => "le",
            m if m == (GT | EQ) => "ge",
            m if m == (LT | GT) => "ne_ordered",
            m if m == UNORD => "unordered",
            m if m == (LT | EQ | GT) => "ordered",
            m if m == (LT | UNORD) => "lt_or_unordered",
            m if m == (EQ | UNORD) => "eq_or_unordered",
            m if m == (GT | UNORD) => "gt_or_unordered",
            m if m == (LT | EQ | UNORD) => "le_or_unordered",
            m if m == (GT | EQ | UNORD) => "ge_or_unordered",
            m if m == (LT | GT | UNORD) => "ne",
            _ => return None,
        };
        // Static strings without allocation.
        match (self.format, suffix) {
            (FpFormat::F32, "lt") => Some("f32.lt"),
            (FpFormat::F32, "eq") => Some("f32.eq"),
            (FpFormat::F32, "gt") => Some("f32.gt"),
            (FpFormat::F32, "le") => Some("f32.le"),
            (FpFormat::F32, "ge") => Some("f32.ge"),
            (FpFormat::F32, "ne_ordered") => Some("f32.ne_ordered"),
            (FpFormat::F32, "unordered") => Some("f32.unordered"),
            (FpFormat::F32, "ordered") => Some("f32.ordered"),
            (FpFormat::F32, "lt_or_unordered") => Some("f32.lt_or_unordered"),
            (FpFormat::F32, "eq_or_unordered") => Some("f32.eq_or_unordered"),
            (FpFormat::F32, "gt_or_unordered") => Some("f32.gt_or_unordered"),
            (FpFormat::F32, "le_or_unordered") => Some("f32.le_or_unordered"),
            (FpFormat::F32, "ge_or_unordered") => Some("f32.ge_or_unordered"),
            (FpFormat::F32, "ne") => Some("f32.ne"),
            (FpFormat::F64, "lt") => Some("f64.lt"),
            (FpFormat::F64, "eq") => Some("f64.eq"),
            (FpFormat::F64, "gt") => Some("f64.gt"),
            (FpFormat::F64, "le") => Some("f64.le"),
            (FpFormat::F64, "ge") => Some("f64.ge"),
            (FpFormat::F64, "ne_ordered") => Some("f64.ne_ordered"),
            (FpFormat::F64, "unordered") => Some("f64.unordered"),
            (FpFormat::F64, "ordered") => Some("f64.ordered"),
            (FpFormat::F64, "lt_or_unordered") => Some("f64.lt_or_unordered"),
            (FpFormat::F64, "eq_or_unordered") => Some("f64.eq_or_unordered"),
            (FpFormat::F64, "gt_or_unordered") => Some("f64.gt_or_unordered"),
            (FpFormat::F64, "le_or_unordered") => Some("f64.le_or_unordered"),
            (FpFormat::F64, "ge_or_unordered") => Some("f64.ge_or_unordered"),
            (FpFormat::F64, "ne") => Some("f64.ne"),
            _ => None,
        }
    }

    pub fn negate(mut self) -> Self {
        self.mask ^= FP_ALL;
        self
    }

    fn combine(mut self, other: Self, op: Binary) -> Option<Self> {
        if self.format != other.format {
            return None;
        }
        let mask = if self.lhs == other.lhs && self.rhs == other.rhs {
            other.mask
        } else if self.rhs == other.lhs && self.lhs == other.rhs {
            ((other.mask & LT) << 2) | (other.mask & EQ) | ((other.mask & GT) >> 2) | (other.mask & UNORD)
        } else {
            return None;
        };
        self.mask = match op {
            Binary::And => self.mask & mask,
            Binary::Or => self.mask | mask,
            Binary::Xor => self.mask ^ mask,
            Binary::Add | Binary::Sub | Binary::Mul | Binary::UDiv | Binary::SDiv
            | Binary::URem | Binary::SRem | Binary::Shl | Binary::LShr | Binary::AShr
            | Binary::Rol | Binary::Ror | Binary::Eq | Binary::Ne | Binary::ULt
            | Binary::ULe | Binary::SLt | Binary::SLe => return None,
        };
        Some(self)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    Either,
    Signed,
    Unsigned,
}

#[derive(Clone, Copy)]
pub(super) struct Predicate<'a> {
    pub lhs: &'a Operand,
    pub rhs: &'a Operand,
    order: Order,
    accepts: u8,
    pub test: bool,
}

impl Predicate<'_> {
    pub fn operator(self) -> Option<&'static str> {
        match self.accepts {
            EQ => Some("=="),
            5 => Some("!="),
            LT => Some("<"),
            3 => Some("<="),
            GT => Some(">"),
            6 => Some(">="),
            _ => None,
        }
    }

    pub fn signed(self) -> bool {
        self.order == Order::Signed
    }
    pub fn equality(self) -> Option<bool> {
        (!self.test).then_some(match self.accepts {
            EQ => true,
            5 => false,
            _ => return None,
        })
    }

    fn negate(mut self) -> Self {
        self.accepts ^= ALL;
        self
    }

    fn combine(mut self, other: Self, op: Binary) -> Option<Self> {
        if self.test || other.test {
            return None;
        }
        let mask = if self.lhs == other.lhs && self.rhs == other.rhs {
            other.accepts
        } else if self.rhs == other.lhs && self.lhs == other.rhs {
            ((other.accepts & LT) << 2) | (other.accepts & EQ) | ((other.accepts & GT) >> 2)
        } else {
            return None;
        };
        self.order = match (self.order, other.order) {
            (Order::Either, o) | (o, Order::Either) => o,
            (a, b) if a == b => a,
            _ => return None,
        };
        self.accepts = if op == Binary::And {
            self.accepts & mask
        } else if op == Binary::Or {
            self.accepts | mask
        } else if op == Binary::Xor {
            self.accepts ^ mask
        } else {
            return None;
        };
        Some(self)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Guard<'a> {
    Alignment {
        ptr: &'a Operand,
        bytes: u64,
        proved: bool,
    },
    ControlState {
        capture: &'a Operand, origin: &'a Operand, model: StatusRegisterModel,
        mask: u64, expected: u64, proved: bool,
    },
    Fault { cond: &'a Operand, trap_on_true: bool },
}

impl Guard<'_> {
    pub fn proved(self) -> bool {
        matches!(self, Self::Alignment { proved: true, .. } | Self::ControlState { proved: true, .. })
    }
}

pub(super) struct Match<'a, 'f> {
    pub values: &'f Values<'a>,
    pub body: &'a Function,
    pub cfg: &'f Cfg,
    pub input: &'f Input<'f>,
    pub entry: Address,
    pub adrift: Option<&'f [bool]>,
}

impl<'a> Match<'a, '_> {
    pub fn predicate(&self, cond: &'a Operand) -> Option<Predicate<'a>> {
        let p = self.recognize(cond, 12)?;
        p.operator()?;
        Some(p)
    }

    pub fn fp_predicate(&self, cond: &'a Operand) -> Option<FpPredicate<'a>> {
        let p = self.recognize_fp(cond, 12)?;
        p.operator()?;
        Some(p)
    }

    fn recognize_fp(&self, arg: &'a Operand, budget: u8) -> Option<FpPredicate<'a>> {
        let budget = budget.checked_sub(1)?;
        let def = self.values.def(arg)?;
        if self.values.width(arg) != Width::B1 {
            return None;
        }
        let inst = def.inst;
        if def.lane == 0 {
            if let Op::Fp(fp) = inst.op {
                // Only fold pure IEEE-754 comparisons; DAZ/FTZ or non-default
                // NaN policies change relational outcomes (e.g. -subnormal vs +0).
                if fp.policy != FpPolicy::default() {
                    return None;
                }
                let mask = match fp.kind {
                    FpKind::Unordered => UNORD,
                    FpKind::Lt => LT,
                    FpKind::Eq => EQ,
                    FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Sqrt
                    | FpKind::Fma | FpKind::Le | FpKind::ToInt { .. } | FpKind::FromInt { .. }
                    | FpKind::Convert(_) => return None,
                };
                if inst.args.len() >= 2 && matches!(fp.format, FpFormat::F32 | FpFormat::F64) {
                    return Some(FpPredicate {
                        lhs: &inst.args[0],
                        rhs: &inst.args[1],
                        format: fp.format,
                        mask,
                    });
                }
            }
            return match (&inst.op, inst.args.as_slice()) {
                (Op::ReadReg(reg, width), []) => self.recognize_fp(
                    reaching(self.input, self.body, self.cfg, def.site, *reg, *width)?,
                    budget,
                ),
                (Op::Unary(Unary::Not), [inner]) => self.recognize_fp(inner, budget).map(FpPredicate::negate),
                (Op::Binary(op @ (Binary::And | Binary::Or | Binary::Xor)), [a, b]) => {
                    self.recognize_fp(a, budget)?.combine(self.recognize_fp(b, budget)?, *op)
                }
                _ => None,
            };
        }
        None
    }

    fn recognize(&self, arg: &'a Operand, budget: u8) -> Option<Predicate<'a>> {
        let budget = budget.checked_sub(1)?;
        let def = self.values.def(arg)?;
        if self.values.width(arg) != Width::B1 {
            return None;
        }
        if let Some((lhs, rhs, inverted)) = self.subtraction(def.inst)
            && def.lane == 1
        {
            let p = Predicate {
                lhs,
                rhs,
                order: Order::Unsigned,
                accepts: LT,
                test: false,
            };
            return Some(if inverted { p.negate() } else { p });
        }
        if def.lane != 0 {
            return None;
        }
        let inst = def.inst;
        match (&inst.op, inst.args.as_slice()) {
            (Op::ReadReg(reg, width), []) => self.recognize(
                reaching(self.input, self.body, self.cfg, def.site, *reg, *width)?,
                budget,
            ),
            (Op::Unary(Unary::Not), [arg]) => self.recognize(arg, budget).map(Predicate::negate),
            (Op::Binary(op), [a, b]) => {
                if matches!(op, Binary::Xor | Binary::Eq | Binary::Ne)
                    && let Some(p) = self.signed_flags(a, b).or_else(|| self.signed_flags(b, a))
                {
                    return Some(if *op == Binary::Eq { p.negate() } else { p });
                }
                if matches!(op, Binary::Eq | Binary::Ne) {
                    let mut p = self.zero(a, b).unwrap_or(Predicate {
                        lhs: a,
                        rhs: b,
                        accepts: EQ,
                        order: Order::Either,
                        test: false,
                    });
                    if *op == Binary::Ne {
                        p = p.negate();
                    }
                    return Some(p);
                }
                let (order, accepts) = match op {
                    Binary::ULt => (Order::Unsigned, LT),
                    Binary::ULe => (Order::Unsigned, LT | EQ),
                    Binary::SLt => (Order::Signed, LT),
                    Binary::SLe => (Order::Signed, LT | EQ),
                    Binary::And | Binary::Or | Binary::Xor => {
                        // A recovered (context, PC) lane can have an already
                        // discharged context test. Only a true bv1 is neutral.
                        if *op == Binary::And {
                            for (test, other) in [(a, b), (b, a)] {
                                if self.values.small(test) == Some(1) {
                                    return self.recognize(other, budget);
                                }
                            }
                        }
                        return self
                            .recognize(a, budget)?
                            .combine(self.recognize(b, budget)?, *op);
                    }
                    Binary::Add
                    | Binary::Sub
                    | Binary::Mul
                    | Binary::UDiv
                    | Binary::SDiv
                    | Binary::URem
                    | Binary::SRem
                    | Binary::Shl
                    | Binary::LShr
                    | Binary::AShr
                    | Binary::Rol
                    | Binary::Ror
                    | Binary::Eq
                    | Binary::Ne => return None,
                };
                Some(Predicate {
                    lhs: a,
                    rhs: b,
                    order,
                    accepts,
                    test: false,
                })
            }
            _ => None,
        }
    }

    /// x86 SBB(a,b,0) gives borrow; the ARM form ADC(a,~b,1) gives no-borrow.
    /// Both produce the identical modular difference and signed overflow.
    fn subtraction(&self, inst: &'a Inst) -> Option<(&'a Operand, &'a Operand, bool)> {
        let [a, b, carry] = inst.args.as_slice() else {
            return None;
        };
        if inst.op == Op::Sbb && self.values.small(carry) == Some(0) {
            Some((a, b, false))
        } else if inst.op == Op::Adc && self.values.small(carry) == Some(1) {
            let def = self.values.def(b)?;
            (def.inst.op == Op::Unary(Unary::Not) && def.lane == 0)
                .then(|| (a, &def.inst.args[0], true))
        } else {
            None
        }
    }

    fn flag_source(&self, arg: &'a Operand) -> Option<Def<'a>> {
        let mut def = self.values.def(arg)?;
        for _ in 0..8 {
            let Op::ReadReg(reg, width) = def.inst.op else {
                return Some(def);
            };
            def = self.values.def(reaching(
                self.input, self.body, self.cfg, def.site, reg, width,
            )?)?;
        }
        None
    }

    fn signed_flags(&self, sign: &'a Operand, overflow: &'a Operand) -> Option<Predicate<'a>> {
        let sign = self.flag_source(sign)?;
        let overflow = self.flag_source(overflow)?;
        let Op::Extract {
            lo,
            width: Width::B1,
        } = sign.inst.op
        else {
            return None;
        };
        let diff = self.values.def(&sign.inst.args[0])?;
        if diff.lane != 0
            || overflow.lane != 2
            || !std::ptr::eq(diff.inst, overflow.inst)
            || lo != diff.inst.results[0].width.bits() - 1
        {
            return None;
        }
        let (lhs, rhs, _) = self.subtraction(diff.inst)?;
        Some(Predicate {
            lhs,
            rhs,
            order: Order::Signed,
            accepts: LT,
            test: false,
        })
    }

    fn zero(&self, a: &'a Operand, b: &'a Operand) -> Option<Predicate<'a>> {
        let Def { inst, lane: 0, .. } = self.values.def(self.values.zero_side(a, b)?)? else {
            return None;
        };
        let (lhs, rhs, test) = match (&inst.op, inst.args.as_slice()) {
            (Op::Binary(Binary::Sub), [a, b]) => (a, b, false),
            // Keep the masked SSA value as the predicate root. A single
            // use still folds, but a shared mask is now computed only once.
            (Op::Binary(Binary::And), _) => return None,
            _ => {
                let (a, b, _) = self.subtraction(inst)?;
                (a, b, false)
            }
        };
        Some(Predicate {
            lhs,
            rhs,
            order: Order::Either,
            accepts: EQ,
            test,
        })
    }

    pub fn guard(&self, n: usize) -> Option<(Guard<'a>, &'a Edge, &'a Edge, Option<usize>)> {
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term else {
            return None;
        };
        let mut fallback = None;
        for (trap, go, trap_on_true) in [(yes, no, true), (no, yes, false)] {
            let t = index(trap.block);
            let block = &self.body.blocks[t];
            if t == 0
                || t == n
                || trap.block == go.block
                || self.cfg.pred[t].as_slice() != [n]
                || !trap.args.is_empty()
                || !block.params.is_empty()
            {
                continue;
            }
            let (reason, trap_inst, resumes) = match &block.term {
                Term::TrapExit(reason) => {
                    let (flushes, trap) = match block.insts.split_last() {
                        Some((Inst { op: Op::Trap(r), .. }, flushes)) if r == reason =>
                            (flushes, Some(block.insts.len() - 1)),
                        _ => (block.insts.as_slice(), None),
                    };
                    // A callback-free guard has no inline body in which to
                    // show the fault's explicit architectural commits.
                    if trap.is_none() && !flushes.is_empty() { continue; }
                    // A trap snapshot can compute the word it commits (e.g.
                    // Cause.E). Never move a read, FP operation or callback.
                    if !flushes.iter().all(|i| matches!(i.op, Op::WriteReg(..)) || i.op.is_total_pure()) { continue; }
                    (*reason, trap, false)
                }
                Term::Jump(e) if e == go => {
                    let [Inst { op: Op::Trap(reason), .. }] = block.insts.as_slice() else { continue; };
                    (*reason, Some(0), true)
                }
                Term::Jump(_) | Term::BranchIf { .. } | Term::IndirectJump { .. } | Term::Call { .. } | Term::Return(_) => continue,
            };
            if let Some(guard) = self.special_guard(cond, trap_on_true, reason, go.block) {
                if resumes && matches!(guard, Guard::Alignment { proved: true, .. }) { continue; }
                return Some((guard, trap, go, trap_inst));
            }
            fallback.get_or_insert((Guard::Fault { cond, trap_on_true }, trap, go, trap_inst));
        }
        fallback
    }

    fn special_guard(&self, cond: &'a Operand, trap_on_true: bool, reason: TrapReason, success: BlockId) -> Option<Guard<'a>> {
        let (lhs, rhs, equal_on_trap) = self.guard_comparison(cond, trap_on_true)?;
        if equal_on_trap { return None; }
        if matches!(reason, TrapReason::FpControlState | TrapReason::FpRoundingMode | TrapReason::Arch(_))
            && let Some(control) = self.control(lhs, rhs).or_else(|| self.control(rhs, lhs))
        { return Some(control); }
        match reason {
            TrapReason::FpControlState => None,
            TrapReason::Arch(_) => {
                let Def { inst, lane: 0, .. } = self.values.def(self.values.zero_side(lhs, rhs)?)? else {
                    return None;
                };
                let (ptr, bytes) = match (&inst.op, inst.args.as_slice()) {
                    (Op::Extract { lo: 0, width }, [ptr]) => (ptr, 1u64.checked_shl(width.bits().into())?),
                    (Op::Binary(Binary::And), [a, b]) => {
                        let (ptr, mask) = self.values.small(b).map(|k| (a, k))
                            .or_else(|| self.values.small(a).map(|k| (b, k)))?;
                        (ptr, mask.checked_add(1)?)
                    }
                    _ => return None,
                };
                (self.values.width(ptr) == self.input.abi.pointer_width && bytes >= 2 && bytes.is_power_of_two())
                    .then(|| Guard::Alignment { ptr, bytes, proved: self.stack_aligned(ptr, bytes, success) })
            }
            TrapReason::Unimplemented | TrapReason::FpSubnormal | TrapReason::FpRoundingMode => None,
        }
    }

    fn guard_comparison(
        &self,
        mut arg: &'a Operand,
        mut sense: bool,
    ) -> Option<(&'a Operand, &'a Operand, bool)> {
        for _ in 0..8 {
            let def = self.values.def(arg)?;
            if def.lane != 0 {
                return None;
            }
            match (&def.inst.op, def.inst.args.as_slice()) {
                (Op::Unary(Unary::Not), [a]) => {
                    arg = a;
                    sense = !sense;
                }
                (Op::Binary(Binary::Eq), [a, b]) => return Some((a, b, sense)),
                (Op::Binary(Binary::Ne), [a, b]) => return Some((a, b, !sense)),
                _ => return None,
            }
        }
        None
    }

    fn control(&self, masked: &'a Operand, expected: &Operand) -> Option<Guard<'a>> {
        let model = StatusRegisterModel::fp(self.input)?;
        let Def { inst, lane: 0, .. } = self.values.def(masked)? else { return None; };
        let expected = self.values.small(expected)?;
        let (capture, mask, expected) = match (&inst.op, inst.args.as_slice()) {
            (Op::Binary(Binary::And), [a, b]) => {
                let (capture, mask) = self.values.small(b).map(|k| (a, k)).or_else(|| self.values.small(a).map(|k| (b, k)))?;
                (capture, mask, expected)
            }
            (Op::Extract { lo, width }, [arg]) if self.values.width(arg) == Width::B32 => {
                (arg, ((1u64 << width.bits()) - 1) << lo, expected << lo)
            }
            _ => return None,
        };
        if expected & !mask != 0 { return None; }
        let origin = model.control_origin(self.values, capture, mask)?;
        Some(Guard::ControlState { capture, origin, model, mask, expected, proved: false })
    }


    fn stack_aligned(&self, ptr: &'a Operand, bytes: u64, success: BlockId) -> bool {
        let abi = self.input.abi;
        let Some(frame) = self.input.analysis.frames.get(&self.entry) else {
            return false;
        };
        if self.input.frame != FrameContract::AbiPrivateLocals
            || frame.contract() != FrameContract::AbiPrivateLocals
            || frame.stack_pointer() != Some(abi.stack_pointer)
            || frame.stack_pointer_width() != Some(abi.pointer_width)
            || frame.stack_alignment() != Some(abi.stack_alignment)
            || abi.pointer_displacement != PointerDisplacement::Native
        {
            return false;
        }
        self.sp_offset(ptr, 24).or_else(|| {
            if self.adrift.is_some_and(|adrift| adrift[index(success)]) {
                return None;
            }
            frame.slots.values().find(|slot| {
                slot.reads.iter().chain(&slot.writes).any(|site| match *site {
                    ir_core::provenance::Site::Inst(block, i) if block == success =>
                        self.body.blocks[index(block)].insts[i].args.first() == Some(ptr),
                    ir_core::provenance::Site::Inst(..) | ir_core::provenance::Site::Term(_) => false,
                })
            }).map(|slot| slot.offset)
        }).is_some_and(|off| abi.entry_stack_congruence().aligned_at(off, bytes))
    }

    fn sp_offset(&self, arg: &'a Operand, depth: u8) -> Option<i64> {
        let depth = depth.checked_sub(1)?;
        let abi = self.input.abi;
        if self.values.width(arg) != abi.pointer_width {
            return None;
        }
        if let Some((base, off)) = self.values.base_offset(arg) {
            return Some(self.sp_offset(base, depth)?.wrapping_add(off));
        }
        let def = self.values.def(arg)?;
        let Op::ReadReg(reg, width) = def.inst.op else {
            return None;
        };
        if reg != abi.stack_pointer {
            return None;
        }
        if entry_read(self.input, self.body, self.cfg, def.site, reg) {
            return Some(0);
        }
        self.sp_offset(
            reaching(self.input, self.body, self.cfg, def.site, reg, width)?,
            depth,
        )
    }
}
