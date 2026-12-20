//! Versioned semantic encoding, deliberately independent of serde and Display.
use super::*;
use arch_common::sha256::Sha256;
use ir_core::{ast::*, provenance::Site};

pub(super) struct Encoder(Sha256);
impl Encoder {
    pub fn new(domain: &[u8]) -> Self {
        let mut e = Self(Sha256::new());
        e.0.update(b"custom-ir-receipts-v3\0");
        e.u32(wire::ENCODING);
        e.bytes(domain);
        e
    }
    pub fn finish<K>(self) -> Key<K> {
        Key(self.0.finish(), PhantomData)
    }
    pub fn tag(&mut self, v: u8) {
        self.0.update(&[v])
    }
    pub fn u16(&mut self, v: u16) {
        self.0.update(&v.to_le_bytes())
    }
    pub fn u32(&mut self, v: u32) {
        self.0.update(&v.to_le_bytes())
    }
    pub fn u64(&mut self, v: u64) {
        self.0.update(&v.to_le_bytes())
    }
    pub fn len(&mut self, n: usize) {
        self.u64(n as u64)
    }
    pub fn bytes(&mut self, v: &[u8]) {
        self.len(v.len());
        self.0.update(v)
    }
    pub fn key<K>(&mut self, v: Key<K>) {
        self.0.update(v.bytes())
    }
    pub fn seq<T>(&mut self, values: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.len(values.len());
        for x in values {
            f(self, x)
        }
    }
    pub fn option<T>(&mut self, v: Option<T>, f: impl FnOnce(&mut Self, T)) {
        self.tag(v.is_some() as u8);
        if let Some(x) = v {
            f(self, x)
        }
    }
    pub fn address(&mut self, a: Address) {
        self.u32(a.context.0);
        self.u64(a.pc)
    }
    pub fn site(&mut self, s: Site) {
        match s {
            Site::Term(b) => {
                self.tag(0);
                self.u32(b.0)
            }
            Site::Inst(b, i) => {
                self.tag(1);
                self.u32(b.0);
                self.len(i)
            }
        }
    }
    pub fn regs(&mut self, rs: &[RegId]) {
        self.seq(rs, |e, r| e.u16(r.0))
    }
    pub fn widths(&mut self, ws: &[Width]) {
        self.seq(ws, |e, w| e.u16(w.bits()))
    }
    pub fn endian(&mut self, v: Endian) {
        self.tag(match v {
            Endian::Little => 0,
            Endian::Big => 1,
        })
    }
    pub(super) fn bits(&mut self, b: &Bits) {
        self.u16(b.width().bits());
        self.bytes(&b.to_le_bytes())
    }
    fn operand(&mut self, v: &Operand) {
        match v {
            Operand::Imm(b) => {
                self.tag(0);
                self.bits(b)
            }
            Operand::Value(id) => {
                self.tag(1);
                self.u32(id.0)
            }
        }
    }
    fn bindings(&mut self, b: &[Binding]) {
        self.seq(b, |e, x| {
            e.u32(x.id.0);
            e.u16(x.width.bits())
        })
    }
    fn edge(&mut self, v: &Edge) {
        self.u32(v.block.0);
        self.seq(&v.args, Self::operand)
    }
    fn trap(&mut self, t: TrapReason) {
        match t {
            TrapReason::Unimplemented => self.tag(0),
            TrapReason::FpSubnormal => self.tag(1),
            TrapReason::FpRoundingMode => self.tag(2),
            TrapReason::FpControlState => self.tag(3),
            TrapReason::Arch(n) => {
                self.tag(4);
                self.u32(n)
            }
        }
    }
    fn op(&mut self, op: &Op) {
        if let Op::Const(b) = op {
            self.tag(0);
            self.bits(b);
            return;
        }
        match *op {
            Op::Const(_) => unreachable!(),
            Op::Unary(v) => {
                self.tag(1);
                self.bytes(v.name().as_bytes())
            }
            Op::Binary(v) => {
                self.tag(2);
                self.bytes(v.name().as_bytes())
            }
            Op::Adc => self.tag(3),
            Op::Sbb => self.tag(4),
            Op::Select => self.tag(5),
            Op::Extract { lo, width } => {
                self.tag(6);
                self.u16(lo);
                self.u16(width.bits())
            }
            Op::Concat => self.tag(7),
            Op::ZExt(w) => {
                self.tag(8);
                self.u16(w.bits())
            }
            Op::SExt(w) => {
                self.tag(9);
                self.u16(w.bits())
            }
            Op::Trunc(w) => {
                self.tag(10);
                self.u16(w.bits())
            }
            Op::LaneMap { lane, op } => {
                self.tag(11);
                self.u16(lane.bits());
                self.bytes(op.name().as_bytes())
            }
            Op::ByteSelect => self.tag(12),
            Op::Fp(fp) => {
                self.tag(13);
                self.u16(fp.format.width().bits());
                let p = fp.policy;
                self.tag(p.daz as u8);
                self.tag(p.ftz as u8);
                self.tag(p.trap_subnormal as u8);
                self.tag(match p.nan {
                    NanPolicy::First => 0,
                    NanPolicy::FirstNegative => 1,
                    NanPolicy::Canonical => 2,
                });
                self.tag(match p.tininess {
                    Tininess::Before => 0,
                    Tininess::After => 1,
                });
                match fp.kind {
                    FpKind::Add => self.tag(0),
                    FpKind::Sub => self.tag(1),
                    FpKind::Mul => self.tag(2),
                    FpKind::Div => self.tag(3),
                    FpKind::Sqrt => self.tag(4),
                    FpKind::Fma => self.tag(5),
                    FpKind::Eq => self.tag(6),
                    FpKind::Lt => self.tag(7),
                    FpKind::Le => self.tag(8),
                    FpKind::Unordered => self.tag(9),
                    FpKind::ToInt { width, signed } | FpKind::FromInt { width, signed } => {
                        self.tag(if matches!(fp.kind, FpKind::ToInt { .. }) {
                            10
                        } else {
                            11
                        });
                        self.u16(width.bits());
                        self.tag(signed as u8)
                    }
                    FpKind::Convert(fmt) => {
                        self.tag(12);
                        self.u16(fmt.width().bits())
                    }
                }
            }
            Op::ReadReg(r, w) | Op::WriteReg(r, w) => {
                self.tag(if matches!(op, Op::ReadReg(..)) {
                    14
                } else {
                    15
                });
                self.u16(r.0);
                self.u16(w.bits())
            }
            Op::ReadMem(a) | Op::WriteMem(a) => {
                self.tag(if matches!(op, Op::ReadMem(_)) { 16 } else { 17 });
                self.u16(a.width.bits());
                self.endian(a.endian);
                self.u16(a.align)
            }
            Op::ReadInput(n, w) => {
                self.tag(18);
                self.u32(n);
                self.u16(w.bits())
            }
            Op::Observe(observer) => {
                self.tag(25);
                let (kind, operand) = match observer {
                    ObservationOp::RequireConcrete(w) => (0, w.bits()),
                    ObservationOp::RequireValid(s) => (1, s.index()),
                    ObservationOp::Invalidate(s) => (2, s.index()),
                    ObservationOp::WriteStatus(s) => (3, s.index()),
                };
                self.tag(kind);
                self.u16(operand);
            }
            Op::Havoc(w) => {
                self.tag(19);
                self.u16(w.bits())
            }
            Op::Trap(t) => {
                self.tag(20);
                self.trap(t)
            }
            Op::Barrier(BarrierReason::Fence) => self.tag(21),
            Op::Barrier(BarrierReason::Arch(n)) => {
                self.tag(22);
                self.u32(n)
            }
            Op::DeviceRead(n, w) | Op::DeviceWrite(n, w) => {
                self.tag(if matches!(op, Op::DeviceRead(..)) {
                    23
                } else {
                    24
                });
                self.u32(n);
                self.u16(w.bits())
            }
        }
    }
    pub fn ir(&mut self, f: &Function) {
        self.bindings(&f.params);
        self.widths(&f.returns);
        self.seq(&f.blocks, |e, b| {
            e.bindings(&b.params);
            e.seq(&b.insts, |e, i| {
                e.bindings(&i.results);
                e.op(&i.op);
                e.seq(&i.args, Self::operand)
            });
            match &b.term {
                Term::Jump(edge) => {
                    e.tag(0);
                    e.edge(edge)
                }
                Term::BranchIf { cond, yes, no } => {
                    e.tag(1);
                    e.operand(cond);
                    e.edge(yes);
                    e.edge(no)
                }
                Term::IndirectJump { context, target } => {
                    e.tag(2);
                    e.operand(context);
                    e.operand(target)
                }
                Term::Call {
                    context,
                    target,
                    continuation,
                } => {
                    e.tag(3);
                    e.operand(context);
                    e.operand(target);
                    e.edge(continuation)
                }
                Term::Return(xs) => {
                    e.tag(4);
                    e.seq(xs, Self::operand)
                }
                Term::TrapExit(t) => {
                    e.tag(5);
                    e.trap(*t)
                }
            }
        });
    }
    fn base(&mut self, b: Base) {
        match b {
            Base::Absolute(a) => {
                self.tag(0);
                self.u64(a)
            }
            Base::EntryReg(r) => {
                self.tag(1);
                self.u16(r.0)
            }
            Base::EntrySp => self.tag(2),
        }
    }
    pub fn span(&mut self, b: &ByteSpan) {
        self.base(b.base);
        self.u64(b.displacement as u64);
        self.u64(b.len.get())
    }
    fn predicate(&mut self, p: &Predicate) {
        self.ir(p.body().function());
        self.seq(p.arguments(), |e, a| match a {
            ValueSource::Register { when, reg } => {
                e.tag(0);
                e.tag((*when == Moment::Exit) as u8);
                e.u16(reg.0)
            }
            ValueSource::Bytes {
                when,
                range,
                endian,
            } => {
                e.tag(1);
                e.tag((*when == Moment::Exit) as u8);
                e.span(range);
                e.endian(*endian)
            }
            ValueSource::Parameter(i) => {
                e.tag(2);
                e.u32(*i)
            }
            ValueSource::Constant(v) => {
                e.tag(3);
                e.bits(v)
            }
        })
    }
    pub fn precondition(&mut self, p: &Precondition) {
        self.seq(&p.conjuncts, |e, r| match r {
            Requirement::Predicate(p) => {
                e.tag(0);
                e.predicate(p)
            }
            Requirement::Mapped { range, write } => {
                e.tag(1);
                e.span(range);
                e.tag(*write as u8)
            }
            Requirement::Aligned { base, alignment } => {
                e.tag(2);
                e.base(*base);
                e.u64(alignment.get())
            }
            Requirement::NonWrapping(b) => {
                e.tag(3);
                e.span(b)
            }
            Requirement::Disjoint(a, b) => {
                e.tag(4);
                e.span(a);
                e.span(b)
            }
            Requirement::StackCongruent => e.tag(5),
            Requirement::ValidReturnToken => e.tag(6),
            Requirement::Immutable { range, content } => {
                e.tag(7);
                e.span(range);
                e.key(*content)
            }
        })
    }
    fn bound(&mut self, b: &ByteFootprint) {
        match b {
            ByteFootprint::Empty => self.tag(0),
            ByteFootprint::Bounded(spans) => {
                self.tag(1);
                self.seq(spans, Self::span)
            }
            ByteFootprint::All => self.tag(2),
        }
    }
    fn effects(&mut self, x: &Effects) {
        self.bound(&x.reads);
        match &x.writes {
            WriteEffect::Preserve => self.tag(0),
            WriteEffect::MayWrite(b) => {
                self.tag(1);
                self.bound(b)
            }
        }
        self.len(x.registers.entries.len());
        for (id, r) in &x.registers.entries {
            self.u16(id.0);
            self.tag(match r {
                RegisterEffect::Preserve => 0,
                RegisterEffect::Defined => 1,
                RegisterEffect::Unknown => 2,
            })
        }
        self.tag((x.escape == EscapeEffect::MayCapture) as u8);
        self.tag((x.lifetime == LifetimeEffect::MayRetire) as u8);
        match &x.control {
            ControlEffect::Open => self.tag(0),
            ControlEffect::Closed(a) => {
                self.tag(1);
                self.seq(a, |e, a| e.address(*a))
            }
        }
    }
    fn exits(&mut self, x: &ExitContract) {
        match wire::Boundary::from(x.boundary) {
            wire::Boundary::IrReturn => self.tag(0),
            wire::Boundary::StackSlot {
                sp,
                offset,
                width,
                endian,
                context,
                adjust,
            } => {
                self.tag(1);
                self.u16(sp.0);
                self.u64(offset as u64);
                self.u16(width.bits());
                self.endian(endian);
                self.u32(context);
                self.u16(adjust)
            }
            wire::Boundary::Link { reg, context } => {
                self.tag(2);
                self.u16(reg.0);
                self.u32(context)
            }
            wire::Boundary::Interwork { reg } => {
                self.tag(3);
                self.u16(reg.0)
            }
        }
        self.tag((x.termination == Termination::Total) as u8);
        self.len(x.finite.len());
        for k in &x.finite {
            self.tag(match k {
                FiniteExit::Return => 0,
                FiniteExit::Fault => 1,
                FiniteExit::Trap => 2,
                FiniteExit::Indirect => 3,
            })
        }
    }
    pub fn executable(&mut self, x: &Executable) {
        self.ir(x.model.function());
        self.effects(&x.effects);
        self.exits(&x.exits)
    }
    pub fn relation(&mut self, x: &NormalReturns) {
        self.predicate(&x.predicate);
        self.effects(&x.effects);
        self.exits(&x.exits)
    }
    pub fn frame(&mut self, x: &ByteFrame) {
        self.effects(&x.effects);
        self.exits(&x.exits)
    }
    fn coupling(&mut self, c: Coupling) {
        match c {
            Coupling::Independent => self.tag(0),
            Coupling::SharedChannel(id) => {
                self.tag(1);
                self.u32(id.0)
            }
        }
    }
    pub fn axiom(&mut self, x: &Axiom) {
        match x {
            Axiom::Pure(p) => {
                self.tag(0);
                self.key(p.id.0);
                self.widths(&p.arguments);
                self.widths(&p.results)
            }
            Axiom::Entropy(p) => {
                self.tag(1);
                self.key(p.id.0);
                self.u16(p.width.bits());
                self.coupling(p.coupling);
                self.tag((p.status == EntropyStatus::SuccessAndValue) as u8)
            }
            Axiom::External(p) => {
                self.tag(2);
                self.key(p.id.0);
                self.regs(&p.arguments);
                self.effects(&p.effects);
                self.exits(&p.exits);
                self.coupling(p.coupling)
            }
            Axiom::ConditionalDispatch(p) => {
                self.tag(3);
                self.key(p.id.0);
                self.address(p.site);
                self.seq(&p.targets, |e, &a| e.address(a))
            }
        }
    }
}

pub fn ir_key(f: &Function) -> Key<IrTag> {
    let mut e = Encoder::new(b"ir");
    e.ir(f);
    e.finish()
}
