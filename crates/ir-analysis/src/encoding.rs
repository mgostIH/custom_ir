//! Tagged, length-prefixed semantic IR. Domain/version selection belongs to each consumer.
use arch_common::sha256::Sha256;
use ir_core::{ast::*, provenance::{Address, Site}};

pub(crate) struct Encoder(pub(crate) Sha256);
impl Encoder {
    pub fn domain(name: &[u8]) -> Self {
        let mut e = Self(Sha256::new());
        e.bytes(name);
        e
    }
    pub fn digest(self) -> [u8; 32] { self.0.finish() }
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
}
