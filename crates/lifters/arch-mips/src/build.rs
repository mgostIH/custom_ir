use ir_core::{
    ast::*,
    provenance::{Bundle, Provenance, Site},
};

#[derive(Clone, Copy)]
pub(crate) enum Val {
    Lit(Width, u64),
    Ssa(Binding),
}
pub(crate) fn lit(w: Width, n: u64) -> Val {
    Val::Lit(w, n)
}
impl Val {
    pub(crate) fn width(self) -> Width {
        match self {
            Self::Lit(w, _) => w,
            Self::Ssa(v) => v.width,
        }
    }
    pub(crate) fn operand(self) -> Operand {
        match self {
            Self::Lit(w, n) => Operand::Imm(Bits::from_u64(w, n)),
            Self::Ssa(v) => Operand::Value(v.id),
        }
    }
}
struct Body {
    insts: Vec<Inst>,
    term: Option<Term>,
}
pub(crate) struct Builder {
    next: u32,
    blocks: Vec<Body>,
    here: BlockId,
    pub(crate) loads: arch_common::Loads,
    pub(crate) source: Bundle,
    pub(crate) provenance: Provenance,
    fallthrough: Option<BlockId>,
}
impl Builder {
    pub(crate) fn new(source: Bundle, loads: arch_common::Loads) -> Self {
        let mut b = Self {
            next: 0,
            blocks: vec![],
            here: BlockId(0),
            loads,
            source,
            provenance: Provenance::new(),
            fallthrough: None,
        };
        b.block();
        b
    }
    pub(crate) fn fr1(&self) -> bool {
        self.source[0].address.context == crate::MIPS_FR1
    }
    pub(crate) fn current(&self) -> BlockId {
        self.here
    }
    pub(crate) fn live(&self) -> bool {
        self.blocks[self.here.0 as usize].term.is_none()
    }
    pub(crate) fn block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(Body {
            insts: vec![],
            term: None,
        });
        id
    }
    pub(crate) fn at(&mut self, id: BlockId) {
        self.here = id;
        debug_assert!(self.live());
    }
    fn term(&mut self, term: Term) {
        debug_assert!(self.live());
        self.provenance
            .insert(Site::Term(self.here), self.source.clone());
        self.blocks[self.here.0 as usize].term = Some(term);
    }
    fn edge(block: BlockId) -> Edge {
        Edge {
            block,
            args: vec![],
        }
    }
    pub(crate) fn split(&mut self, v: Val) -> (BlockId, BlockId) {
        let yes = self.block();
        let no = self.block();
        self.term(Term::BranchIf {
            cond: v.operand(),
            yes: Self::edge(yes),
            no: Self::edge(no),
        });
        (yes, no)
    }
    pub(crate) fn jump(&mut self, to: BlockId) {
        self.term(Term::Jump(Self::edge(to)))
    }
    pub(crate) fn sequential_exit(&mut self, next: Val) {
        self.fallthrough = Some(self.here);
        self.exit(next);
    }
    pub(crate) fn exit(&mut self, target: Val) {
        self.set_reg(crate::PC, target);
        self.term(Term::IndirectJump {
            context: lit(Width::B32, self.source[0].address.context.0.into()).operand(),
            target: target.operand(),
        });
    }
    pub(crate) fn trap(&mut self, reason: TrapReason) {
        self.effect(Op::Trap(reason), &[]);
        self.term(Term::TrapExit(reason));
    }
    pub(crate) fn trap_if(&mut self, cond: Val, reason: TrapReason) {
        let (bad, ok) = self.split(cond);
        self.at(bad);
        self.trap(reason);
        self.at(ok);
    }
    pub(crate) fn multi<const N: usize>(
        &mut self,
        op: Op,
        widths: [Width; N],
        args: &[Val],
    ) -> [Val; N] {
        debug_assert!(self.live());
        let out = widths.map(|width| {
            let id = ValueId(self.next);
            self.next += 1;
            Binding { id, width }
        });
        let insts = &mut self.blocks[self.here.0 as usize].insts;
        self.provenance
            .insert(Site::Inst(self.here, insts.len()), self.source.clone());
        insts.push(Inst {
            results: out.to_vec(),
            op,
            args: args.iter().map(|a| a.operand()).collect(),
        });
        out.map(Val::Ssa)
    }
    pub(crate) fn emit(&mut self, op: Op, width: Width, args: &[Val]) -> Val {
        self.multi(op, [width], args)[0]
    }
    pub(crate) fn effect(&mut self, op: Op, args: &[Val]) {
        self.multi(op, [], args);
    }
    pub(crate) fn bin(&mut self, op: Binary, l: Val, r: Val) -> Val {
        self.emit(
            Op::Binary(op),
            if op.is_comparison() {
                Width::B1
            } else {
                l.width()
            },
            &[l, r],
        )
    }
    pub(crate) fn un(&mut self, op: Unary, v: Val) -> Val {
        self.emit(Op::Unary(op), v.width(), &[v])
    }
    pub(crate) fn select(&mut self, cond: Val, yes: Val, no: Val) -> Val {
        self.emit(Op::Select, yes.width(), &[cond, yes, no])
    }
    pub(crate) fn extract(&mut self, v: Val, lo: u16, width: Width) -> Val {
        self.emit(Op::Extract { lo, width }, width, &[v])
    }
    pub(crate) fn cast(&mut self, v: Val, w: Width, signed: bool) -> Val {
        if w == v.width() {
            v
        } else {
            let op = if w < v.width() {
                Op::Trunc(w)
            } else if signed {
                Op::SExt(w)
            } else {
                Op::ZExt(w)
            };
            self.emit(op, w, &[v])
        }
    }
    pub(crate) fn reg(&mut self, id: RegId, width: Width) -> Val {
        self.emit(Op::ReadReg(id, width), width, &[])
    }
    pub(crate) fn set_reg(&mut self, id: RegId, v: Val) {
        self.effect(Op::WriteReg(id, v.width()), &[v]);
    }
    pub(crate) fn gpr(&mut self, r: u32) -> Val {
        if r == 0 {
            lit(Width::B64, 0)
        } else {
            self.reg(RegId(r as u16), Width::B64)
        }
    }
    pub(crate) fn set_gpr(&mut self, r: u32, v: Val) {
        debug_assert_eq!(v.width(), Width::B64);
        if r != 0 {
            self.set_reg(RegId(r as u16), v);
        }
    }
    /// Whether an instruction lifted from `source` writes register `reg`.
    pub(crate) fn source_writes(&self, source: &Bundle, reg: RegId) -> bool {
        self.blocks.iter().enumerate().any(|(b, body)| {
            body.insts.iter().enumerate().any(|(i, inst)| {
                matches!(inst.op, Op::WriteReg(id, _) if id == reg)
                    && self.provenance.get(&Site::Inst(BlockId(b as u32), i)) == Some(source)
            })
        })
    }
    pub(crate) fn finish(self) -> (Function, Provenance, Option<BlockId>) {
        (
            Function {
                name: "vr4300".into(),
                params: vec![],
                returns: vec![],
                blocks: self
                    .blocks
                    .into_iter()
                    .map(|b| Block {
                        params: vec![],
                        insts: b.insts,
                        term: b.term.expect("terminated MIPS block"),
                    })
                    .collect(),
            },
            self.provenance,
            self.fallthrough,
        )
    }
}
