use crate::{ARM, LoadAlignment, N, THUMB, Z};
use ir_core::ast::*;
use unarm::Reg;

/// The lifter carries width information locally; no architecture-specific types escape into L0.
#[derive(Clone, Copy)]
pub(crate) enum Val {
    Lit(Width, u64),
    Ssa(Binding),
}
pub(crate) fn lit(w: Width, n: u64) -> Val {
    Val::Lit(w, n)
}
pub(crate) fn word(n: u32) -> Val {
    lit(Width::B32, n.into())
}
pub(crate) fn bit(n: bool) -> Val {
    lit(Width::B1, n.into())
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

enum Flow {
    Next,
    Target { context: Val, target: Val },
    Trap,
}
pub(crate) struct Builder {
    pub(crate) pc: u32,
    pub(crate) thumb: bool,
    pub(crate) raw: u32,
    pub(crate) load_alignment: LoadAlignment,
    next_id: u32,
    insts: Vec<Inst>,
    flow: Flow,
    fallthroughs: [Option<BlockId>; 2],
    blocks: Vec<Option<Block>>,
    here: BlockId,
    body: BlockId,
    params: Vec<Binding>,
}
impl Builder {
    pub(crate) fn new(pc: u32, thumb: bool, raw: u32, load_alignment: LoadAlignment) -> Self {
        Self {
            pc,
            thumb,
            raw,
            load_alignment,
            next_id: 0,
            insts: vec![],
            flow: Flow::Next,
            fallthroughs: [None; 2],
            blocks: vec![None],
            here: BlockId(0),
            body: BlockId(0),
            params: vec![],
        }
    }
    pub(crate) fn current_block(&self) -> BlockId {
        self.here
    }
    fn binding(&mut self, width: Width) -> Binding {
        let id = ValueId(self.next_id);
        self.next_id += 1;
        Binding { id, width }
    }
    pub(crate) fn emit(&mut self, op: Op, width: Width, args: &[Val]) -> Val {
        let r = self.binding(width);
        self.insts.push(Inst {
            op,
            results: vec![r],
            args: args.iter().map(|a| a.operand()).collect(),
        });
        Val::Ssa(r)
    }
    pub(crate) fn effect(&mut self, op: Op, args: &[Val]) {
        self.insts.push(Inst {
            op,
            results: vec![],
            args: args.iter().map(|a| a.operand()).collect(),
        });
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
    pub(crate) fn bit(&mut self, v: Val, index: u16) -> Val {
        self.emit(
            Op::Extract {
                lo: index,
                width: Width::B1,
            },
            Width::B1,
            &[v],
        )
    }
    pub(crate) fn flagged(&mut self, sub: bool, l: Val, r: Val, input: Val) -> [Val; 3] {
        let bindings = [
            self.binding(l.width()),
            self.binding(Width::B1),
            self.binding(Width::B1),
        ];
        self.insts.push(Inst {
            op: if sub { Op::Sbb } else { Op::Adc },
            args: vec![l.operand(), r.operand(), input.operand()],
            results: bindings.to_vec(),
        });
        bindings.map(Val::Ssa)
    }
    pub(crate) fn flag(&mut self, id: RegId) -> Val {
        self.emit(Op::ReadReg(id, Width::B1), Width::B1, &[])
    }
    pub(crate) fn set_flag(&mut self, id: RegId, v: Val) {
        self.effect(Op::WriteReg(id, Width::B1), &[v]);
    }
    pub(crate) fn nz(&mut self, v: Val) {
        let n = self.bit(v, v.width().bits() - 1);
        let z = self.bin(Binary::Eq, v, lit(v.width(), 0));
        self.set_flag(N, n);
        self.set_flag(Z, z);
    }
    pub(crate) fn read(&mut self, reg: Reg) -> Val {
        if reg == Reg::Pc {
            word(self.pc.wrapping_add(if self.thumb { 4 } else { 8 }))
        } else {
            self.emit(Op::ReadReg(RegId(reg as u16), Width::B32), Width::B32, &[])
        }
    }
    pub(crate) fn write(&mut self, reg: Reg, val: Val) {
        if reg == Reg::Pc {
            let mask = if self.thumb { !1u32 } else { !3u32 };
            let target = match val {
                Val::Lit(_, n) => word(n as u32 & mask),
                Val::Ssa(_) => self.bin(Binary::And, val, word(mask)),
            };
            self.target(word(if self.thumb { THUMB.0 } else { ARM.0 }), target);
        } else {
            self.effect(Op::WriteReg(RegId(reg as u16), Width::B32), &[val]);
        }
    }
    pub(crate) fn target(&mut self, context: Val, target: Val) {
        self.flow = Flow::Target { context, target };
    }
    pub(crate) fn unimplemented(&mut self) {
        self.flow = Flow::Trap;
    }
    fn reserve(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(None);
        id
    }
    fn end(&mut self, term: Term) {
        self.blocks[self.here.0 as usize] = Some(Block {
            params: std::mem::take(&mut self.params),
            insts: std::mem::take(&mut self.insts),
            term,
        });
    }
    fn branch(&mut self, cond: Val, yes: BlockId, no: BlockId) {
        let edge = |block| Edge {
            block,
            args: vec![],
        };
        self.end(Term::BranchIf {
            cond: cond.operand(),
            yes: edge(yes),
            no: edge(no),
        });
    }
    pub(crate) fn guard(&mut self, cond: Val, next: u32) {
        let skip = self.reserve();
        let body = self.reserve();
        self.branch(cond, body, skip);
        self.here = skip;
        self.finish_exit(next);
        self.here = body;
        self.body = body;
    }
    /// Execute only the selected arm. Unlike `select`, this never issues the other arm's bus events.
    pub(crate) fn choose(
        &mut self,
        cond: Val,
        width: Width,
        yes: impl FnOnce(&mut Self) -> Val,
        no: impl FnOnce(&mut Self) -> Val,
    ) -> Val {
        let [v] = self.fork(cond, [width], |b| [yes(b)], |b| [no(b)]);
        v
    }
    pub(crate) fn fork<const K: usize>(
        &mut self,
        cond: Val,
        widths: [Width; K],
        yes: impl FnOnce(&mut Self) -> [Val; K],
        no: impl FnOnce(&mut Self) -> [Val; K],
    ) -> [Val; K] {
        let left = self.reserve();
        let right = self.reserve();
        let join = self.reserve();
        self.branch(cond, left, right);
        self.here = left;
        let v = yes(self);
        self.end(Term::Jump(Edge {
            block: join,
            args: v.into_iter().map(Val::operand).collect(),
        }));
        self.here = right;
        let v = no(self);
        self.end(Term::Jump(Edge {
            block: join,
            args: v.into_iter().map(Val::operand).collect(),
        }));
        self.here = join;
        widths.map(|width| {
            let result = self.binding(width);
            self.params.push(result);
            Val::Ssa(result)
        })
    }
    pub(crate) fn has_target(&self) -> bool {
        matches!(self.flow, Flow::Target { .. })
    }
    pub(crate) fn finish(mut self, next: u32) -> (Vec<Block>, [Option<BlockId>; 2]) {
        self.finish_exit(next);
        let blocks = self.blocks.into_iter()
            .map(|b| b.expect("all reserved GBA blocks terminated"))
            .collect();
        (blocks, self.fallthroughs)
    }
    fn finish_exit(&mut self, next: u32) {
        let (context, target) = match std::mem::replace(&mut self.flow, Flow::Next) {
            Flow::Next => {
                *self.fallthroughs.iter_mut().find(|block| block.is_none()).expect("guard and body have at most two exits") = Some(self.here);
                (word(if self.thumb { THUMB.0 } else { ARM.0 }), word(next))
            }
            Flow::Target { context, target } => (context, target),
            Flow::Trap => {
                self.here = self.body;
                self.blocks.truncate(self.body.0 as usize + 1);
                self.params.clear();
                self.insts.clear();
                self.effect(Op::Trap(TrapReason::Unimplemented), &[]);
                self.end(Term::TrapExit(TrapReason::Unimplemented));
                return;
            }
        };
        self.effect(Op::WriteReg(RegId(15), Width::B32), &[target]);
        self.end(Term::IndirectJump {
            context: context.operand(),
            target: target.operand(),
        });
    }
}
