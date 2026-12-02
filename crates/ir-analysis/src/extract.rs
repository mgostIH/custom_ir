use crate::{CallInfo, Signature, frame::Frame, model::*};
use arch_common::Abi;
use ir_core::{
    ast::*,
    memory::{MemoryContract, RegisterEffect},
    provenance::{Address, Site},
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(crate) struct Local {
    pub graph: Graph,
    pub values: BTreeMap<ValueId, Node>,
    pub scoped_nodes: Vec<Node>,
    pub signature: Signature,
    pub calls: BTreeMap<BlockId, CallInfo>,
    pub constant_accesses: Vec<(Site, ConstantAccess)>,
    pub strided: BTreeMap<Site, StridedAccess>,
}
type Regs = BTreeSet<RegId>;
#[derive(Default, Clone, PartialEq, Eq)]
pub(crate) struct Interface {
    inputs: Regs,
    outputs: Regs,
}
pub(crate) fn destination(term: &Term) -> Option<Address> {
    if let Term::Call {
        context: Operand::Imm(c),
        target: Operand::Imm(t),
        ..
    } = term
    {
        Some(Address {
            context: ContextId(c.low_u64() as u32),
            pc: t.low_u64(),
        })
    } else {
        None
    }
}
fn ordinary_exit(t: &Term) -> bool {
    matches!(t, Term::Return(_) | Term::IndirectJump { .. })
}
fn opaque(op: &Op) -> bool {
    MemoryContract::Normal.register_effect(op) == RegisterEffect::Clobber
}
fn preserved(abi: &Abi<'_>, r: RegId) -> bool {
    r == abi.stack_pointer || abi.callee_saved.contains(&r)
}
fn call_regs(term: &Term, known: &BTreeMap<Address, Interface>, abi: &Abi<'_>) -> Interface {
    destination(term)
        .and_then(|a| known.get(&a))
        .cloned()
        .unwrap_or_else(|| Interface {
            inputs: abi.args.iter().copied().collect(),
            outputs: abi.results.iter().copied().collect(),
        })
}
fn liveness(
    f: &Function,
    outputs: &Regs,
    known: &BTreeMap<Address, Interface>,
    abi: &Abi<'_>,
) -> Vec<Regs> {
    let mut before = vec![Regs::new(); f.blocks.len()];
    loop {
        let mut changed = false;
        for (n, b) in f.blocks.iter().enumerate().rev() {
            let mut live = Regs::new();
            for e in b.term.edges() {
                live.extend(&before[e.block.0 as usize]);
            }
            if matches!(b.term, Term::Call { .. }) {
                live.retain(|r| preserved(abi, *r));
                live.extend(call_regs(&b.term, known, abi).inputs);
            }
            if ordinary_exit(&b.term) {
                live.extend(outputs);
            }
            for i in b.insts.iter().rev() {
                if let Op::ReadReg(r, _) = i.op {
                    live.insert(r);
                } else if let Op::WriteReg(r, _) = i.op {
                    live.remove(&r);
                } else if opaque(&i.op) {
                    live.clear();
                }
            }
            if live != before[n] {
                before[n] = live;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    before
}
/// May-definitions of ABI result registers, restricted to paths reaching a normal exit.
/// A callee can produce a new return or clobber a caller-saved value; neither a dead-end
/// trap branch nor a pre-call value killed on every path contributes a return register.
fn returned(f: &Function, abi: &Abi<'_>, known: &BTreeMap<Address, Interface>) -> Regs {
    let mut before = vec![None; f.blocks.len()];
    before[0] = Some(Regs::new());
    let mut work = VecDeque::from([0]);
    let mut queued = vec![false; f.blocks.len()];
    let mut results = Regs::new();
    while let Some(n) = work.pop_front() {
        queued[n] = false;
        let b = &f.blocks[n];
        let mut state = before[n].as_ref().expect("reached").clone();
        for i in &b.insts {
            if let Op::WriteReg(r, _) = i.op {
                if abi.results.contains(&r) {
                    state.insert(r);
                }
            } else if opaque(&i.op) {
                state.clear();
            }
        }
        if matches!(b.term, Term::Call { .. }) {
            state.retain(|r| preserved(abi, *r));
            state.extend(call_regs(&b.term, known, abi).outputs);
        }
        if ordinary_exit(&b.term) {
            results.extend(&state);
        }
        for e in b.term.edges() {
            let idx = e.block.0 as usize;
            let changed = if let Some(prev) = before[idx].as_mut() {
                let len = prev.len();
                prev.extend(&state);
                prev.len() != len
            } else {
                before[idx] = Some(state.clone());
                true
            };
            if changed && !queued[idx] {
                work.push_back(idx);
                queued[idx] = true;
            }
        }
    }
    results
}
pub(crate) fn interfaces(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    components: impl IntoIterator<Item = impl IntoIterator<Item = Address>>,
) -> BTreeMap<Address, Interface> {
    let mut known: BTreeMap<_, _> = fs.keys().map(|&a| (a, Interface::default())).collect();
    for members in components {
        let members: Vec<_> = members.into_iter().collect();
        loop {
            let mut changed = false;
            for &a in &members {
                let f = &fs[&a];
                let outputs = returned(f, abi, &known);
                let live = liveness(f, &outputs, &known, abi);
                let inputs = abi
                    .args
                    .iter()
                    .filter(|r| live[0].contains(r))
                    .copied()
                    .collect();
                let new = Interface { inputs, outputs };
                if known[&a] != new {
                    known.insert(a, new);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    known
}

fn signed_constant(b: &Bits) -> Option<i64> {
    let w = b.width().bits();
    (w <= 64).then(|| ((b.low_u64() << (64 - w)) as i64) >> (64 - w))
}
struct Extract<'a> {
    g: Graph,
    ids: BTreeMap<ValueId, Node>,
    defs: BTreeMap<ValueId, &'a Inst>,
    pointer_width: Width,
    mem: Vec<(Site, Node, Field, Node)>,
    constant_accesses: Vec<(Site, ConstantAccess)>,
}
impl Extract<'_> {
    fn arg(&mut self, v: &Operand) -> Node {
        match v {
            Operand::Value(id) => self.ids[id],
            Operand::Imm(_) => self.g.fresh(),
        }
    }

    fn defining_inst(&self, operand: &Operand) -> Option<&Inst> {
        match operand {
            Operand::Value(id) => self.defs.get(id).copied(),
            Operand::Imm(_) => None,
        }
    }

    fn constant<'a>(&'a self, operand: &'a Operand) -> Option<&'a Bits> {
        if let Operand::Imm(bits) = operand {
            return Some(bits);
        }
        let Op::Const(bits) = &self.defining_inst(operand)?.op else {
            return None;
        };
        Some(bits)
    }

    fn arithmetic(&mut self, i: &Inst, x: Node, y: Node, result: Node, sub: bool) {
        let width = i.results[0].width;
        if width.bits() > 64 {
            return;
        }
        let lhs = self.constant(&i.args[0]).and_then(signed_constant);
        let rhs = self.constant(&i.args[1]).and_then(signed_constant);
        let (base, delta) = match (lhs, rhs) {
            (None, Some(k)) => (x, if sub { k.wrapping_neg() } else { k }),
            (Some(k), None) if !sub => (y, k),
            _ => return,
        };
        self.g.affine(Affine {
            base,
            result,
            delta,
            width,
            kind: AffineKind::Exact,
        });
    }

    fn word_load_rotate(&self, i: &Inst) -> bool {
        if self.pointer_width != Width::B32 {
            return false;
        }
        // ARM7TDMI word reads rotate an unextended bus word right by 8 * (EA & 3).
        // A possibly-zero rotate count, a different EA, or a narrow load does not
        // make the source a witness for the resulting value.
        let Some(load) = self.defining_inst(&i.args[0]) else {
            return false;
        };
        if load.op
            != Op::ReadMem(Access {
                width: Width::B32,
                endian: Endian::Little,
                align: 1,
            })
        {
            return false;
        }
        let Some(shift) = self.defining_inst(&i.args[1]) else {
            return false;
        };
        let is_three = |operand: &Operand| {
            self.constant(operand)
                .is_some_and(|k| k.width() == Width::B32 && k.low_u64() == 3)
        };
        if shift.op != Op::Binary(Binary::Shl) || !is_three(&shift.args[1]) {
            return false;
        }
        let Some(mask) = self.defining_inst(&shift.args[0]) else {
            return false;
        };
        mask.op == Op::Binary(Binary::And)
            && ((mask.args[0] == load.args[0] && is_three(&mask.args[1]))
                || (mask.args[1] == load.args[0] && is_three(&mask.args[0])))
    }

    fn ordinary(&mut self, i: &Inst, site: Site) {
        let mut args = i.args.iter().map(|x| self.arg(x));
        let a = args.next();
        let b = args.next();
        let c = args.next();
        let d = args.next();
        let result = i.results.first().map(|p| self.ids[&p.id]);
        let ab = || (a.expect("verified lhs"), b.expect("verified rhs"));
        if let Some(n) = result
            && i.results[0].width == Width::B1
        {
            self.g.produce(n, Tag::Boolean);
        }
        match &i.op {
            Op::ReadMem(m) | Op::WriteMem(m) => {
                let addr = a.expect("verified address");
                self.g.require(addr, Tag::Pointer);
                let (access, value) = if let Some(v) = result {
                    (AccessKind::Load, v)
                } else {
                    (AccessKind::Store, b.expect("verified store"))
                };
                let field = Field {
                    offset: 0,
                    width: m.width,
                    access,
                };
                if let Some(address) = self.constant(&i.args[0]).map(Bits::low_u64) {
                    self.constant_accesses.push((
                        site,
                        ConstantAccess {
                            address,
                            address_node: addr,
                            field,
                            payload: value,
                        },
                    ));
                }
                self.mem.push((site, addr, field, value));
            }
            Op::Const(_) => {}
            Op::Select => {
                let n = result.expect("select result");
                self.g.require(a.expect("condition"), Tag::Boolean);
                self.g.flow(b.expect("true"), n);
                self.g.flow(c.expect("false"), n);
            }
            Op::Binary(op) => {
                let (x, y) = ab();
                let n = result.expect("binary result");
                match op {
                    Binary::Add | Binary::Sub => {
                        self.arithmetic(i, x, y, n, *op == Binary::Sub);
                    }
                    Binary::And => {
                        let align_mask = |operand: &Operand| {
                            self.constant(operand)
                                .and_then(signed_constant)
                                .is_some_and(|s| [-2, -4, -8, -16].contains(&s))
                        };
                        if let Some(idx) = i.args.iter().position(align_mask) {
                            self.g.affine(Affine {
                                base: if idx == 0 { y } else { x },
                                result: n,
                                delta: 0,
                                width: i.results[0].width,
                                kind: AffineKind::Alignment,
                            });
                        } else {
                            self.numeric(n, &[x, y], None);
                        }
                    }
                    Binary::SDiv | Binary::SRem | Binary::SLt | Binary::SLe => {
                        self.numeric(n, &[x, y], Some(Tag::Signed))
                    }
                    Binary::UDiv | Binary::URem | Binary::ULt | Binary::ULe => {
                        self.numeric(n, &[x, y], Some(Tag::Unsigned))
                    }
                    Binary::AShr => {
                        self.numeric(n, &[x], Some(Tag::Signed));
                        self.g.require(y, Tag::Integer);
                    }
                    Binary::Rol | Binary::Ror => {
                        let identity = self.constant(&i.args[1]).is_some_and(|k| {
                            let width = u64::from(i.results[0].width.bits());
                            k.as_biguint().map_or_else(
                                || k.low_u64().is_multiple_of(width),
                                |n| {
                                    n.iter_u32_digits()
                                        .rev()
                                        .fold(0u64, |rem, d| ((rem << 32) | u64::from(d)) % width)
                                        == 0
                                },
                            )
                        });
                        if identity || (*op == Binary::Ror && self.word_load_rotate(i)) {
                            self.g.flow(x, n);
                        }
                        self.g.require(y, Tag::Integer);
                    }
                    Binary::Eq | Binary::Ne => {}
                    Binary::Xor | Binary::Or | Binary::Shl | Binary::LShr | Binary::Mul => {
                        self.numeric(n, &[x, y], None)
                    }
                }
            }
            Op::Adc | Op::Sbb => {
                let (x, y) = ab();
                let n = result.expect("arithmetic result");
                if self
                    .constant(&i.args[2])
                    .is_some_and(|flag| flag.low_u64() == 0)
                {
                    self.arithmetic(i, x, y, n, i.op == Op::Sbb);
                }
                self.g.require(c.expect("flag"), Tag::Boolean);
                for p in &i.results[1..] {
                    self.g.produce(self.ids[&p.id], Tag::Boolean);
                }
            }
            Op::SExt(_) | Op::ZExt(_) => {
                let n = result.expect("extension result");
                let x = a.expect("extension input");
                let tag = if matches!(i.op, Op::SExt(_)) {
                    Tag::Signed
                } else {
                    Tag::Unsigned
                };
                self.numeric(n, &[x], Some(tag));
                self.g.produce(n, tag);
            }
            Op::Trunc(_) | Op::Extract { .. } => {
                let x = a.expect("slice input");
                self.g.require(x, Tag::Integer);
                self.g.produce(result.expect("slice result"), Tag::Integer);
            }
            Op::Unary(_) | Op::Concat | Op::LaneMap { .. } | Op::ByteSelect => {
                for v in [a, b].into_iter().flatten() {
                    self.g.require(v, Tag::Integer);
                }
                self.g.produce(result.expect("result"), Tag::Integer);
            }
            Op::Fp(i) => {
                let float = |f| {
                    if f == FpFormat::F32 {
                        Tag::Float32
                    } else {
                        Tag::Float64
                    }
                };
                let tag = float(i.format);
                let args = [a, b, c, d];
                let count = args.iter().flatten().count();
                let input_tag = if let FpKind::FromInt { signed, .. } = i.kind {
                    if signed { Tag::Signed } else { Tag::Unsigned }
                } else {
                    tag
                };
                for x in args[..count - 1].iter().flatten() {
                    self.g.require(*x, input_tag);
                }
                let output_tag = match i.kind {
                    FpKind::Convert(dst) => float(dst),
                    FpKind::ToInt { signed, .. } => {
                        if signed {
                            Tag::Signed
                        } else {
                            Tag::Unsigned
                        }
                    }
                    FpKind::Eq | FpKind::Lt | FpKind::Le | FpKind::Unordered => Tag::Boolean,
                    FpKind::FromInt { .. }
                    | FpKind::Add
                    | FpKind::Sub
                    | FpKind::Mul
                    | FpKind::Div
                    | FpKind::Fma
                    | FpKind::Sqrt => tag,
                };
                self.g.produce(result.expect("FP result"), output_tag);
            }
            Op::ReadReg(..) | Op::WriteReg(..) => unreachable!("versioned register handling"),
            Op::Barrier(_)
            | Op::Trap(_)
            | Op::DeviceWrite(..)
            | Op::DeviceRead(..)
            | Op::ReadInput(..) => {}
        }
    }
    fn numeric(&mut self, result: Node, args: &[Node], tag: Option<Tag>) {
        self.g.produce(result, Tag::Integer);
        for &x in args {
            self.g.require(x, Tag::Integer);
            if let Some(t) = tag {
                self.g.require(x, t);
            }
        }
    }
}

pub(crate) fn extract(
    key: Address,
    f: &Function,
    abi: &Abi<'_>,
    known: &BTreeMap<Address, Interface>,
    frame: &Frame,
    indexed: Vec<crate::stride::IndexedAccess>,
    ranges: &crate::value::ValueAnalysis,
) -> Local {
    let mut g = Graph::default();
    let ids = f
        .params
        .iter()
        .chain(f.blocks.iter().flat_map(|b| {
            b.params
                .iter()
                .chain(b.insts.iter().flat_map(|i| &i.results))
        }))
        .map(|p| (p.id, g.fresh()))
        .collect();
    let mut x = Extract {
        g,
        ids,
        defs: f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .flat_map(|i| i.results.iter().map(move |p| (p.id, i)))
            .collect(),
        pointer_width: abi.pointer_width,
        mem: vec![],
        constant_accesses: vec![],
    };
    let interface = &known[&key];
    let live = liveness(f, &interface.outputs, known, abi);
    let entries: Vec<BTreeMap<_, _>> = live
        .iter()
        .map(|rs| rs.iter().map(|&r| (r, x.g.fresh())).collect())
        .collect();
    let mut initial = entries[0].clone();
    if f.blocks
        .iter()
        .any(|b| b.term.edges().any(|e| e.block == BlockId(0)))
    {
        // The external entry is an additional predecessor, not the loop backedge.
        for value in initial.values_mut() {
            let external = x.g.fresh();
            x.g.flow(external, *value);
            *value = external;
        }
    }
    let signature = Signature {
        params: f.params.iter().map(|p| x.ids[&p.id]).collect(),
        returns: f.returns.iter().map(|_| x.g.fresh()).collect(),
        inputs: interface.inputs.iter().map(|r| (*r, initial[r])).collect(),
        outputs: interface
            .outputs
            .iter()
            .map(|&r| (r, x.g.fresh()))
            .collect(),
    };
    let mut calls = BTreeMap::new();
    for (n, bb) in f.blocks.iter().enumerate() {
        let mut regs = entries[n].clone();
        let block = BlockId(n as u32);
        for (index, i) in bb.insts.iter().enumerate() {
            if let Op::ReadReg(r, _) = i.op {
                let val = *regs.entry(r).or_insert_with(|| x.g.fresh());
                // This SSA read and the current register version are the *same* value, not
                // independent subtype witnesses. A later write creates a different version.
                let result = x.ids[&i.results[0].id];
                x.g.flow(val, result);
                x.g.flow(result, val);
            } else if let Op::WriteReg(r, _) = i.op {
                let val = x.arg(&i.args[0]);
                regs.insert(r, val);
            } else {
                x.ordinary(i, Site::Inst(block, index));
                if opaque(&i.op) {
                    regs.clear();
                }
            }
        }
        if let Term::Call { .. } = bb.term {
            let footprint = call_regs(&bb.term, known, abi);
            let mut sig = Signature::default();
            for r in footprint.inputs {
                sig.inputs
                    .insert(r, *regs.entry(r).or_insert_with(|| x.g.fresh()));
            }
            regs.retain(|r, _| preserved(abi, *r));
            if abi.call_return_stack_adjust != 0
                && let Some(sp) = regs.get_mut(&abi.stack_pointer)
            {
                let result = x.g.fresh();
                x.g.affine(Affine {
                    base: *sp,
                    result,
                    delta: i64::from(abi.call_return_stack_adjust),
                    width: abi.pointer_width,
                    kind: AffineKind::Exact,
                });
                *sp = result;
            }
            for r in footprint.outputs {
                let val = x.g.fresh();
                sig.outputs.insert(r, val);
                regs.insert(r, val);
            }
            calls.insert(
                block,
                CallInfo {
                    target: destination(&bb.term),
                    signature: sig,
                },
            );
        }
        if ordinary_exit(&bb.term) {
            for (&r, &v) in &signature.outputs {
                if let Some(&src) = regs.get(&r) {
                    x.g.flow(src, v);
                }
            }
        }
        if let Term::Return(values) = &bb.term {
            for (o, &ret) in values.iter().zip(&signature.returns) {
                let arg = x.arg(o);
                x.g.flow(arg, ret);
            }
        }
        if let Term::BranchIf { cond, .. } = &bb.term {
            let v = x.arg(cond);
            x.g.require(v, Tag::Boolean);
        }
        for edge in bb.term.edges() {
            let idx = edge.block.0 as usize;
            for (&r, &dst) in &entries[idx] {
                let src = *regs.entry(r).or_insert_with(|| x.g.fresh());
                x.g.flow(src, dst);
            }
            for (p, o) in f.blocks[idx].params.iter().zip(&edge.args) {
                let src = x.arg(o);
                x.g.flow(src, x.ids[&p.id]);
            }
        }
    }
    enum Content {
        Web(Node),
        Stack(i64),
    }
    let mut slots = BTreeMap::new();
    let scoped_nodes = frame
        .scoped
        .iter()
        .map(|web| {
            let n = x.g.fresh();
            slots.extend(
                web.reads
                    .iter()
                    .chain(&web.writes)
                    .map(|&s| (s, Content::Web(n))),
            );
            n
        })
        .collect();
    let mut stack = None;
    for (&(offset, _), slot) in frame
        .slots
        .iter()
        .filter(|(_, slot)| slot.lifetime == crate::frame::SlotLifetime::Escaping)
    {
        for &site in slot.reads.iter().chain(&slot.writes) {
            slots.insert(site, Content::Stack(offset));
        }
    }
    let indexed: BTreeMap<_, _> = indexed
        .into_iter()
        .map(|a| {
            let Site::Inst(block, _) = a.site else {
                unreachable!("strided memory instruction")
            };
            let base = x.arg(&a.base);
            x.g.require(base, Tag::Pointer);
            let constant = ranges
                .operand(block, &a.base)
                .and_then(|v| v.unsigned())
                .and_then(|(lo, hi)| (lo == hi).then_some(lo));
            (a.site, (a, base, constant))
        })
        .collect();
    let mut strided = BTreeMap::new();
    for (site, addr, mut field, val) in x.mem {
        if let Some((a, base, constant_base)) = indexed.get(&site) {
            strided.insert(
                site,
                StridedAccess {
                    base: *base,
                    constant_base: *constant_base,
                    offset: a.offset,
                    stride: a.stride,
                    index: a.index,
                    index_kind: a.index_kind,
                    count_bound: a.count_bound,
                    field: Field {
                        offset: a.offset,
                        ..field
                    },
                    payload: val,
                },
            );
        }
        match slots.get(&site) {
            Some(Content::Web(web)) => match field.access {
                AccessKind::Load => x.g.flow(*web, val),
                AccessKind::Store => x.g.flow(val, *web),
            },
            Some(Content::Stack(off)) => {
                field.offset = *off;
                let base = *stack.get_or_insert_with(|| x.g.fresh());
                x.g.field(base, field, val);
            }
            None => x.g.field(addr, field, val),
        }
    }
    Local {
        graph: x.g,
        values: x.ids,
        scoped_nodes,
        signature,
        calls,
        strided,
        constant_accesses: x.constant_accesses,
    }
}
