use crate::{CallInfo, Signature, frame::Frame, model::*};
use arch_common::Abi;
use ir_core::{
    ast::*,
    provenance::{Address, Site},
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(crate) struct Local {
    pub graph: Graph,
    pub values: BTreeMap<ValueId, Node>,
    pub signature: Signature,
    pub calls: BTreeMap<BlockId, CallInfo>,
    pub origins: BTreeMap<Node, (Node, i64, Width)>,
}
type Regs = BTreeSet<RegId>;
#[derive(Default, Clone, PartialEq, Eq)]
pub(crate) struct Interface {
    inputs: Regs,
    outputs: Regs,
}
fn destination(term: &Term) -> Option<Address> {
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
    matches!(
        op,
        Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_)
    )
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
) -> BTreeMap<Address, Interface> {
    let mut known: BTreeMap<_, _> = fs.keys().map(|&a| (a, Interface::default())).collect();
    loop {
        let mut changed = false;
        for (&a, f) in fs {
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
            return known;
        }
    }
}

/// The symbolic address vocabulary is intentionally small. An aligned access supplies a
/// candidate field of the *logical* base; a mask does not establish a C alignment guarantee.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Shape {
    Constant(i64),
    Base(Node, i64, Option<Width>),
}
#[derive(Default)]
struct Origins {
    defs: BTreeMap<Node, Recipe>,
    cache: BTreeMap<Node, Shape>,
}
enum Recipe {
    Const(i64),
    Copies(Vec<Node>),
    Add(Node, Node, Width),
    Sub(Node, Node, Width),
    Align(Node),
}
impl Origins {
    fn copy(&mut self, src: Node, dst: Node) {
        if src == dst {
            return;
        }
        match self
            .defs
            .entry(dst)
            .or_insert_with(|| Recipe::Copies(vec![]))
        {
            Recipe::Copies(v) => {
                if !v.contains(&src) {
                    v.push(src);
                }
            }
            Recipe::Const(_) | Recipe::Add(..) | Recipe::Sub(..) | Recipe::Align(_) => {
                unreachable!("one kind of SSA definition per node")
            }
        }
    }
    fn shape(&mut self, start: Node, logical_access: bool) -> Shape {
        if let Some(&known) = self.cache.get(&start) {
            return known;
        }
        if !self.defs.contains_key(&start) {
            return Shape::Base(start, 0, None);
        }
        // Explicit postorder; unbounded chains of moves cannot overflow the host stack.
        let mut stack = vec![(start, false)];
        let mut visiting = BTreeSet::new();
        while let Some((n, done)) = stack.pop() {
            if self.cache.contains_key(&n) {
                continue;
            }
            if !done {
                if !visiting.insert(n) {
                    self.cache.insert(n, Shape::Base(n, 0, None));
                    continue;
                }
                stack.push((n, true));
                match self.defs.get(&n) {
                    Some(Recipe::Copies(v)) => stack.extend(v.iter().map(|&x| (x, false))),
                    Some(Recipe::Add(a, b, _) | Recipe::Sub(a, b, _)) => {
                        stack.push((*a, false));
                        stack.push((*b, false));
                    }
                    Some(Recipe::Align(a)) if logical_access => stack.push((*a, false)),
                    _ => {}
                }
            } else {
                let root = Shape::Base(n, 0, None);
                let get = |v: &Node| {
                    self.cache
                        .get(v)
                        .copied()
                        .unwrap_or(Shape::Base(*v, 0, None))
                };
                // Displacements use the arithmetic width, not host i64 addition.
                let add = |s: Shape, k: i64, w: Width| {
                    if w.bits() > 64 {
                        return root;
                    }
                    let norm = |a: i64| {
                        a.wrapping_add(k).wrapping_shl((64 - w.bits()).into()) >> (64 - w.bits())
                    };
                    match s {
                        Shape::Constant(v) => Shape::Constant(norm(v)),
                        Shape::Base(v, off, _) => {
                            let delta = norm(off);
                            Shape::Base(v, delta, (delta != 0).then_some(w))
                        }
                    }
                };
                let result = match self.defs.get(&n) {
                    Some(Recipe::Const(v)) => Shape::Constant(*v),
                    Some(Recipe::Copies(v)) => v.first().map_or(root, |a| {
                        let s = get(a);
                        if v.iter().all(|b| get(b) == s) {
                            s
                        } else {
                            root
                        }
                    }),
                    Some(Recipe::Align(v)) if logical_access => {
                        if let s @ Shape::Base(..) = get(v) {
                            s
                        } else {
                            root
                        }
                    }
                    Some(Recipe::Align(_)) => root,
                    Some(Recipe::Add(a, b, w)) => match (get(a), get(b)) {
                        (s, Shape::Constant(v)) | (Shape::Constant(v), s) => add(s, v, *w),
                        _ => root,
                    },
                    Some(Recipe::Sub(a, b, w)) => {
                        if let Shape::Constant(v) = get(b) {
                            add(get(a), v.wrapping_neg(), *w)
                        } else {
                            root
                        }
                    }
                    None => root,
                };
                self.cache.insert(n, result);
                visiting.remove(&n);
            }
        }
        self.cache[&start]
    }
}
fn signed_constant(b: &Bits) -> Option<i64> {
    let w = b.width().bits();
    (w <= 64).then(|| ((b.low_u64() << (64 - w)) as i64) >> (64 - w))
}
struct Extract {
    g: Graph,
    ids: BTreeMap<ValueId, Node>,
    origins: Origins,
    mem: Vec<(Site, Node, Field, Node)>,
}
impl Extract {
    fn arg(&mut self, v: &Operand) -> Node {
        match v {
            Operand::Value(id) => self.ids[id],
            Operand::Imm(b) => {
                let n = self.g.fresh();
                if let Some(v) = signed_constant(b) {
                    self.origins.defs.insert(n, Recipe::Const(v));
                }
                n
            }
        }
    }
    fn copy(&mut self, a: Node, b: Node) {
        self.g.flow(a, b);
        self.origins.copy(a, b);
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
                self.mem.push((
                    site,
                    addr,
                    Field {
                        offset: 0,
                        width: m.width,
                        access,
                    },
                    value,
                ));
            }
            Op::Const(v) => {
                if let Some(k) = signed_constant(v) {
                    self.origins
                        .defs
                        .insert(result.expect("constant result"), Recipe::Const(k));
                }
            }
            Op::Select => {
                let n = result.expect("select result");
                self.g.require(a.expect("condition"), Tag::Boolean);
                self.copy(b.expect("true"), n);
                self.copy(c.expect("false"), n);
            }
            Op::Binary(op) => {
                let (x, y) = ab();
                let n = result.expect("binary result");
                match op {
                    Binary::Add | Binary::Sub => {
                        let width = i.results[0].width;
                        let recipe = if *op == Binary::Add {
                            Recipe::Add(x, y, width)
                        } else {
                            Recipe::Sub(x, y, width)
                        };
                        self.origins.defs.insert(n, recipe);
                    }
                    Binary::And => {
                        let align_mask = |operand: &Operand| {
                            if let Operand::Imm(k) = operand {
                                signed_constant(k).is_some_and(|s| [-2, -4, -8, -16].contains(&s))
                            } else {
                                false
                            }
                        };
                        if let Some(idx) = i.args.iter().position(align_mask) {
                            self.origins
                                .defs
                                .insert(n, Recipe::Align(if idx == 0 { y } else { x }));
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
                        // Dynamic rotate includes a zero-count path (e.g. aligned word loads).
                        if let Operand::Imm(k) = &i.args[1] {
                            let width = u64::from(k.width().bits());
                            let identity = k.as_biguint().map_or_else(
                                || k.low_u64().is_multiple_of(width),
                                |n| {
                                    n.iter_u32_digits()
                                        .rev()
                                        .fold(0u64, |rem, d| ((rem << 32) | u64::from(d)) % width)
                                        == 0
                                },
                            );
                            if identity {
                                self.g.flow(x, n);
                            }
                        } else {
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
                if matches!(&i.args[2],Operand::Imm(flag) if flag.low_u64()==0) {
                    self.origins.defs.insert(
                        n,
                        if i.op == Op::Adc {
                            Recipe::Add(x, y, i.results[0].width)
                        } else {
                            Recipe::Sub(x, y, i.results[0].width)
                        },
                    );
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
            Op::Barrier(_) | Op::Trap(_) | Op::DeviceWrite(..) | Op::DeviceRead(..) => {}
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
        origins: Origins::default(),
        mem: vec![],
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
            x.copy(external, *value);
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
                x.copy(val, x.ids[&i.results[0].id]);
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
                x.copy(src, dst);
            }
            for (p, o) in f.blocks[idx].params.iter().zip(&edge.args) {
                let src = x.arg(o);
                x.copy(src, x.ids[&p.id]);
            }
        }
    }
    let mut slots = BTreeMap::new();
    let stack = x.g.fresh();
    for (&(offset, _), slot) in &frame.slots {
        for &site in slot.reads.iter().chain(&slot.writes) {
            slots.insert(site, offset);
        }
    }
    // Choose observed address roots first, not whichever SSA temporary happens to have the
    // lowest ID. In particular, keep a loop-header pointer as the base of its latch increment.
    for &(_, addr, _, _) in &x.mem {
        x.origins.shape(addr, false);
    }
    let mut origins = BTreeMap::new();
    for raw in 0..x.g.count {
        let id = Node(raw);
        if let Shape::Base(base, delta, width) = x.origins.shape(id, false)
            && base != id
        {
            if delta == 0 {
                // Modular cancellation restores the original value even when there was no
                // syntactic copy edge. Existing copy chains do not need a transitive shortcut.
                if matches!(
                    x.origins.defs.get(&id),
                    Some(Recipe::Add(..) | Recipe::Sub(..))
                ) {
                    x.g.flow(base, id);
                }
            } else if let Some(width) = width {
                origins.insert(id, (base, delta, width));
            }
        }
    }
    // Only the local bus-access heuristic may look through alignment masks.
    x.origins.cache.clear();
    for (site, addr, mut field, val) in x.mem {
        if let Some(&off) = slots.get(&site) {
            field.offset = off;
            x.g.field(stack, field, val);
        } else {
            let base = match x.origins.shape(addr, true) {
                Shape::Base(n, off, _) => {
                    field.offset = off;
                    n
                }
                Shape::Constant(_) => addr,
            };
            x.g.field(base, field, val);
        }
    }
    Local {
        graph: x.g,
        values: x.ids,
        signature,
        calls,
        origins,
    }
}
