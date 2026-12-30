use super::*;

pub(super) fn sort(s: p::Sort) -> Result<Sort> {
    let width = |n: u32| {
        u16::try_from(n)
            .ok()
            .and_then(NonZeroU16::new)
            .ok_or(Error::InvalidTerm)
    };
    Ok(match s {
        p::Sort::Bool => Sort::Bool,
        p::Sort::BitVec(n) => Sort::Bv(width(n)?),
        p::Sort::Array { index, value } => Sort::Array {
            index: width(index)?,
            value: width(value)?,
        },
        p::Sort::Fp(_) | p::Sort::RoundingMode => return Err(invalid(s)),
    })
}
fn raw_sort(s: Sort) -> Result<RawSort> {
    Ok(match s {
        Sort::Bool => RawSort::Bool,
        Sort::Bv(w) => RawSort::Bv(w),
        Sort::Array { index, value } => RawSort::Array {
            index: index.try_into()?,
            value,
        },
    })
}
macro_rules! opcodes {
    ($($src:ident => $dst:ident),*)=>{
        fn to_raw(op:&Op,sort:Sort)->Result<RawOp>{
            Ok(match *op {
                $(Op::$dst=>RawOp::$src,)*
                Op::ZeroExtend(k)=>RawOp::Zext(k),Op::SignExtend(k)=>RawOp::Sext(k),
                Op::Extract{high,low}=>RawOp::Extract{hi:high,lo:low},
                Op::ConstArray=>{let Sort::Array{index,..}=sort else{return Err(Error::InvalidTerm)}; RawOp::ConstArray(index.try_into()?)},
                _=>return Err(Error::InvalidTerm),
            })
        }
        fn from_raw(op:RawOp)->Result<Op>{
            Ok(match op {
                $(RawOp::$src=>Op::$dst,)*
                RawOp::Zext(k)=>Op::ZeroExtend(k),RawOp::Sext(k)=>Op::SignExtend(k),
                RawOp::Extract{hi,lo}=>Op::Extract{high:hi,low:lo},RawOp::ConstArray(_)=>Op::ConstArray,
                RawOp::Rol|RawOp::Ror=>return Err(invalid(op)),
            })
        }
    }
}
opcodes!(Not=>Not,And=>And,Or=>Or,Xor=>Xor,Implies=>Implies,Ite=>Ite,Eq=>Eq,BvNot=>BvNot,BvNeg=>Neg,BvAnd=>BvAnd,BvOr=>BvOr,BvXor=>BvXor,Add=>Add,Sub=>Sub,Mul=>Mul,UDiv=>Udiv,SDiv=>Sdiv,URem=>Urem,SRem=>Srem,Shl=>Shl,LShr=>Lshr,AShr=>Ashr,Ult=>Ult,Ule=>Ule,Slt=>Slt,Sle=>Sle,Concat=>Concat,Select=>Select,Store=>Store);

impl Dag {
    pub(super) fn node(&self, x: X) -> &Expr {
        &self.nodes[x.0 as usize]
    }
    pub(super) fn width(&self, x: X) -> u16 {
        let Sort::Bv(w) = self.node(x).sort else {
            panic!("expected word")
        };
        w.get()
    }
    pub(super) fn id(&self, x: X) -> D {
        let Op::Var(d) = self.node(x).op else {
            panic!("expected variable")
        };
        d
    }
    pub(super) fn intern(&mut self, expr: Expr) -> X {
        if let Some(&id) = self.intern.get(&expr) {
            return id;
        }
        let x = X(self.nodes.len() as u32);
        self.intern.insert(expr.clone(), x);
        self.nodes.push(expr);
        x
    }
    pub(super) fn app(&mut self, sort: Sort, op: Op, args: &[X]) -> X {
        self.intern(Expr {
            sort,
            op,
            args: args.into(),
        })
    }
    pub(super) fn prop(&mut self, op: Op, args: &[X]) -> X {
        self.app(Sort::Bool, op, args)
    }
    pub(super) fn bool(&mut self, v: bool) -> X {
        self.prop(Op::Bool(v), &[])
    }
    pub(super) fn and(&mut self, a: &[X]) -> X {
        match a {
            [] => self.bool(true),
            [x] => *x,
            _ => self.prop(Op::And, a),
        }
    }
    pub(super) fn var(&mut self, sort: Sort, ownership: Ownership, label: &str) -> X {
        let id = D(self.decl.len() as u32);
        self.decl.push(Declaration {
            name: format!("{}:{label}", id.0),
            sort,
            ownership,
        });
        let x = self.app(sort, Op::Var(id), &[]);
        self.vars.push(x);
        x
    }
    pub(super) fn mutable(&mut self, sort: Sort) -> X {
        self.var(sort, Ownership::Mutable, "parameter")
    }
    pub(super) fn fresh(&mut self, sort: Sort) -> X {
        self.var(sort, Ownership::Auxiliary, "aux")
    }
    pub(super) fn literal(&mut self, w: u16, bytes: Vec<u8>) -> Result<X> {
        let bits = k::CheckedBitVector::new(NonZeroU16::new(w).ok_or(Error::InvalidTerm)?, bytes)
            .map_err(invalid)?;
        Ok(self.app(bv(w), Op::Bits(bits), &[]))
    }
    pub(super) fn word(&mut self, w: u16, v: u64) -> X {
        self.checked_word(w, v).expect("bounded literal")
    }
    pub(super) fn checked_word(&mut self, w: u16, v: u64) -> Result<X> {
        if w == 0 || (w < 64 && (v >> w) != 0) {
            return Err(Error::InvalidTerm);
        }
        let mut bytes = v.to_le_bytes().to_vec();
        bytes.resize(usize::from(w).div_ceil(8), 0);
        self.literal(w, bytes)
    }
    pub(super) fn extend(&mut self, x: X, width: u16) -> X {
        let k = width - self.width(x);
        if k == 0 {
            x
        } else {
            self.app(bv(width), Op::ZeroExtend(k), &[x])
        }
    }
    pub(super) fn expand(
        &mut self,
        build: impl FnOnce(m::Builder<'_>) -> Result<m::Expansion, k::CheckError>,
    ) -> Result<(Vec<X>, Option<X>)> {
        let mut budget = CheckerBudget::new(CheckerLimits::default());
        let at = k::ErrorLocation {
            section: k::Section::Statement,
            node: None,
            step: None,
            byte_offset: None,
        };
        let expansion = build(m::Builder::new(&self.nodes, &mut budget, at)).map_err(invalid)?;
        let base = self.nodes.len();
        let mut images = Vec::with_capacity(expansion.nodes.len());
        let lookup = |x: X, images: &[X]| {
            if (x.0 as usize) < base {
                x
            } else {
                images[x.0 as usize - base]
            }
        };
        for mut node in expansion.nodes {
            for a in &mut node.args {
                *a = lookup(*a, &images)
            }
            images.push(self.intern(node));
        }
        Ok((
            expansion
                .results
                .into_iter()
                .map(|x| lookup(x, &images))
                .collect(),
            expansion.safe.map(|x| lookup(x, &images)),
        ))
    }
    /// Include tentative substitutions so an indirect cycle cannot
    /// repeatedly grow a specialized goal on the next descent.
    pub(super) fn mentions(&self, root: X, target: X, bindings: &BTreeMap<X, X>) -> bool {
        if root < target && bindings.is_empty() {
            return false;
        }
        let mut todo = vec![root];
        let mut seen = HashSet::new();
        while let Some(t) = todo.pop() {
            if t == target {
                return true;
            }
            if seen.insert(t) {
                todo.extend(&self.node(t).args);
                todo.extend(bindings.get(&t));
            }
        }
        false
    }
    pub(super) fn reach(&self, roots: &[X]) -> Vec<X> {
        let mut seen = HashSet::new();
        let mut todo = roots.to_vec();
        let mut order = Vec::new();
        while let Some(x) = todo.pop() {
            if seen.insert(x) {
                order.push(x);
                todo.extend(&self.node(x).args)
            }
        }
        order.sort_unstable();
        order
    }
    pub(super) fn subst(&mut self, x: X, map: &[(D, X)]) -> X {
        if map.is_empty() {
            return x;
        }
        let mut images = HashMap::new();
        for id in self.reach(&[x]) {
            let n = self.node(id);
            if let Op::Var(d) = n.op {
                if let Some((_, v)) = map.iter().find(|(k, _)| *k == d) {
                    images.insert(id, *v);
                }
            } else if n.args.iter().any(|a| images.contains_key(a)) {
                let mut n = n.clone();
                for a in &mut n.args {
                    if let Some(&v) = images.get(a) {
                        *a = v
                    }
                }
                images.insert(id, self.intern(n));
            }
        }
        images.get(&x).copied().unwrap_or(x)
    }
    /// A compact raw view of one VC. No solver term construction, simplification
    /// or optimized bit layout occurs on the refutation path.
    pub(super) fn compact(&self, root: X) -> Result<(RawExprArena, p::ExprId, Vec<X>)> {
        let mut raw = RawExprArena::new();
        let mut ids = HashMap::new();
        let mut back = Vec::new();
        for x in self.reach(&[root]) {
            let n = self.node(x);
            let id = match &n.op {
                Op::Bool(v) => raw.boolean(*v),
                Op::Bits(b) => raw.bv(BvVal::from_le_bytes(
                    b.little_endian(),
                    b.width().get().into(),
                )),
                Op::Var(d) => raw
                    .declare(&self.decl[d.0 as usize].name, raw_sort(n.sort)?)
                    .expr(),
                Op::Not
                | Op::And
                | Op::Or
                | Op::Xor
                | Op::Implies
                | Op::Eq
                | Op::Ite
                | Op::BvNot
                | Op::Neg
                | Op::BvAnd
                | Op::BvOr
                | Op::BvXor
                | Op::Add
                | Op::Sub
                | Op::Mul
                | Op::Udiv
                | Op::Urem
                | Op::Sdiv
                | Op::Srem
                | Op::Shl
                | Op::Lshr
                | Op::Ashr
                | Op::Ult
                | Op::Ule
                | Op::Slt
                | Op::Sle
                | Op::Concat
                | Op::Extract { .. }
                | Op::ZeroExtend(_)
                | Op::SignExtend(_)
                | Op::Select
                | Op::Store
                | Op::ConstArray => {
                    let args: Vec<_> = n.args.iter().map(|a| ids[a]).collect();
                    raw.frame(to_raw(&n.op, n.sort)?, &args)?
                }
            };
            if id.index() as usize != back.len() {
                return Err(Error::InvalidTerm);
            }
            ids.insert(x, id);
            back.push(x);
        }
        Ok((raw, ids[&root], back))
    }
    pub(super) fn import_raw(
        &mut self,
        raw: &RawExprArena,
        roots: &[p::ExprId],
        map: &mut HashMap<p::ExprId, X>,
        owner: Option<Ownership>,
    ) -> Result<()> {
        for id in raw.topological(roots)? {
            if map.contains_key(&id) {
                continue;
            }
            let n = raw.node(id)?;
            let ty = sort(n.sort.solver_sort())?;
            let x = match &n.kind {
                RawKind::Bool(v) => self.bool(*v),
                RawKind::Bv(v) => self.literal(v.width() as u16, v.to_le_bytes())?,
                RawKind::Declaration(name) => {
                    self.var(ty, owner.ok_or(Error::InvalidContext)?, name)
                }
                RawKind::Bound(_) => return Err(Error::IndexCapture),
                RawKind::Apply(op) => self.intern(Expr {
                    sort: ty,
                    op: from_raw(*op)?,
                    args: n.args().iter().map(|a| map[a]).collect(),
                }),
            };
            map.insert(id, x);
        }
        Ok(())
    }
    /// Legacy annotations are proposals for the external predicate only. This
    /// conversion never supplies a transition, a raw origin or a checked fact.
    pub(super) fn template(
        &mut self,
        s: &Terms,
        t: Term,
        bindings: &HashMap<Term, X>,
    ) -> Result<X> {
        use sat_smt::Kind::*;
        let mut local = HashMap::new();
        for id in s.topological(&[t]) {
            if let Some(&x) = bindings.get(&id) {
                local.insert(id, x);
                continue;
            }
            let ty = sort(s.sort(id))?;
            let op = match s.kind(id) {
                Bool(v) => Op::Bool(v),
                Const(_) => {
                    let v = s.bv_value(id).ok_or(Error::InvalidTerm)?;
                    let x = self.literal(s.width(id) as u16, v.to_le_bytes())?;
                    local.insert(id, x);
                    continue;
                }
                Var(_) => return Err(invalid(("unscoped annotation", id))),
                Not => Op::Not,
                And => Op::And,
                Or => Op::Or,
                Xor => Op::Xor,
                Ite => Op::Ite,
                Eq => Op::Eq,
                BvNot => Op::BvNot,
                BvNeg => Op::Neg,
                BvAnd => Op::BvAnd,
                BvOr => Op::BvOr,
                BvXor => Op::BvXor,
                BvAdd => Op::Add,
                BvSub => Op::Sub,
                BvMul => Op::Mul,
                BvUdiv => Op::Udiv,
                BvSdiv => Op::Sdiv,
                BvUrem => Op::Urem,
                BvSrem => Op::Srem,
                BvShl => Op::Shl,
                BvLshr => Op::Lshr,
                BvAshr => Op::Ashr,
                BvUlt => Op::Ult,
                BvSlt => Op::Slt,
                Concat => Op::Concat,
                Extract { hi, lo } => Op::Extract {
                    high: hi as u16,
                    low: lo as u16,
                },
                SignExt(n) => Op::SignExtend(n as u16),
                Select => Op::Select,
                Store => Op::Store,
                ConstArray => Op::ConstArray,
                other @ (BvSmod
                | BvRol
                | BvRor
                | RomArray { .. }
                | Apply(_)
                | RomRead { .. }
                | Fp(_)) => return Err(invalid(other)),
            };
            let args = s.args(id).iter().map(|a| local[a]).collect();
            let x = self.intern(Expr { sort: ty, op, args });
            local.insert(id, x);
        }
        Ok(local[&t])
    }
}
