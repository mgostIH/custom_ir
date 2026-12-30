//! Independent theorem-v3 writer. Declaration indices in each wire section
//! are dense, but Var uses the index in the concatenated declaration table.
use super::*;
use crate::proof::export_v2::Wire;

const PROFILE: &[u8] = b"custom-ir-symbolic-theorem-cert-v3r3";

struct Tables {
    declarations: HashMap<ExprId, u32>,
    original: usize,
}

impl Tables {
    fn new(arena: &RawExprArena, prefix: usize) -> Self {
        let mut declarations = HashMap::new();
        let mut original = 0;
        for (id, n) in arena.nodes() {
            if matches!(n.kind, RawKind::Declaration(_)) {
                declarations.insert(id, declarations.len() as u32);
                original += usize::from((id.index() as usize) < prefix);
            }
        }
        Self {
            declarations,
            original,
        }
    }

    fn decls(&self, out: &mut Wire, arena: &RawExprArena, proof: bool) {
        let n = if proof {
            self.declarations.len() - self.original
        } else {
            self.original
        };
        out.section(n, |w| {
            let mut slot = 0;
            for (id, node) in arena.nodes() {
                let RawKind::Declaration(name) = &node.kind else {
                    continue;
                };
                if (self.declarations[&id] as usize >= self.original) != proof {
                    continue;
                }
                w.count(slot);
                slot += 1;
                w.tag(if proof { 4 } else { 0 });
                sort(w, node.sort);
                w.count(name.len());
                w.0.extend_from_slice(name.as_bytes());
            }
        });
    }

    fn expr(&self, w: &mut Wire, id: ExprId, n: &crate::proof::RawNode) {
        sort(w, n.sort);
        match &n.kind {
            RawKind::Declaration(_) => {
                w.tag(3);
                w.uint(self.declarations[&id]);
            }
            RawKind::Bool(v) => w.tag(u8::from(*v)),
            RawKind::Bv(v) => {
                w.tag(2);
                w.0.extend(
                    v.limbs()
                        .iter()
                        .flat_map(|x| x.to_le_bytes())
                        .take(v.width().div_ceil(8) as usize),
                );
            }
            RawKind::Bound(_) => unreachable!("rejected by Statement"),
            RawKind::Apply(op) => {
                use RawOp::*;
                let tag = match op {
                    Not => 4,
                    And => 5,
                    Or => 6,
                    Xor => 7,
                    Implies => 8,
                    Eq => 9,
                    Ite => 10,
                    BvNot => 11,
                    BvNeg => 12,
                    BvAnd => 13,
                    BvOr => 14,
                    BvXor => 15,
                    Add => 16,
                    Sub => 17,
                    Mul => 18,
                    UDiv => 19,
                    URem => 20,
                    SDiv => 21,
                    SRem => 22,
                    Shl => 23,
                    LShr => 24,
                    AShr => 25,
                    Ult => 26,
                    Ule => 27,
                    Slt => 28,
                    Sle => 29,
                    Concat => 30,
                    Extract { .. } => 31,
                    Zext(_) => 32,
                    Sext(_) => 33,
                    Select => 34,
                    Store => 35,
                    ConstArray(_) => 36,
                    Rol | Ror => unreachable!("rejected by Statement"),
                };
                w.tag(tag);
                if let Extract { hi, lo } = *op {
                    w.uint(hi.into());
                    w.uint(lo.into());
                }
                if let Zext(k) | Sext(k) = *op {
                    w.uint(k.into());
                }
            }
        }
        w.count(n.args().len());
        for a in n.args() {
            w.uint(a.index());
        }
    }

    fn statement(&self, s: &Statement, prefix: usize) -> Vec<u8> {
        let mut w = Wire::default();
        w.tag(u8::from(s.profile == LratProfile::RupRat));
        w.count(0); // namespaces
        self.decls(&mut w, &s.arena, false);
        w.section(prefix, |e| {
            for (id, n) in s.arena.nodes().take(prefix) {
                e.uint(id.index());
                self.expr(e, id, n);
            }
        });
        w.count(0); // procedures
        w.tag(0); // Goal::Equation
        w.uint(s.left.index());
        w.uint(s.right.index());
        w.count(0); // machine contracts
        w.count(0); // symbolic contracts
        w.0
    }
}

fn sort(w: &mut Wire, s: RawSort) {
    match s {
        RawSort::Bool => w.tag(0),
        RawSort::Bv(n) => {
            w.tag(1);
            w.uint(n.get().into());
        }
        RawSort::Array { index, value } => {
            w.tag(2);
            w.uint(index.get().into());
            w.uint(value.get().into());
        }
    }
}

impl Statement {
    pub fn expected(&self) -> Vec<u8> {
        let n = self.arena.nodes().len();
        Tables::new(&self.arena, n).statement(self, n)
    }
}

impl Proof {
    pub fn encode(&self) -> Vec<u8> {
        let arena = &self.statement.arena;
        let tables = Tables::new(arena, self.prefix);
        let mut w = Wire(PROFILE.to_vec());
        let expected = tables.statement(&self.statement, self.prefix);
        w.count(expected.len());
        w.0.extend_from_slice(&expected);
        tables.decls(&mut w, arena, true);
        w.count(arena.nodes().len() - self.prefix);
        for (id, n) in arena.nodes().skip(self.prefix) {
            tables.expr(&mut w, id, n);
        }
        w.section(1, |c| {
            c.uint(0);
            c.tag(0);
        }); // ROOT
        let reductions = self.witnesses.len() + usize::from(self.abstraction.is_some());
        let count = self.lemmas.len() + 2 * reductions + 1;
        w.section(count, |p| {
            for (i, l) in self.lemmas.iter().enumerate() {
                p.count(i);
                p.tag(if l.op() == RawOp::Eq { 0 } else { 2 });
                p.uint(0);
                p.uint(l.left.index());
                p.uint(l.right.index());
                p.tag(25);
                p.tag(match l.rule {
                    ArrayRule::ReadOverWrite => 0,
                    ArrayRule::Constant => 1,
                    ArrayRule::Conditional => 2,
                    ArrayRule::ReadConsistency => 3,
                    ArrayRule::EqInstantiation => 4,
                });
            }
            let mut id = self.lemmas.len();
            for ext in &self.witnesses {
                p.count(id);
                id += 1;
                p.tag(5);
                p.uint(ext.from.index());
                p.uint(ext.to.index());
                p.tag(25);
                p.tag(5);
                p.uint(ext.left.index());
                p.uint(ext.right.index());
                p.uint(tables.declarations[&ext.fresh]);
            }
            if let Some(abs) = &self.abstraction {
                p.count(id);
                id += 1;
                p.tag(5);
                p.uint(abs.from.index());
                p.uint(abs.to.index());
                p.tag(25);
                p.tag(6);
                p.count(abs.replacements.len());
                for &(x, fresh) in &abs.replacements {
                    p.uint(x.index());
                    p.uint(tables.declarations[&fresh]);
                }
                p.count(self.lemmas.len());
                for i in 0..self.lemmas.len() {
                    p.count(i);
                }
            }
            p.count(id);
            p.tag(6);
            p.uint(self.residual.index());
            p.tag(29);
            p.tag(u8::from(self.split_top_and));
            p.count(self.slr1.len());
            p.0.extend_from_slice(&self.slr1);
            for (i, from) in self
                .witnesses
                .iter()
                .map(|w| w.from)
                .chain(self.abstraction.iter().map(|a| a.from))
                .rev()
                .enumerate()
            {
                p.count(id + 1);
                p.tag(6);
                p.uint(from.index());
                p.tag(22);
                p.count(self.lemmas.len() + reductions - 1 - i);
                p.count(id);
                id += 1;
            }
        });
        w.count(0); // transfer proofs
        w.count(0); // scoped derivations
        w.tag(0); // no product
        w.count(0); // inductions
        w.tag(1);
        w.count(count - 1);
        w.0
    }
}
