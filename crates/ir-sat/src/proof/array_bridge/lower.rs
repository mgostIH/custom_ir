//! Translate syntax only; never go through the optimizing Terms API. `source`
//! associates each imported position with the exact node it was lowered from.
use super::*;
use sat_smt::proof::{OriginExprId, RawDeclaration, RawNode, RawOp as Op};
use sat_smt::{BvVal, Kind, Sort};

pub(super) struct Lowered {
    pub query: ProofQuery,
    source: Vec<ExprId>,
}

impl Lowered {
    pub fn source(&self, id: OriginExprId) -> Result<ExprId, Error> {
        self.query
            .raw_node_id(id)
            .and_then(|pos| self.source.get(pos as usize))
            .copied()
            .ok_or(Error::InvalidTerm)
    }

    pub fn new(arena: &RawExprArena, roots: &[ExprId], pure: bool) -> Result<Self, Error> {
        let mut declarations = Vec::new();
        let mut nodes = Vec::new();
        let mut source = Vec::new();
        let mut ids = HashMap::new();
        let mut profile = ProofProfile {
            require_original: true,
            ..ProofProfile::default()
        };
        // A path residual budgets the *sum* of the canonical clause arena,
        // binary DRAT and SLR1. Do not spend the elaborator's output allowance
        // a second time on the two intermediate representations.
        if pure {
            profile.max_evidence_bytes = 256 << 20;
            profile.max_proof_ticks = 16_000_000_000;
        }
        for id in arena.topological(roots)? {
            let node = arena.node(id)?;
            let sort = node.sort.solver_sort();
            if pure && sort.is_array() {
                return Err(Error::InvalidTerm);
            }
            let mut args: Vec<_> = node.args().iter().map(|a| ids[a]).collect();
            let mut emit = |sort, op, args: Vec<u32>| -> Result<u32, Error> {
                if nodes.len() >= profile.max_origin_nodes {
                    return Err(Error::Unsupported("raw proof node budget".into()));
                }
                let pos = nodes.len() as u32;
                nodes.push(RawNode {
                    sort,
                    op,
                    args: args.into_boxed_slice(),
                });
                source.push(id);
                Ok(pos)
            };
            let op = match &node.kind {
                RawKind::Declaration(name) => {
                    declarations.push(RawDeclaration {
                        id: id.index(),
                        name: Some(name.as_str().into()),
                        sort,
                    });
                    Op::Variable(id.index())
                }
                RawKind::Bound(_) => return Err(Error::InvalidContext),
                RawKind::Bool(v) => Op::Builtin(Kind::Bool(*v)),
                RawKind::Bv(v) => Op::Constant(v.clone()),
                RawKind::Apply(op) => {
                    use RawOp::*;
                    Op::Builtin(match *op {
                        Not => Kind::Not,
                        And => Kind::And,
                        Or => Kind::Or,
                        Xor => Kind::Xor,
                        Implies => {
                            args[0] = emit(Sort::Bool, Op::Builtin(Kind::Not), vec![args[0]])?;
                            Kind::Or
                        }
                        Eq => Kind::Eq,
                        Ite => Kind::Ite,
                        BvNot => Kind::BvNot,
                        BvNeg => Kind::BvNeg,
                        BvAnd => Kind::BvAnd,
                        BvOr => Kind::BvOr,
                        BvXor => Kind::BvXor,
                        Add => Kind::BvAdd,
                        Sub => Kind::BvSub,
                        Mul => Kind::BvMul,
                        Shl => Kind::BvShl,
                        LShr => Kind::BvLshr,
                        AShr => Kind::BvAshr,
                        Ult => Kind::BvUlt,
                        Slt => Kind::BvSlt,
                        Ule | Sle => {
                            let strict = if *op == Ule { Kind::BvUlt } else { Kind::BvSlt };
                            args.reverse();
                            args = vec![emit(Sort::Bool, Op::Builtin(strict), args)?];
                            Kind::Not
                        }
                        Concat => Kind::Concat,
                        Extract { hi, lo } => Kind::Extract {
                            hi: hi.into(),
                            lo: lo.into(),
                        },
                        Zext(0) => Kind::SignExt(0),
                        Zext(k) => {
                            let zero = emit(
                                Sort::BitVec(k.into()),
                                Op::Constant(BvVal::zero(k.into())),
                                vec![],
                            )?;
                            args.insert(0, zero);
                            Kind::Concat
                        }
                        Sext(k) => Kind::SignExt(k.into()),
                        Select => Kind::Select,
                        Store => Kind::Store,
                        ConstArray(_) => Kind::ConstArray,
                        UDiv | URem | SDiv | SRem | Rol | Ror => {
                            return Err(Error::Unsupported(format!("canonical raw proof: {op:?}")));
                        }
                    })
                }
            };
            ids.insert(id, emit(sort, op, args)?);
        }
        let roots: Vec<_> = roots.iter().map(|id| ids[id]).collect();
        let query = ProofQuery::from_raw(declarations, nodes, &roots, &[], &[], profile)
            .map_err(|e| Error::Unsupported(format!("raw proof query: {e:?}")))?;
        Ok(Self { query, source })
    }

    /// A SAT residual can request refinements, never a source counterexample.
    /// Group equal concrete addresses in one pass rather than constructing
    /// every possible read pair. No solver literal ID enters the certificate.
    pub fn collisions(
        &self,
        model: &sat_types::Model,
        reads: &[Read],
        images: &HashMap<ExprId, ExprId>,
    ) -> Result<Vec<(Read, Read)>, Error> {
        let canonical = self
            .query
            .canonical_cnf()
            .map_err(|e| Error::Unsupported(format!("probe CNF: {e:?}")))?;
        let mut terms = HashMap::new();
        for &id in self
            .query
            .expressions()
            .iter()
            .flat_map(|node| node.args.iter())
            .chain(self.query.assertions())
        {
            let src = self.source(id)?;
            // Desugaring may insert extra nodes before the actual result.
            terms
                .entry(src)
                .and_modify(|old: &mut OriginExprId| {
                    if old.index() < id.index() {
                        *old = id;
                    }
                })
                .or_insert(id);
        }
        let value = |x: ExprId| -> Result<Vec<bool>, Error> {
            let id = terms.get(&images[&x]).ok_or(Error::InvalidTerm)?;
            canonical
                .bits(*id)
                .ok_or(Error::InvalidTerm)?
                .iter()
                .map(|&bit| model.lit_value(bit).ok_or(Error::InvalidTerm))
                .collect()
        };
        let mut groups = HashMap::new();
        let mut conflicts = Vec::new();
        for &read in reads {
            let key = (read.array, value(read.index)?);
            let word = value(read.term)?;
            if let Some((old, first)) = groups.get(&key) {
                if old != &word {
                    conflicts.push((*first, read));
                }
            } else {
                groups.insert(key, (word, read));
            }
        }
        Ok(conflicts)
    }
}
