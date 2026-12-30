//! Compatibility with finite certificates produced from interned Terms.
//! RawTerms never instantiates this table. Only skipped identity operations
//! and strict comparisons of the same (possibly aliased) operands share.
use super::{Encoder, bit_width};
use crate::error::{ErrorLocation, Result};
use crate::{CheckerBudget, Expr, ExprId, Op, TypedDag};
use std::collections::BTreeMap;

pub(super) struct Sharing {
    declarations: Vec<Option<u32>>,
    representative: Vec<u32>,
    strict: BTreeMap<(bool, u32, u32), i32>,
}

impl Sharing {
    pub(super) fn new(
        dag: &TypedDag<'_>,
        budget: &mut CheckerBudget,
        at: ErrorLocation,
    ) -> Result<Self> {
        Ok(Self {
            declarations: budget.filled(dag.declarations.len(), None, at)?,
            representative: budget.filled(dag.nodes.len(), 0, at)?,
            strict: BTreeMap::new(),
        })
    }

    pub(super) fn visit(&mut self, dag: &TypedDag<'_>, id: ExprId, node: &Expr) {
        let alias = if let Op::Var(d) = node.op {
            *self.declarations[d.0 as usize].get_or_insert(id.0)
        } else if matches!(node.op, Op::ZeroExtend(0) | Op::SignExtend(0))
            || matches!(node.op, Op::Extract { high, low: 0 }
                if bit_width(dag.nodes[node.args[0].0 as usize].sort) == Some(u32::from(high) + 1))
        {
            self.representative[node.args[0].0 as usize]
        } else {
            id.0
        };
        self.representative[id.0 as usize] = alias;
    }

    pub(super) fn less(
        &mut self,
        enc: &mut Encoder<'_>,
        signed: bool,
        operands: [ExprId; 2],
        a: &[i32],
        b: &[i32],
    ) -> Result<i32> {
        let [x, y] = operands.map(|id| self.representative[id.0 as usize]);
        let key = (signed, x, y);
        if let Some(&lit) = self.strict.get(&key) {
            return Ok(lit);
        }
        let lit = enc.less(a, b, signed)?;
        enc.budget.account_bytes(
            if self.strict.len().is_multiple_of(5) {
                336
            } else {
                32
            },
            enc.at,
        )?;
        self.strict.insert(key, lit);
        Ok(lit)
    }
}
