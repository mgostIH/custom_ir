//! Immutable lexical scopes. Ordinary uses weaken down the tree; only explicit
//! discharge rules can move a result back to its direct parent.
use crate::error::{ErrorLocation, Result, Section};
use crate::{
    CheckerBudget, DeclId, ExprId, Judgment, Op, Ownership, ProofId, ProofNode, Sort, TypedDag,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ContextId(pub u32);

pub(crate) const ROOT: ContextId = ContextId(0);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ContextNode {
    Root,
    Assume {
        parent: ContextId,
        proposition: ExprId,
    },
    Introduce {
        parent: ContextId,
        declaration: DeclId,
    },
    Derived {
        parent: ContextId,
        proposition: ExprId,
        proof: ProofId,
    },
    OpenWitness {
        parent: ContextId,
        declaration: DeclId,
        theorem: ProofId,
    },
}

impl ContextNode {
    pub(crate) fn parent(self) -> Option<ContextId> {
        match self {
            Self::Root => None,
            Self::Assume { parent, .. }
            | Self::Introduce { parent, .. }
            | Self::Derived { parent, .. }
            | Self::OpenWitness { parent, .. } => Some(parent),
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Scope {
    enter: usize,
    exit: usize,
    first_child: Option<usize>,
    next_sibling: Option<usize>,
    // All proofs up to (but excluding) this index must have been checked
    // before the scope can be used, including inherited proof dependencies.
    required_steps: usize,
    inside_witness: bool,
}

pub struct ContextTree<'a> {
    pub(crate) nodes: &'a [ContextNode],
    scopes: Vec<Scope>,
    // Deepest lexical binding required by each expression, including children.
    required_scope: Vec<ContextId>,
}

impl<'a> ContextTree<'a> {
    pub fn check(
        dag: &TypedDag<'_>,
        nodes: &'a [ContextNode],
        proofs: &[ProofNode],
        budget: &mut CheckerBudget,
    ) -> Result<Self> {
        let at = ErrorLocation::new(Section::Contexts);
        if nodes.len() > budget.limits.max_contexts {
            return Err(at.exceeded("context limit"));
        }
        if nodes.first() != Some(&ContextNode::Root) {
            return Err(at.malformed("context zero must be the root"));
        }
        let mut scopes = budget.filled(nodes.len(), Scope::default(), at)?;
        let mut owners = budget.filled(dag.declarations.len(), ROOT, at)?;
        for (i, &node) in nodes.iter().enumerate().skip(1) {
            let at = ErrorLocation::record(Section::Contexts, i);
            let parent = node
                .parent()
                .ok_or_else(|| at.malformed("duplicate root"))?
                .0 as usize;
            if parent >= i {
                return Err(at.malformed("cyclic or forward context parent"));
            }
            let mut scope = Scope {
                next_sibling: scopes[parent].first_child.replace(i),
                required_steps: scopes[parent].required_steps,
                inside_witness: scopes[parent].inside_witness,
                ..Scope::default()
            };
            if let ContextNode::Introduce { declaration, .. }
            | ContextNode::OpenWitness { declaration, .. } = node
            {
                let kind = if matches!(node, ContextNode::OpenWitness { .. }) {
                    scope.inside_witness = true;
                    Ownership::Witness
                } else {
                    Ownership::Local
                };
                if dag.decl(declaration, at)?.ownership != kind
                    || owners[declaration.0 as usize] != ROOT
                {
                    return Err(at.invalid("wrong ownership or duplicate introduction"));
                }
                owners[declaration.0 as usize] =
                    ContextId(u32::try_from(i).map_err(|_| at.malformed("context ID overflow"))?);
            }
            if let ContextNode::Derived { proof, .. }
            | ContextNode::OpenWitness { theorem: proof, .. } = node
            {
                let index = proof.0 as usize;
                if index >= proofs.len() {
                    return Err(at.malformed("unknown context proof"));
                }
                scope.required_steps = scope.required_steps.max(index + 1);
            }
            scopes[i] = scope;
        }

        // Iterative DFS. Parent links are the return stack, so even a chain as
        // deep as the input has constant call-stack usage.
        let (mut current, mut clock) = (0, 0);
        loop {
            scopes[current].enter = clock;
            clock += 1;
            if let Some(child) = scopes[current].first_child {
                current = child;
                continue;
            }
            loop {
                scopes[current].exit = clock;
                if let Some(next) = scopes[current].next_sibling {
                    current = next;
                    break;
                }
                let Some(parent) = nodes[current].parent() else {
                    break;
                };
                current = parent.0 as usize;
            }
            if current == 0 {
                break;
            }
        }
        let mut tree = Self {
            nodes,
            scopes,
            required_scope: budget.reserve(dag.nodes.len(), at)?,
        };
        for (i, expr) in dag.nodes.iter().enumerate() {
            let at = ErrorLocation::record(Section::Expressions, i);
            let mut required = ROOT;
            if let Op::Var(d) = expr.op {
                required = owners[d.0 as usize];
                if required == ROOT
                    && matches!(
                        dag.declarations[d.0 as usize].ownership,
                        Ownership::Local | Ownership::Witness
                    )
                {
                    return Err(at.invalid("unbound local or witness"));
                }
            }
            for child in &expr.args {
                let other = tree.required_scope[child.0 as usize];
                if tree.is_ancestor(required, other) {
                    required = other;
                } else if !tree.is_ancestor(other, required) {
                    return Err(at.invalid("expression crosses sibling bindings"));
                }
            }
            tree.required_scope.push(required);
        }
        for (i, &node) in nodes.iter().enumerate() {
            let at = ErrorLocation::record(Section::Contexts, i);
            if let ContextNode::Assume {
                parent,
                proposition,
            }
            | ContextNode::Derived {
                parent,
                proposition,
                ..
            } = node
            {
                if dag.expr(proposition, at)?.sort != Sort::Bool {
                    return Err(at.malformed("expected Boolean context proposition"));
                }
                tree.visible(proposition, parent, at)?;
            }
            if let ContextNode::Derived {
                parent,
                proposition,
                proof,
            } = node
            {
                let Judgment::TermEq { ctx, lhs, rhs } = proofs[proof.0 as usize].conclusion else {
                    return Err(at.invalid("derived context requires a proved proposition"));
                };
                if !tree.is_ancestor(ctx, parent) || !establishes(dag, proposition, lhs, rhs, at)? {
                    return Err(at.invalid("derived fact not established in parent"));
                }
            }
            if let ContextNode::OpenWitness {
                declaration,
                theorem,
                ..
            } = node
                && !matches!(proofs[theorem.0 as usize].conclusion, Judgment::DefExt { fresh, .. } if fresh == declaration)
            {
                return Err(at.invalid("witness requires its defining theorem"));
            }
        }
        Ok(tree)
    }

    pub fn is_ancestor(&self, ancestor: ContextId, descendant: ContextId) -> bool {
        let (Some(a), Some(d)) = (
            self.scopes.get(ancestor.0 as usize),
            self.scopes.get(descendant.0 as usize),
        ) else {
            return false;
        };
        a.enter <= d.enter && d.enter < a.exit
    }

    pub(crate) fn available(&self, ctx: ContextId, step: usize, at: ErrorLocation) -> Result<()> {
        let scope = self
            .scopes
            .get(ctx.0 as usize)
            .ok_or_else(|| at.malformed("unknown context"))?;
        if scope.required_steps > step {
            return Err(at.invalid("context depends on current or later proof"));
        }
        Ok(())
    }

    pub(crate) fn inside_witness(&self, ctx: ContextId) -> bool {
        self.scopes[ctx.0 as usize].inside_witness
    }

    pub(crate) fn visible(&self, expr: ExprId, ctx: ContextId, at: ErrorLocation) -> Result<()> {
        let required = self
            .required_scope
            .get(expr.0 as usize)
            .ok_or_else(|| at.malformed("unknown expression"))?;
        if !self.is_ancestor(*required, ctx) {
            return Err(at.invalid("local or witness escapes its scope"));
        }
        Ok(())
    }
}

/// Theorem scopes are not core-proof contexts. A root-valid SAT extension
/// or local lemma must never confer permission to mention its declarations
/// in a phase, public contract, or unrelated invocation.
impl crate::theorem_v2::Kernel<'_> {
    pub(crate) fn scoped(
        &mut self,
        roots: impl IntoIterator<Item = ExprId>,
        locals: &[DeclId],
        inputs: bool,
    ) -> Result<()> {
        let mut pending = Vec::new();
        for root in roots {
            self.expr(root)?;
            self.budget.push(&mut pending, root, self.at)?;
        }
        let Some(max) = pending.iter().map(|x| x.0).max() else {
            return Ok(());
        };
        let mut seen = self.budget.filled(max as usize + 1, false, self.at)?;
        while let Some(x) = pending.pop() {
            if std::mem::replace(&mut seen[x.0 as usize], true) {
                continue;
            }
            let e = self.expr(x)?;
            if let Op::Var(d) = e.op {
                self.budget.charge(locals.len(), self.at)?;
                if !(locals.contains(&d)
                    || (inputs
                        && self.core.declarations[d.0 as usize].ownership
                            == Ownership::ImmutableFormal))
                {
                    return Err(self.at.invalid("declaration outside lexical scope"));
                }
            }
            self.budget.charge(e.args.len(), self.at)?;
            for &child in &e.args {
                self.budget.push(&mut pending, child, self.at)?;
            }
        }
        Ok(())
    }

    pub(crate) fn fresh_symbol(&mut self, x: ExprId, sort: Sort) -> Result<DeclId> {
        let e = self.expr(x)?;
        let Op::Var(d) = e.op else {
            return Err(self.at.invalid("expected fresh variable"));
        };
        if self.events.is_empty() {
            self.events = self
                .budget
                .filled(self.core.declarations.len(), false, self.at)?;
        }
        if e.sort != sort
            || self.core.declarations[d.0 as usize].ownership != Ownership::Auxiliary
            || std::mem::replace(&mut self.events[d.0 as usize], true)
        {
            return Err(self
                .at
                .invalid("wrong sort, captured or reused eigenvariable or export"));
        }
        Ok(d)
    }
}

// A proposition is represented by p = true, or directly by the two operands
// when p is an equality. No implicit Boolean rewriting is permitted.
pub(crate) fn establishes(
    dag: &TypedDag<'_>,
    proposition: ExprId,
    lhs: ExprId,
    rhs: ExprId,
    at: ErrorLocation,
) -> Result<bool> {
    let p = dag.expr(proposition, at)?;
    Ok(
        (lhs == proposition && dag.expr(rhs, at)?.op == Op::Bool(true))
            || (p.op == Op::Eq && p.args == [lhs, rhs]),
    )
}
