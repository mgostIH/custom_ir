//! A call opens its output binders only in the continuation. Bindings are
//! inert data; resolve and validate the entire list before installing any slot.

use super::{
    CheckedSummary, DeclId, Error, ExprId, GhostRole, LiveExpr, Procedure, RawExprArena, RawSort,
    State, Term, Terms, logic,
    witness::{sort, visible},
};
use ir_core::ast::{self, BlockId};
use std::collections::BTreeSet;

impl LiveExpr {
    /// A constant predicate belongs to the arena that created it.
    pub fn boolean(s: &mut Terms, value: bool) -> Self {
        let term = s.bool_val(value);
        Self::new(s, term)
    }

    /// Build a compound expression from typed raw syntax and already-qualified
    /// state inputs. Both raw declarations and solver operands keep their owners.
    pub fn from_raw(
        s: &mut Terms,
        raw: &RawExprArena,
        root: ExprId,
        inputs: &[(DeclId, LiveExpr)],
    ) -> Result<Self, Error> {
        let bindings = inputs
            .iter()
            .map(|&(id, value)| Ok((id, value.term(s)?)))
            .collect::<Result<Vec<_>, Error>>()?;
        let lowered = raw.lower_bound(s, raw.topological(&[root])?, &bindings)?;
        Ok(Self::new(s, lowered.term(s, root)?))
    }
}

#[derive(Clone, Debug)]
enum Actual {
    Slot(String),
    Expression(LiveExpr),
}

/// Lists, not overwriting maps: a duplicate is an error even if identical.
#[derive(Clone, Debug, Default)]
pub struct CallBinding {
    imports: Vec<(String, Actual)>,
    exports: Vec<(String, String, RawSort)>,
}

impl CallBinding {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn import(mut self, parameter: impl Into<String>, slot: impl Into<String>) -> Self {
        self.imports
            .push((parameter.into(), Actual::Slot(slot.into())));
        self
    }

    /// Expression over the site's template, interpreted after its original
    /// instructions and before the call. Immutable entry inputs stay frozen.
    pub fn import_expr(
        mut self,
        s: &Terms,
        parameter: impl Into<String>,
        value: LiveExpr,
    ) -> Result<Self, Error> {
        value.term(s)?;
        self.imports
            .push((parameter.into(), Actual::Expression(value)));
        Ok(self)
    }

    /// Declare a new read-only caller slot. It may not shadow a local,
    /// another invocation, an imported parameter or a point assignment.
    pub fn export(
        mut self,
        export: impl Into<String>,
        target: impl Into<String>,
        sort: RawSort,
    ) -> Self {
        self.exports.push((export.into(), target.into(), sort));
        self
    }

    pub(super) fn validate(
        &self,
        s: &Terms,
        plan: &Procedure<'_>,
        site: BlockId,
        callee: &CheckedSummary,
    ) -> Result<(), Error> {
        let env = callee.witnesses();
        let mut seen = BTreeSet::new();
        for (name, actual) in &self.imports {
            let parameter = env
                .imports()
                .get(name)
                .ok_or_else(|| Error::InvalidGhost(name.clone()))?;
            let actual_sort = match actual {
                Actual::Slot(slot) => {
                    if let Some(&(source, ty)) = plan.witnesses.targets.get(slot) {
                        if !visible(plan.program, source, site) {
                            return Err(Error::InvalidGhost(slot.clone()));
                        }
                        ty
                    } else {
                        s.sort(plan.entry.ghost(slot)?)
                    }
                }
                Actual::Expression(expr) => {
                    let term = expr.term(s)?;
                    let mut scope = plan.entry.variables(s);
                    if let Some(p) = plan.points.get(&site) {
                        scope.extend(p.state.variables(s));
                    }
                    logic::validate(s, &[term], Some(&scope))?;
                    s.sort(term)
                }
            };
            if !seen.insert(name) || parameter.sort != actual_sort {
                return Err(Error::InvalidGhost(name.clone()));
            }
        }
        if let Some(missing) = env.imports().keys().find(|k| !seen.contains(k)) {
            return Err(Error::InvalidGhost(missing.clone()));
        }
        seen.clear();
        let mut targets = BTreeSet::new();
        for (name, target, ty) in &self.exports {
            let export = env
                .exports()
                .get(name)
                .ok_or_else(|| Error::InvalidGhost(name.clone()))?;
            plan.preflight_ghost(target)?;
            if !seen.insert(name) || !targets.insert(target) || export.sort != sort(*ty) {
                return Err(Error::InvalidGhost(target.clone()));
            }
        }
        if let Some(missing) = env.exports().keys().find(|k| !seen.contains(k)) {
            return Err(Error::InvalidGhost(missing.clone()));
        }
        Ok(())
    }
}

/// Read-only view of an invocation's bound import argument.
#[derive(Clone, Copy, Debug)]
pub enum ImportActual<'a> {
    Slot(&'a str),
    Expression(LiveExpr),
}

/// Exposed only by a sealed summary, keyed by the original call block.
#[derive(Clone, Debug)]
pub struct CheckedInvocation {
    pub(super) callee: CheckedSummary,
    binding: CallBinding,
}

impl CheckedInvocation {
    pub fn callee(&self) -> &CheckedSummary {
        &self.callee
    }
    pub fn imports(&self) -> impl Iterator<Item = (&str, ImportActual<'_>)> {
        self.binding.imports.iter().map(|(name, actual)| {
            let value = match actual {
                Actual::Slot(slot) => ImportActual::Slot(slot.as_str()),
                Actual::Expression(expr) => ImportActual::Expression(*expr),
            };
            (name.as_str(), value)
        })
    }
    pub fn targets(&self) -> impl Iterator<Item = (&str, &str)> {
        self.binding
            .exports
            .iter()
            .map(|(name, target, _)| (name.as_str(), target.as_str()))
    }

    pub(super) fn plain(callee: &CheckedSummary) -> Result<Self, Error> {
        let env = callee.witnesses();
        if let Some(missing) = env.imports().keys().chain(env.exports().keys()).next() {
            return Err(Error::InvalidGhost(missing.clone()));
        }
        Ok(Self {
            callee: callee.clone(),
            binding: CallBinding::new(),
        })
    }

    pub(super) fn inputs(
        &self,
        s: &mut Terms,
        point: Option<&super::Point>,
        input: &State,
        pairs: &mut Vec<(Term, Term)>,
    ) -> Result<(), Error> {
        let mut actuals = None;
        for (name, expr) in &self.binding.imports {
            let term = match expr {
                Actual::Slot(slot) => input.ghost(slot)?,
                Actual::Expression(value) => {
                    let root = value.term(s)?;
                    if let Some(point) = point {
                        let substitutions = match &actuals {
                            Some(prior) => prior,
                            None => actuals.insert(point.state.pairs(input)?),
                        };
                        s.substitute_pairs(&[root], substitutions)[0]
                    } else {
                        root
                    }
                }
            };
            pairs.push((self.callee.entry().ghost(name)?, term));
        }
        Ok(())
    }

    pub(super) fn open(&self, output: &State, caller: &mut State) -> Result<(), Error> {
        for (name, target) in self.targets() {
            let source = &self.callee.witnesses().exports()[name].source;
            caller.ghosts.open(target, output.ghost(source)?)?;
        }
        Ok(())
    }

    pub(super) fn storage_bytes(&self) -> usize {
        self.binding.imports.capacity() * size_of::<(String, Actual)>()
            + self.binding.exports.capacity() * size_of::<(String, String, RawSort)>()
            + self
                .binding
                .imports
                .iter()
                .map(|(n, a)| {
                    n.capacity()
                        + match a {
                            Actual::Slot(slot) => slot.capacity(),
                            Actual::Expression(_) => 0,
                        }
                })
                .sum::<usize>()
            + self
                .binding
                .exports
                .iter()
                .map(|(a, b, _)| a.capacity() + b.capacity())
                .sum::<usize>()
    }
}

impl Procedure<'_> {
    pub fn call_with(
        &mut self,
        s: &mut Terms,
        site: BlockId,
        callee: &CheckedSummary,
        binding: CallBinding,
    ) -> Result<(), Error> {
        self.arena(s)?;
        self.validate_call(site, callee)?;
        // Validate owners before even reading a point's expression scope.
        for (&block, p) in self.points.iter() {
            self.validate_point(block, p)?;
        }
        binding.validate(s, self, site, callee)?;
        let body = self.program.original();
        let at_exit = body.reverse_postorder().iter().all(|&b| {
            !matches!(
                body.function().blocks[b.0 as usize].term,
                ast::Term::Return(_) | ast::Term::IndirectJump { .. }
            ) || visible(self.program, site, b)
        });
        for (_, name, ty) in &binding.exports {
            let ty = sort(*ty);
            self.witnesses.targets.insert(name.clone(), (site, ty));
            if at_exit {
                self.exit.ghosts.insert_vacant(
                    name.clone(),
                    s.declare(&format!("exit.witness.{name}"), ty),
                    GhostRole::Exported,
                );
            }
            for (&block, p) in std::sync::Arc::make_mut(&mut self.points) {
                if visible(self.program, site, block) {
                    p.state.ghosts.insert_vacant(
                        name.clone(),
                        s.declare(&format!("bb{}.witness.{name}", block.0), ty),
                        GhostRole::Exported,
                    );
                }
            }
        }
        self.calls.insert(
            site,
            CheckedInvocation {
                callee: callee.clone(),
                binding,
            },
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        proof::Solver,
        receipt::{MachineKind, Program},
    };
    use ir_core::{ast::ContextId, provenance::Address};

    fn program(pc: u64, ir: &str) -> Result<Program, Error> {
        let kind = MachineKind::X86SysVElf64;
        Program::supplied(
            Address {
                context: ContextId(0),
                pc,
            },
            kind,
            kind.target().abi(),
            ir_core::text::parse(ir).map_err(Error::Unsupported)?,
        )
        .map_err(Error::Unsupported)
    }

    #[test]
    fn restored_owners_do_not_authorize_a_stale_continuation_slot() -> Result<(), Error> {
        let mut s = Solver::new();
        let body = program(
            64,
            "fn @caller() -> () { entry: call 0:bv32, 32:bv64, next
            next: jump done
            done: ret }",
        )?;
        let leaf = program(32, "fn @leaf() -> () { entry: ret }")?;
        let mut callee = Procedure::new(&mut s, &leaf)?;
        let one = s.bv_u64(1, 64);
        for name in ["first", "last"] {
            callee.ghost(&mut s, name, one)?;
            callee.export(&s, name, name)?;
        }
        let summary = callee.check(&mut s, 1)?;
        let mut a = Procedure::new(&mut s, &body)?;
        let mut b = Procedure::new(&mut s, &body)?;
        let next = BlockId(1);
        let done = BlockId(2);
        a.point(&mut s, next)?;
        std::mem::swap(a.point(&mut s, done)?, b.point(&mut s, done)?);
        assert_eq!(b.ghost(&mut s, "x", one), Err(Error::InvalidCut(2)));
        // Recreate the stale template that used to survive swapping back.
        // Public lookup now refuses to lend either displaced point.
        let displaced = std::sync::Arc::make_mut(&mut b.points)
            .get_mut(&done)
            .expect("displaced point");
        displaced.state.ghosts.insert("x".into(), one)?;
        std::mem::swap(
            std::sync::Arc::make_mut(&mut a.points)
                .get_mut(&done)
                .expect("holder"),
            displaced,
        );
        let word = RawSort::bv(64)?;
        let binding = CallBinding::new()
            .export("first", "y", word)
            .export("last", "x", word);
        let before = s.len();
        assert_eq!(
            a.call_with(&mut s, BlockId(0), &summary, binding),
            Err(Error::InvalidGhost("x".into()))
        );
        assert_eq!(before, s.len());
        assert!(a.calls.is_empty());
        assert!(a.witnesses.targets.is_empty());
        assert!(a.exit().ghosts().slots().is_empty());
        assert!(a.point(&mut s, next)?.state().ghosts().slots().is_empty());
        let last = a.point(&mut s, done)?.state();
        assert_eq!(last.ghost("x")?, one);
        assert!(last.ghost("y").is_err());
        Ok(())
    }

    #[test]
    fn a_local_assignment_cannot_write_an_immutable_live_destination() -> Result<(), Error> {
        let mut s = Solver::new();
        let body = program(16, "fn @idle() -> () { entry: ret }")?;
        let mut p = Procedure::new(&mut s, &body)?;
        let zero = s.bv_zero(64);
        let one = s.bv_u64(1, 64);
        p.ghost(&mut s, "first", zero)?;
        p.ghost(&mut s, "last", zero)?;
        let before = p.entry().clone();
        let point = p.point(&mut s, BlockId(0))?;
        point.update(0, "first", one)?;
        point.update(0, "last", one)?;
        for role in [GhostRole::Imported, GhostRole::Exported] {
            let mut other = Procedure::new(&mut s, &body)?;
            other.ghost(&mut s, "first", zero)?;
            other.entry.ghosts.insert_role("last".into(), zero, role)?;
            let mut live = other.entry;
            assert_eq!(
                point.apply(&mut s, &before, 0, &mut live),
                Err(Error::InvalidGhost("last".into()))
            );
            assert_eq!(live.ghost("first")?, zero);
            assert_eq!(live.ghost("last")?, zero);
        }
        Ok(())
    }
}
