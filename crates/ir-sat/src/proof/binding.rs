//! A call opens its output binders only in the continuation. Bindings are
//! inert data; resolve and validate the entire list before installing any slot.

use super::{
    CheckedSummary, Error, GhostRole, LiveExpr, Procedure, RawSort, State, Term, Terms, logic,
    witness::{sort, visible},
};
use ir_core::ast::{self, BlockId};
use std::collections::BTreeSet;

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
        value: Term,
    ) -> Result<Self, Error> {
        logic::validate(s, &[value], None)?;
        self.imports.push((
            parameter.into(),
            Actual::Expression(LiveExpr::new(s, value)),
        ));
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
            plan.witnesses.unused(plan.entry.ghosts(), target)?;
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
        size_of_val(self.binding.imports.as_slice())
            + size_of_val(self.binding.exports.as_slice())
            + self
                .binding
                .imports
                .iter()
                .map(|(n, a)| {
                    n.len()
                        + match a {
                            Actual::Slot(slot) => slot.len(),
                            Actual::Expression(_) => 0,
                        }
                })
                .sum::<usize>()
            + self
                .targets()
                .map(|(a, b)| a.len() + b.len())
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
        binding.validate(s, self, site, callee)?;
        // Preflight even existing templates (Point is movable by a script).
        for (&block, p) in &self.points {
            self.validate_point(block, p)?;
        }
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
                self.exit.ghosts.insert_role(
                    name.clone(),
                    s.declare(&format!("exit.witness.{name}"), ty),
                    GhostRole::Exported,
                )?;
            }
            for (&block, p) in &mut self.points {
                if visible(self.program, site, block) {
                    p.state.ghosts.insert_role(
                        name.clone(),
                        s.declare(&format!("bb{}.witness.{name}", block.0), ty),
                        GhostRole::Exported,
                    )?;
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
