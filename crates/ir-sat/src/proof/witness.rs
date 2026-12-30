//! Logical parameters are immutable entry symbols. An export names an
//! existing local, not a second mutable slot or a free output assumption.

use super::{Error, GhostState, Procedure, RawSort, Sort, Terms};
use crate::receipt::Program;
use ir_core::ast::BlockId;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GhostRole {
    Local,
    Imported,
    /// A caller-side opening of an existential, immutable until the next
    /// execution of its defining edge. The producer updates only its local.
    Exported,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ImportSignature {
    pub sort: Sort,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExportSignature {
    pub source: String,
    pub sort: Sort,
}

#[derive(Clone, Debug, Default)]
pub struct WitnessEnvironment {
    imports: BTreeMap<String, ImportSignature>,
    exports: BTreeMap<String, ExportSignature>,
    pub(super) targets: BTreeMap<String, (BlockId, Sort)>,
}

pub(super) fn sort(raw: RawSort) -> Sort {
    match raw {
        RawSort::Bool => Sort::Bool,
        RawSort::Bv(w) => Sort::BitVec(w.get().into()),
        RawSort::Array { index, value } => Sort::Array {
            index: index.get().into(),
            value: value.get().into(),
        },
    }
}

impl WitnessEnvironment {
    pub fn imports(&self) -> &BTreeMap<String, ImportSignature> {
        &self.imports
    }
    pub fn exports(&self) -> &BTreeMap<String, ExportSignature> {
        &self.exports
    }

    pub(super) fn unused(&self, ghosts: &GhostState, name: &str) -> Result<(), Error> {
        if name.is_empty()
            || self.targets.contains_key(name)
            || ghosts.slots().contains_key(name)
            || self.exports.contains_key(name)
        {
            return Err(Error::InvalidGhost(name.into()));
        }
        Ok(())
    }

    pub(super) fn at_point(
        &self,
        s: &mut Terms,
        program: &Program,
        at: BlockId,
        ghosts: &mut GhostState,
    ) -> Result<(), Error> {
        for (name, &(site, sort)) in &self.targets {
            if visible(program, site, at) {
                ghosts.insert_role(
                    name.clone(),
                    s.declare(&format!("bb{}.witness.{name}", at.0), sort),
                    GhostRole::Exported,
                )?;
            }
        }
        Ok(())
    }

    pub(super) fn storage_bytes(&self) -> usize {
        self.imports.len() * size_of::<(String, ImportSignature)>()
            + self.exports.len() * size_of::<(String, ExportSignature)>()
            + self.targets.len() * size_of::<(String, (BlockId, Sort))>()
            + self
                .imports
                .keys()
                .chain(self.exports.keys())
                .chain(self.targets.keys())
                .map(String::capacity)
                .sum::<usize>()
            + self
                .exports
                .values()
                .map(|e| e.source.capacity())
                .sum::<usize>()
    }
}

/// The sole outgoing arm of a Call is its continuation. Strict block
/// dominance therefore gives the lexical scope of its opened witnesses.
pub(super) fn visible(program: &Program, site: BlockId, at: BlockId) -> bool {
    site != at && program.original().dominates(site, at)
}

impl Procedure<'_> {
    pub fn import(
        &mut self,
        s: &mut Terms,
        name: impl Into<String>,
        parameter: RawSort,
    ) -> Result<(), Error> {
        self.arena(s)?;
        let name = name.into();
        self.preflight_ghost(&name)?;
        let sort = sort(parameter);
        let term = s.declare(&format!("entry.import.{name}"), sort);
        for ghosts in std::iter::once(&mut self.entry.ghosts)
            .chain(std::iter::once(&mut self.exit.ghosts))
            .chain(
                std::sync::Arc::make_mut(&mut self.points)
                    .values_mut()
                    .map(|p| &mut p.state.ghosts),
            )
        {
            ghosts.insert_vacant(name.clone(), term, GhostRole::Imported);
        }
        self.witnesses
            .imports
            .insert(name, ImportSignature { sort });
        Ok(())
    }

    /// Publish the final value of a deterministically initialized local.
    pub fn export(
        &mut self,
        s: &Terms,
        source: &str,
        name: impl Into<String>,
    ) -> Result<(), Error> {
        self.arena(s)?;
        let name = name.into();
        if self.entry.ghosts().role(source)? != GhostRole::Local
            || self.witnesses.exports.values().any(|e| e.source == source)
            || self.witnesses.exports.contains_key(&name)
        {
            return Err(Error::InvalidGhost(source.into()));
        }
        if name != source {
            self.preflight_ghost(&name)?;
        }
        let sort = s.sort(self.exit.ghost(source)?);
        self.witnesses.exports.insert(
            name,
            ExportSignature {
                source: source.into(),
                sort,
            },
        );
        Ok(())
    }
}
