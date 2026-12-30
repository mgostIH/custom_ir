//! Only checked original bodies may supply call consequences. Dependencies
//! are retained transitively, including every environmental premise.

use super::{
    Checked, CheckedInhabitation, CheckedInvocation, Clauses, EntryContract, Error, Layout, State,
    WitnessEnvironment,
};
use crate::receipt::Program;
use arch_common::MachineTarget;
use ir_core::{
    ast::{BlockId, RegId},
    provenance::Address,
};
use sat_smt::Term;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TerminationStatus {
    Total,
    Partial,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Scope {
    Closed,
    Conditional,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Dependencies(BTreeMap<String, BTreeSet<String>>);

impl Dependencies {
    /// A declaration is a plan, never lemma evidence. Sort both vertices and
    /// successors so the first rejected cycle is independent of insertion order.
    pub fn check(edges: BTreeMap<String, BTreeSet<String>>) -> Result<Self, Error> {
        let mut done = BTreeSet::new();
        let mut active = BTreeSet::new();
        for root in edges.keys() {
            if done.contains(root) {
                continue;
            }
            active.insert(root);
            let mut path = vec![(root, edges[root].iter())];
            while let Some((at, children)) = path.last_mut() {
                let Some(child) = children.next() else {
                    active.remove(*at);
                    done.insert(*at);
                    path.pop();
                    continue;
                };
                if done.contains(child) {
                    continue;
                }
                if !active.insert(child) {
                    let cycle = path
                        .iter()
                        .map(|(name, _)| *name)
                        .skip_while(|name| *name != child)
                        .chain([child])
                        .cloned()
                        .collect();
                    return Err(Error::DependencyCycle(cycle));
                }
                let next = edges
                    .get(child)
                    .ok_or_else(|| Error::MissingDependency(child.clone()))?;
                path.push((child, next.iter()));
            }
        }
        Ok(Self(edges))
    }

    pub fn edges(&self) -> &BTreeMap<String, BTreeSet<String>> {
        &self.0
    }

    pub(super) fn join(root: &str, children: &[CheckedSummary]) -> Result<Self, Error> {
        let mut edges = BTreeMap::new();
        for child in children {
            for (name, direct) in child.dependencies().edges() {
                if let Some(prior) = edges.insert(name.clone(), direct.clone())
                    && prior != *direct
                {
                    return Err(Error::DuplicateLabel(name.clone()));
                }
            }
        }
        if edges.contains_key(root) {
            return Err(Error::DuplicateLabel(root.into()));
        }
        edges.insert(
            root.to_owned(),
            children.iter().map(|c| c.name().to_owned()).collect(),
        );
        Self::check(edges)
    }
}

#[derive(Debug)]
pub(super) struct Summary {
    pub arena: u64,
    pub name: String,
    pub program: Program,
    pub entry: State,
    pub exit: State,
    pub written: BTreeSet<RegId>,
    pub memory: bool,
    pub requested: EntryContract,
    pub required: EntryContract,
    pub inhabitation: Option<CheckedInhabitation>,
    pub witnesses: WitnessEnvironment,
    pub calls: BTreeMap<BlockId, CheckedInvocation>,
    // Frozen proof proposals, not assumptions. A later plan edit detaches.
    pub points: Arc<BTreeMap<BlockId, super::Point>>,
    pub ensures: Clauses,
    pub layout: Layout,
    pub assumptions: BTreeSet<String>,
    pub termination: TerminationStatus,
    pub graph: Dependencies,
    pub children: Vec<CheckedSummary>,
    pub checked: Checked,
}

/// An arena-bound proof, not a deserializable recipe or a v5 application.
#[derive(Clone, Debug)]
pub struct CheckedSummary(pub(super) Arc<Summary>);

impl CheckedSummary {
    pub fn name(&self) -> &str {
        &self.0.name
    }
    pub fn program(&self) -> &Program {
        &self.0.program
    }
    pub fn target(&self) -> MachineTarget {
        self.0.program.machine().target()
    }
    pub fn address(&self) -> Address {
        self.0.program.entry()
    }
    pub fn entry(&self) -> &State {
        &self.0.entry
    }
    pub fn exit(&self) -> &State {
        &self.0.exit
    }
    /// Scalar projection for scalar-script clients. Call composition uses
    /// `requested_contract`, including all of its bounded prerequisites.
    pub fn requires(&self) -> Term {
        self.0.requested.scalar
    }
    pub fn proposed(&self) -> Term {
        self.0.required.scalar
    }
    pub fn requested_contract(&self) -> &EntryContract {
        &self.0.requested
    }
    pub fn required_contract(&self) -> &EntryContract {
        &self.0.required
    }
    pub fn inhabitation(&self) -> Option<&CheckedInhabitation> {
        self.0.inhabitation.as_ref()
    }
    pub fn witnesses(&self) -> &WitnessEnvironment {
        &self.0.witnesses
    }
    pub fn invocations(&self) -> &BTreeMap<BlockId, CheckedInvocation> {
        &self.0.calls
    }
    pub fn ensures(&self) -> &Clauses {
        &self.0.ensures
    }
    pub fn layout(&self) -> &Layout {
        &self.0.layout
    }
    /// Formula over this summary's entry and exit templates. The proof
    /// covers every byte, including the last address in flat RAM.
    pub fn preserves(&self, s: &mut sat_smt::Terms, address: Term) -> Result<Term, Error> {
        if self.0.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        super::memory::expect(s, address, sat_smt::Sort::BitVec(64))?;
        let hit = Layout::covers(s, &self.layout().modifies, address)?;
        Ok(crate::footprint::symbolic::frame_at(
            s,
            self.entry().ram(),
            self.exit().ram(),
            address,
            hit,
        ))
    }
    pub fn assumptions(&self) -> &BTreeSet<String> {
        &self.0.assumptions
    }
    pub fn termination(&self) -> TerminationStatus {
        self.0.termination
    }
    pub fn dependencies(&self) -> &Dependencies {
        &self.0.graph
    }
    pub fn children(&self) -> &[CheckedSummary] {
        &self.0.children
    }
    pub fn proof(&self) -> &Checked {
        &self.0.checked
    }
    pub fn scope(&self) -> Scope {
        if self.0.assumptions.is_empty() {
            Scope::Closed
        } else {
            Scope::Conditional
        }
    }

    pub fn require(&self, termination: TerminationStatus, scope: Scope) -> Result<(), Error> {
        if termination == TerminationStatus::Total
            && self.termination() == TerminationStatus::Partial
        {
            return Err(Error::PartialDependency);
        }
        if scope == Scope::Closed && self.scope() == Scope::Conditional {
            return Err(Error::ConditionalDependency);
        }
        Ok(())
    }
}
