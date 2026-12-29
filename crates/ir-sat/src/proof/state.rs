//! Logical state is separate from the architectural bank. Updates are
//! simultaneous expressions over the pre-edge state, not solver assumptions.

use super::{Error, GhostRole, LiveExpr, logic, memory::expect};
use ir_core::ast::{BlockId, RegId, ValueId};
use sat_smt::{Sort, Term, Terms};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub struct Map {
    arena: u64,
    term: Term,
    index: u32,
    value: u32,
}

impl Map {
    pub fn new(s: &Terms, term: Term) -> Result<Self, Error> {
        if term.index() >= s.len() {
            return Err(Error::InvalidTerm);
        }
        let Sort::Array { index, value } = s.sort(term) else {
            return Err(Error::InvalidTerm);
        };
        Ok(Self {
            arena: s.arena_id(),
            term,
            index,
            value,
        })
    }

    pub fn term(self) -> Term {
        self.term
    }

    fn check(self, s: &Terms, key: Term) -> Result<(), Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        expect(s, key, Sort::BitVec(self.index))
    }

    pub fn select(self, s: &mut Terms, key: Term) -> Result<Term, Error> {
        self.check(s, key)?;
        Ok(s.select(self.term, key))
    }

    pub fn store(self, s: &mut Terms, key: Term, value: Term) -> Result<Self, Error> {
        self.check(s, key)?;
        expect(s, value, Sort::BitVec(self.value))?;
        Ok(Self {
            term: s.store(self.term, key, value),
            ..self
        })
    }
}

#[derive(Clone, Debug, Default)]
pub struct GhostState {
    slots: BTreeMap<String, Term>,
    immutable: BTreeMap<String, GhostRole>,
}

impl GhostState {
    pub fn get(&self, name: &str) -> Result<Term, Error> {
        self.slots
            .get(name)
            .copied()
            .ok_or_else(|| Error::InvalidGhost(name.into()))
    }

    pub fn map(&self, s: &Terms, name: &str) -> Result<Map, Error> {
        Map::new(s, self.get(name)?)
    }
    pub fn slots(&self) -> &BTreeMap<String, Term> {
        &self.slots
    }

    pub fn role(&self, name: &str) -> Result<GhostRole, Error> {
        self.get(name)?;
        Ok(self
            .immutable
            .get(name)
            .copied()
            .unwrap_or(GhostRole::Local))
    }

    pub(super) fn require_local(&self, name: &str) -> Result<(), Error> {
        if self.role(name)? != GhostRole::Local {
            return Err(Error::InvalidGhost(name.into()));
        }
        Ok(())
    }

    pub(super) fn vacant(&self, name: &str) -> Result<(), Error> {
        if name.is_empty() || self.slots.contains_key(name) {
            return Err(Error::InvalidGhost(name.into()));
        }
        Ok(())
    }

    pub(super) fn insert(&mut self, name: String, term: Term) -> Result<(), Error> {
        self.insert_role(name, term, GhostRole::Local)
    }

    pub(super) fn insert_role(
        &mut self,
        name: String,
        term: Term,
        role: GhostRole,
    ) -> Result<(), Error> {
        self.vacant(&name)?;
        self.insert_vacant(name, term, role);
        Ok(())
    }

    /// The complete set of simultaneous declarations has passed `vacant`.
    pub(super) fn insert_vacant(&mut self, name: String, term: Term, role: GhostRole) {
        debug_assert!(self.vacant(&name).is_ok());
        if role != GhostRole::Local {
            self.immutable.insert(name.clone(), role);
        }
        self.slots.insert(name, term);
    }

    pub(super) fn open(&mut self, name: &str, term: Term) -> Result<(), Error> {
        if let Some(slot) = self.slots.get_mut(name) {
            if self.immutable.get(name) != Some(&GhostRole::Exported) {
                return Err(Error::InvalidGhost(name.into()));
            }
            *slot = term;
            return Ok(());
        }
        self.insert_role(name.into(), term, GhostRole::Exported)
    }

    pub(super) fn fresh(&self, s: &mut Terms, prefix: &str) -> Self {
        let slots = self
            .slots
            .iter()
            .map(|(name, &t)| {
                let new = if self.immutable.get(name) == Some(&GhostRole::Imported) {
                    t
                } else {
                    s.declare(&format!("{prefix}.ghost.{name}"), s.sort(t))
                };
                (name.clone(), new)
            })
            .collect();
        Self {
            slots,
            immutable: self.immutable.clone(),
        }
    }

    pub(super) fn storage_bytes(&self) -> usize {
        self.slots.len() * size_of::<(String, Term)>()
            + self.immutable.len() * size_of::<(String, GhostRole)>()
            + self
                .slots
                .keys()
                .chain(self.immutable.keys())
                .map(String::capacity)
                .sum::<usize>()
    }

    pub(super) fn update(
        &mut self,
        s: &mut Terms,
        updates: &BTreeMap<String, Term>,
        pairs: &[(Term, Term)],
    ) -> Result<(), Error> {
        // Check the actual destination, not just the annotation template.
        // No member of a rejected parallel assignment takes effect.
        for (name, &value) in updates {
            self.require_local(name)?;
            if value.index() >= s.len() || s.sort(self.slots[name]) != s.sort(value) {
                return Err(Error::InvalidGhost(name.clone()));
            }
        }
        for (name, &value) in updates {
            let slot = self
                .slots
                .get_mut(name)
                .ok_or_else(|| Error::InvalidGhost(name.clone()))?;
            *slot = s.substitute_pairs(&[value], pairs)[0];
        }
        Ok(())
    }
}

/// The kernel lends read-only templates. Cut values are arbitrary live-ins;
/// entry arguments are immutable throughout an invocation.
#[derive(Clone, Debug)]
pub struct State {
    arena: u64,
    pub(super) registers: BTreeMap<RegId, Term>,
    pub(super) values: BTreeMap<ValueId, Term>,
    pub(super) ram: Term,
    pub(super) returns: Vec<Term>,
    pub(super) transfer: Option<(Term, Term)>,
    pub(super) ghosts: GhostState,
}

impl State {
    pub fn registers(&self) -> &BTreeMap<RegId, Term> {
        &self.registers
    }
    pub fn values(&self) -> &BTreeMap<ValueId, Term> {
        &self.values
    }
    pub fn reg(&self, reg: RegId) -> Result<Term, Error> {
        self.registers.get(&reg).copied().ok_or(Error::AbiMismatch)
    }
    pub fn value(&self, id: ValueId) -> Result<Term, Error> {
        self.values.get(&id).copied().ok_or(Error::InvalidTerm)
    }
    pub fn ram(&self) -> Term {
        self.ram
    }
    pub fn returns(&self) -> &[Term] {
        &self.returns
    }
    pub fn transfer(&self) -> Option<(Term, Term)> {
        self.transfer
    }
    pub fn ghosts(&self) -> &GhostState {
        &self.ghosts
    }
    pub fn ghost(&self, name: &str) -> Result<Term, Error> {
        self.ghosts.get(name)
    }

    // Qualify only a term obtained from this state, never a caller-supplied
    // numeric handle. The arena of the template is fixed at creation.
    fn live(&self, s: &Terms, term: Term) -> Result<LiveExpr, Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        Ok(LiveExpr::new(s, term))
    }

    pub fn live_reg(&self, s: &Terms, reg: RegId) -> Result<LiveExpr, Error> {
        self.live(s, self.reg(reg)?)
    }

    pub fn live_value(&self, s: &Terms, id: ValueId) -> Result<LiveExpr, Error> {
        self.live(s, self.value(id)?)
    }

    pub fn live_ram(&self, s: &Terms) -> Result<LiveExpr, Error> {
        self.live(s, self.ram)
    }

    pub fn live_ghost(&self, s: &Terms, name: &str) -> Result<LiveExpr, Error> {
        self.live(s, self.ghost(name)?)
    }

    pub(super) fn entry(s: &mut Terms, program: &crate::receipt::Program) -> Self {
        let registers = program
            .machine()
            .target()
            .bank()
            .physical()
            .map(|(id, w)| {
                (
                    id,
                    s.declare_bv(&format!("entry.reg{}", id.0), u32::from(w.bits())),
                )
            })
            .collect();
        let values = program
            .original()
            .function()
            .params
            .iter()
            .map(|p| {
                (
                    p.id,
                    s.declare_bv(&format!("entry.%{}", p.id.0), u32::from(p.width.bits())),
                )
            })
            .collect();
        Self {
            arena: s.arena_id(),
            registers,
            values,
            ram: s.declare_array("entry.ram", 64, 8),
            returns: Vec::new(),
            transfer: None,
            ghosts: GhostState::default(),
        }
    }

    pub(super) fn fresh(
        &self,
        s: &mut Terms,
        prefix: &str,
        written: &BTreeSet<RegId>,
        memory: bool,
    ) -> Self {
        let mut registers = self.registers.clone();
        for id in written {
            let slot = registers.get_mut(id).expect("validated register bank");
            *slot = s.declare(&format!("{prefix}.reg{}", id.0), s.sort(*slot));
        }
        let ram = if memory {
            s.declare_array(&format!("{prefix}.ram"), 64, 8)
        } else {
            self.ram
        };
        Self {
            arena: self.arena,
            registers,
            values: BTreeMap::new(),
            ram,
            returns: Vec::new(),
            transfer: None,
            ghosts: GhostState::default(),
        }
    }

    pub(super) fn locals(
        &mut self,
        s: &mut Terms,
        program: &crate::receipt::Program,
        block: BlockId,
        entry: &State,
    ) -> Result<(), Error> {
        let f = program.original();
        let live = f
            .block_live_ins(block)
            .ok_or(Error::InvalidCut(block.0 as usize))?;
        let params = &f.function().blocks[block.0 as usize].params;
        for id in live.into_iter().chain(params.iter().map(|p| p.id)) {
            let width = f.value_width(id).ok_or(Error::InvalidTerm)?;
            let term = entry.values.get(&id).copied().unwrap_or_else(|| {
                s.declare_bv(&format!("bb{}.%{}", block.0, id.0), u32::from(width.bits()))
            });
            self.values.insert(id, term);
        }
        Ok(())
    }

    pub(super) fn terms(&self) -> impl Iterator<Item = Term> + '_ {
        self.registers
            .values()
            .chain(self.values.values())
            .chain(&self.returns)
            .copied()
            .chain(std::iter::once(self.ram))
            .chain(self.transfer.into_iter().flat_map(|(a, b)| [a, b]))
            .chain(self.ghosts.slots.values().copied())
    }

    pub(super) fn variables(&self, s: &Terms) -> BTreeSet<Term> {
        self.terms().filter(|&t| s.is_var(t)).collect()
    }

    pub(super) fn machine_pairs(&self, actual: &Self) -> Result<Vec<(Term, Term)>, Error> {
        let mut pairs = Vec::new();
        let mut pair = |x, y| {
            if x != y {
                pairs.push((x, y));
            }
        };
        pair(self.ram, actual.ram);
        for (&reg, &term) in &self.registers {
            pair(term, actual.reg(reg)?);
        }
        for (&id, &term) in &self.values {
            pair(term, actual.value(id)?);
        }
        if self.returns.len() != actual.returns.len() {
            return Err(Error::InvalidTerm);
        }
        for (&a, &b) in self.returns.iter().zip(&actual.returns) {
            pair(a, b);
        }
        match (self.transfer, actual.transfer) {
            (Some((ca, pa)), Some((cb, pb))) => {
                pair(ca, cb);
                pair(pa, pb);
            }
            (None, None) => {}
            _ => return Err(Error::InvalidTerm),
        }
        Ok(pairs)
    }

    pub(super) fn pairs(&self, actual: &Self) -> Result<Vec<(Term, Term)>, Error> {
        let mut pairs = self.machine_pairs(actual)?;
        for (name, &term) in self.ghosts.slots() {
            let value = actual.ghost(name)?;
            if term != value {
                pairs.push((term, value));
            }
        }
        Ok(pairs)
    }

    pub(super) fn initial_ghost(
        &mut self,
        s: &Terms,
        name: String,
        value: Term,
    ) -> Result<(), Error> {
        logic::validate(s, &[value], Some(&self.variables(s)))?;
        self.ghosts.insert(name, value)
    }
}
