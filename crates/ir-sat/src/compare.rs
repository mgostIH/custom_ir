//! Relational checking of two verified L1 subjects. Inputs are matched by parameter
//! position, register identity, RAM address and host-read (ordinal, width). An immutable
//! overlay belongs to the program, not to the shared mutable RAM. The contract does
//! not silently equate different addresses, ignore a fault, or assume termination.
use std::collections::{BTreeMap, BTreeSet};

use ir_core::ast::{Access, Function, RegId, Width};
use ir_passes::ReadOnlyImage;
use sat_smt::{Term, Terms};

use crate::equiv::{PrivateStack, RamCounterexample, RamExit, RamLimits, relational};
pub use relational::register_widths;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Observe {
    /// Terminal kind, outputs, selected registers, control target and first fault.
    #[default]
    Return,
    /// Also ordered external events and their live public RAM/register snapshots.
    Events,
    /// Also final public RAM, even at a fault.
    Ram,
}

pub const MAX_TABLE: usize = 256;

#[derive(Debug)]
pub struct Table {
    pub base: u64,
    pub bytes: Vec<u8>,
}

impl Table {
    pub(crate) fn last(&self) -> u64 { self.base + (self.bytes.len() - 1) as u64 }

    pub(crate) fn byte(&self, at: u64) -> Option<u8> {
        self.bytes.get(usize::try_from(at.checked_sub(self.base)?).ok()?).copied()
    }

    fn lookup(s: &mut Terms, base: u64, bytes: &[u8], at: Term, fallback: Term) -> Term {
        let mut result = fallback;
        for (i, &byte) in bytes.iter().enumerate() {
            let addr = s.bv_u64(base + i as u64, 64);
            let hit = s.eq(addr, at);
            let value = s.bv_u64(byte.into(), 8);
            result = s.ite(hit, value, result);
        }
        result
    }
}

/// Validated, borrowed loader bytes, including spans used by discovery folding.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Immutable<'a>(pub(crate) &'a [(u64, &'a [u8])]);

impl<'a> From<&'a ReadOnlyImage<'_>> for Immutable<'a> {
    fn from(image: &'a ReadOnlyImage<'_>) -> Self { Self(image.ranges()) }
}

#[derive(Debug, Default)]
pub struct Side<'a> {
    pub table: Option<Table>,
    pub image: Immutable<'a>,
}

impl Side<'_> {
    pub(crate) fn ranges(&self) -> impl Iterator<Item = (u64, u64)> {
        self.image.0.iter().map(|&(base, bytes)| (base, base + (bytes.len() - 1) as u64))
            .chain(self.table.iter().map(|t| (t.base, t.last())))
    }

    pub(crate) fn byte(&self, at: u64) -> Option<u8> {
        if let Some(byte) = self.table.as_ref().and_then(|t| t.byte(at)) { return Some(byte); }
        let i = self.image.0.partition_point(|&(base, _)| base <= at).checked_sub(1)?;
        let (base, bytes) = self.image.0[i];
        bytes.get(usize::try_from(at - base).ok()?).copied()
    }

    /// The caller checks address wrap separately.
    pub(crate) fn overlap(&self, s: &mut Terms, start: Term, count: usize) -> Term {
        self.ranges().fold(s.ff(), |any, (first, last)| {
            let first = s.bv_u64(first.saturating_sub((count - 1) as u64), 64);
            let last = s.bv_u64(last, 64);
            let lo = s.bvuge(start, first);
            let hi = s.bvuge(last, start);
            let hit = s.and2(lo, hi);
            s.or2(any, hit)
        })
    }

    pub(crate) fn lookup_cost(&self) -> usize {
        self.image.0.iter().map(|(_, bytes)| if bytes.len() <= MAX_TABLE { bytes.len() } else { 1 }).sum::<usize>()
            + self.table.as_ref().map_or(0, |t| t.bytes.len())
    }

    pub(crate) fn large_overlap(&self, s: &mut Terms, start: Term, count: usize) -> Option<Term> {
        let mut any: Option<Term> = None;
        for &(base, bytes) in self.image.0 {
            if bytes.len() <= MAX_TABLE {
                continue;
            }
            let first = s.bv_u64(base.saturating_sub((count - 1) as u64), 64);
            let last = s.bv_u64(base + (bytes.len() - 1) as u64, 64);
            let lo = s.bvuge(start, first);
            let hi = s.bvuge(last, start);
            let hit = s.and2(lo, hi);
            any = Some(match any { None => hit, Some(prev) => s.or2(prev, hit) });
        }
        any
    }

    // Overapproximate large symbolic image lookups by a stable read-only array.
    // An UNSAT result covers the actual image; replay always uses its exact bytes.
    // Returns the loaded byte and an optional predicate indicating that an
    // unconstrained large-span array was selected.
    pub(crate) fn load(&self, s: &mut Terms, at: Term, ram: Term, image: Option<Term>) -> (Term, Option<Term>) {
        if let Some(addr) = s.bv_value(at) {
            let byte = match self.byte(addr.low_u64()) {
                Some(byte) => s.bv_u64(byte.into(), 8),
                None => s.select(ram, at),
            };
            return (byte, None);
        }
        let mut byte = s.select(ram, at);
        let mut abstract_hit = None;
        if let Some(image) = image && let Some(hit) = self.large_overlap(s, at, 1) {
            let immutable = s.select(image, at);
            byte = s.ite(hit, immutable, byte);
            abstract_hit = Some(hit);
        }
        for &(base, bytes) in self.image.0 {
            if bytes.len() <= MAX_TABLE {
                byte = Table::lookup(s, base, bytes, at, byte);
            }
        }
        let byte = match &self.table {
            Some(t) => {
                if let Some(hit) = abstract_hit {
                    let first = s.bv_u64(t.base, 64);
                    let last = s.bv_u64(t.last(), 64);
                    let lo = s.bvuge(at, first);
                    let hi = s.bvuge(last, at);
                    let covered = s.and2(lo, hi);
                    let uncovered = s.not(covered);
                    abstract_hit = Some(s.and2(hit, uncovered));
                }
                Table::lookup(s, t.base, &t.bytes, at, byte)
            }
            None => byte,
        };
        (byte, abstract_hit)
    }
}

#[derive(Debug, Default)]
pub struct Contract<'a> {
    pub observe: Observe,
    pub registers: BTreeSet<RegId>,
    /// Register widths supplied by the ABI, even when both bodies preserve a cell.
    pub entry_widths: BTreeMap<RegId, Width>,
    /// Entry register values must be zero-extended from this many low bits.
    /// No extension is inferred from a machine ABI or an access width.
    pub zero_extend: BTreeMap<RegId, u16>,
    /// Nonwrapping accesses and indirect targets must be sign-extended from bit 47.
    /// An access wrapping the 64-bit address space faults unconditionally.
    pub canonical_48: bool,
    /// Only hides the window from observation, without assuming away any aliases.
    /// SP is aligned, with room for the frame below and eight bytes above; this
    /// whole stack range must be disjoint from both immutable overlays and,
    /// with `canonical_48`, must lie within one canonical half.
    pub private_stack: Option<PrivateStack>,
    pub sides: [Side<'a>; 2],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Fault {
    pub address: u64,
    pub access: Access,
    pub write: bool,
}

#[derive(Debug)]
pub enum Proof {
    Complete,
    /// Complete paths after finite expansion; `None` denotes an unchanged side.
    Specialized { residual_blocks: [Option<usize>; 2] },
    Lockstep { headers: [usize; 2], equalities: usize },
}

#[derive(Debug)]
pub struct Divergence {
    pub first: String,
    pub faults: [Option<Fault>; 2],
    pub replay: RamCounterexample,
}

#[derive(Debug)]
pub enum Verdict {
    Equivalent(Proof),
    Divergent(Box<Divergence>),
    Unknown { kind: &'static str, reason: String },
}

/// Only compare observations reconstructed by the two concrete interpreters.
/// The order within a terminal snapshot is fixed for deterministic diagnostics.
pub(crate) fn first_difference(c: &Contract, w: &RamCounterexample, faults: &[Option<Fault>; 2]) -> Option<String> {
    let (l, r) = (&w.left, &w.right);
    if c.observe != Observe::Return {
        for i in 0..l.events.len().max(r.events.len()) {
            if l.events.get(i) != r.events.get(i) { return Some(format!("event[{i}]")); }
            let (a, b) = (&l.host_state[&i], &r.host_state[&i]);
            if let Some(id) = a.registers.keys().find(|k| a.registers.get(k) != b.registers.get(k)) {
                return Some(format!("event[{i}].reg{}", id.0));
            }
            if let Some(addr) = a.memory.keys().find(|k| a.memory.get(k) != b.memory.get(k)) {
                return Some(format!("event[{i}].ram[{addr:#x}]"));
            }
        }
    }
    if faults[0] != faults[1] { return Some("exit.fault".into()); }
    if let (RamExit::Return(a), RamExit::Return(b)) = (&l.exit, &r.exit)
        && let Some(i) = a.iter().zip(b).position(|(a, b)| a != b)
    {
        return Some(format!("return[{i}]"));
    }
    if l.exit != r.exit { return Some("exit".into()); }
    if let Some(id) = c.registers.iter().find(|k| l.registers.get(k) != r.registers.get(k)) {
        return Some(format!("exit.reg{}", id.0));
    }
    if c.observe == Observe::Ram && let Some(addr) = l.memory.keys().find(|k| l.memory.get(k) != r.memory.get(k)) {
        return Some(format!("exit.ram[{addr:#x}]"));
    }
    None
}

/// Indirect jumps are terminal observations in L1. Machine clients must separately
/// establish closure and identify the jumps as returns before comparing subjects.
pub fn compare(left: &Function, right: &Function, contract: &Contract, limits: RamLimits) -> Verdict {
    let unknown = |kind, reason: String| Verdict::Unknown { kind, reason };
    for side in &contract.sides {
        if let Some(t) = &side.table && (!(1..=MAX_TABLE).contains(&t.bytes.len())
            || t.base.checked_add((t.bytes.len() - 1) as u64).is_none())
        {
            return unknown("contract", "invalid immutable byte range".into());
        }
    }
    if left.params.iter().map(|p| p.width).ne(right.params.iter().map(|p| p.width)) || left.returns != right.returns {
        return unknown("contract", "parameter or return widths differ".into());
    }
    let functions = [left, right];
    for f in functions {
        if let Err(reason) = ir_core::verify::verify(f) { return unknown("invalid_ir", reason); }
    }
    let cuts = functions.map(relational::header);
    let mut why = None;
    if !matches!(cuts, [Ok(None), Ok(None)]) {
        if let [Ok(Some(a)), Ok(Some(b))] = cuts {
            match relational::induct(functions, [a, b], contract, limits) {
                Ok(equalities) => return Verdict::Equivalent(Proof::Lockstep { headers: [a, b], equalities }),
                Err(reason) => why = Some(reason),
            }
        } else {
            why = Some("no unique paired loop headers".into());
        }
    }
    // A failed preservation obligation need not be reachable. Only a fresh query
    // from entry can give a replayable model (or exhaust all finite paths).
    match relational::complete(functions, contract, limits, why.is_some()) {
        Ok(verdict) => verdict,
        Err(reason) => {
            if let Some(why) = why { return unknown("loop", format!("lockstep: {why}; entry: {reason}")); }
            let kind = if reason.contains("budget") || reason.contains("limit") { "budget" }
                else if reason.contains("replay") { "replay" }
                else if reason.contains("contract") { "contract" } else { "unsupported" };
            unknown(kind, reason)
        }
    }
}
