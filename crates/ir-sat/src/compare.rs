//! Relational checking of two verified L1 subjects. Inputs are matched by parameter
//! position, register identity, RAM address and host-read (ordinal, width). An immutable
//! overlay belongs to the program, not to the shared mutable RAM. The contract does
//! not silently equate different addresses, ignore a fault, or assume termination.
use std::collections::{BTreeMap, BTreeSet, HashMap, hash_map::Entry};

use ir_core::ast::{Access, Function, RegId, Width};
use ir_passes::ReadOnlyImage;
use sat_smt::{RomId, RomTable, Term, Terms};

use crate::equiv::{PrivateStack, RamCounterexample, RamExit, RamLimits, relational};
pub use relational::register_widths;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Observe {
    /// Terminal kind/reason, outputs, selected registers, control target, first
    /// fault and architectural notifications at their host ordinals.
    #[default]
    Return,
    /// Also ordered external events and their live public RAM/register snapshots.
    Events,
    /// Also final public RAM, even at a fault.
    Ram,
}

/// Symbolic construction work per relational segment, including per-byte span guards.
pub const SEGMENT_WORK: usize = 250_000;

/// Maximum immutable byte storage retained by one relational solver.
pub const MAX_ROM_BYTES: usize = 64 * 1024 * 1024;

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
    pub(crate) fn span_count(&self) -> usize {
        self.image.0.len() + usize::from(self.table.is_some())
    }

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

    /// Materialize only the reachable part of each span. On non-faulting
    /// paths the last byte cannot wrap. Explicit overlays take priority.
    pub(crate) fn prepare_read<'a>(&'a self, s: &mut Terms, address: Term, count: usize,
        pool: &mut RomPool<'a>, roms: &mut ReadTables, work: &mut usize) -> Result<(), String> {
        roms.active.clear();
        if s.bv_value(address).is_some() { return Ok(()); }
        let (lo, hi) = s.domain(address).map_or((0, u64::MAX), |d| (d.lo, d.hi));
        let last = hi.saturating_add(count as u64 - 1);
        let mut admit = |layer, base: u64, bytes: &'a [u8], from: u64, to: u64| -> Result<(), String> {
            // One membership guard per loaded byte, including both pieces of a split.
            *work = work.saturating_add(count);
            if *work > SEGMENT_WORK { return Err("table work budget exhausted".into()); }
            let id = match roms.cache.entry((from, to)) {
                std::collections::btree_map::Entry::Occupied(slot) => *slot.get(),
                std::collections::btree_map::Entry::Vacant(slot) => {
                    let slice = &bytes[(from - base) as usize..=(to - base) as usize];
                    *slot.insert(pool.intern(s, layer, from, slice)?)
                }
            };
            roms.active.push(id);
            Ok(())
        };
        for &(base, bytes) in self.image.0 {
            let from = lo.max(base);
            let to = last.min(base + (bytes.len() - 1) as u64);
            if from > to { continue; }
            if let Some(t) = &self.table && t.base <= to && t.last() >= from {
                // Strict inequalities keep both endpoints valid even at zero and u64::MAX.
                if from < t.base { admit(Layer::Image, base, bytes, from, t.base - 1)?; }
                if t.last() < to { admit(Layer::Image, base, bytes, t.last() + 1, to)?; }
            } else {
                admit(Layer::Image, base, bytes, from, to)?;
            }
        }
        if let Some(t) = &self.table && lo <= t.last() && t.base <= last {
            admit(Layer::Overlay, t.base, &t.bytes, lo.max(t.base), last.min(t.last()))?;
        }
        Ok(())
    }

    pub(crate) fn load(&self, s: &mut Terms, at: Term, ram: Term, roms: &ReadTables) -> Term {
        if let Some(addr) = s.bv_value(at) {
            return match self.byte(addr.low_u64()) {
                Some(byte) => s.bv_u64(byte.into(), 8),
                None => s.select(ram, at),
            };
        }
        // Per-byte guards preserve partial overlaps, including reads spanning
        // two different tables and ordinary RAM.
        let mut byte = s.select(ram, at);
        for &rom in &roms.active {
            let hit = s.rom_in_bounds(rom, at, 1);
            let value = s.rom_read(rom, at, 1, sat_smt::Endian::Little);
            byte = s.ite(hit, value, byte);
        }
        byte
    }
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Layer { Image, Overlay }

/// Shared only within one solver. Slice keys hash and compare the actual bytes
/// (not their pointers); the base and slice length fix both address endpoints.
#[derive(Default)]
pub(crate) struct RomPool<'a> {
    ids: HashMap<(Layer, u64, &'a [u8]), RomId>,
    retained: usize,
}

impl<'a> RomPool<'a> {
    fn intern(&mut self, s: &mut Terms, layer: Layer, from: u64, bytes: &'a [u8]) -> Result<RomId, String> {
        const EXHAUSTED: &str = "retained ROM byte budget exhausted";
        if bytes.len() > MAX_ROM_BYTES { return Err(EXHAUSTED.into()); }
        match self.ids.entry((layer, from, bytes)) {
            Entry::Occupied(slot) => Ok(*slot.get()),
            Entry::Vacant(slot) => {
                if bytes.len() > MAX_ROM_BYTES - self.retained { return Err(EXHAUSTED.into()); }
                self.retained += bytes.len();
                Ok(*slot.insert(s.add_rom(RomTable::new(from, bytes))))
            }
        }
    }
}

/// One segment on one immutable side: repeated loads need not rehash the
/// same visible slices. Never use this address-only index across sides.
#[derive(Default)]
pub(crate) struct ReadTables {
    cache: BTreeMap<(u64, u64), RomId>,
    active: Vec<RomId>,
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
    /// Canonical-input domain for specialized lifts: nonwrapping accesses and
    /// indirect targets must be sign-extended from bit 47. False leaves the
    /// domain unrestricted: use a lossless lift to compare architectural exceptions.
    /// This never suppresses a trap already encoded in L1.
    /// An access wrapping the 64-bit address space faults unconditionally.
    pub canonical_48: bool,
    /// Require just the explicit private stack and return slot to occupy a
    /// single canonical half, even when comparing exceptions elsewhere.
    pub canonical_stack: bool,
    /// Lift assumption for machine bodies without an attached plan.
    pub assume_default_mxcsr: bool,
    /// Only hides the window from observation, without assuming away any aliases.
    /// SP is aligned, with room for the frame below and eight bytes above; this
    /// whole stack range must be disjoint from both immutable overlays and,
    /// with `canonical_48`, must lie within one canonical half.
    pub private_stack: Option<PrivateStack>,
    /// Required residue of `entry SP` modulo `private_stack.alignment`
    /// (e.g. `8` with `alignment = 16` for SysV x86-64 `entry_rsp % 16 == 8`).
    /// Must be strictly less than `private_stack.alignment` when `private_stack` is `Some`.
    pub entry_stack_residue: u64,
    pub sides: [Side<'a>; 2],
    /// Ordered independently bound originals, never a shared address index.
    pub calls: [Option<&'a crate::receipt::RamPlan>; 2],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Fault {
    pub address: u64,
    pub access: Access,
    pub write: bool,
}

#[derive(Debug)]
pub enum Proof {
    Conditional { premise: crate::receipt::PremiseId, proof: Box<Proof> },
    Complete,
    /// Complete paths after finite expansion; `None` denotes an unchanged side.
    Specialized { residual_blocks: [Option<usize>; 2] },
    Lockstep { headers: [usize; 2], equalities: usize },
    /// Multi-rate induction stepping `headers[0]` by `strides[0]` and
    /// `headers[1]` by `strides[1]` per cut (e.g. `[2, 1]` or `[1, 2]`).
    PhasedLockstep { headers: [usize; 2], strides: [usize; 2], equalities: usize },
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
    for i in 0..l.events.len().max(r.events.len()) {
        if c.observe == Observe::Return {
            let notification = |o: &crate::equiv::RamOutcome| o.events.get(i).and_then(|(kind, _)| {
                if let crate::equiv::ObservationKind::Trap(reason) = kind { Some(*reason) } else { None }
            });
            if notification(l) != notification(r) { return Some(format!("event[{i}].trap")); }
        } else {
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
    if l.exit != r.exit {
        return Some(if matches!(l.exit, RamExit::Trap(_)) || matches!(r.exit, RamExit::Trap(_)) {
            "exit.trap"
        } else { "exit" }.into());
    }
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
    let mut mxcsr = contract.assume_default_mxcsr;
    for plan in contract.calls.iter().flatten() {
        let policy = plan.lift_policy();
        if !contract.canonical_48 && (policy.canonical_memory || policy.canonical_control_targets) {
            return Verdict::Unknown { kind: "contract", reason: "exception-inclusive comparison requires retained address guards".into() };
        }
        mxcsr |= policy.default_mxcsr;
    }
    let verdict = compare_paths(left, right, contract, limits);
    if mxcsr && let Verdict::Equivalent(proof) = verdict {
        return Verdict::Equivalent(Proof::Conditional {
            premise: crate::receipt::PremiseId::default_mxcsr(), proof: Box::new(proof),
        });
    }
    verdict
}

fn compare_paths(left: &Function, right: &Function, contract: &Contract, limits: RamLimits) -> Verdict {
    let unknown = |kind, reason: String| Verdict::Unknown { kind, reason };
    for side in &contract.sides {
        if let Some(t) = &side.table && (t.bytes.is_empty()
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
            match relational::induct_phased(functions, [a, b], contract, limits) {
                Ok(proof) => return Verdict::Equivalent(proof),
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
            let kind = if reason.contains("open machine transfer") || reason.contains("RAM application: invalid") { "open_cfg" }
                else if reason.contains("budget") || reason.contains("limit") { "budget" }
                else if reason.contains("replay") { "replay" }
                else if reason.contains("contract") { "contract" } else { "unsupported" };
            unknown(kind, reason)
        }
    }
}
