//! Bounded discovery of independent analysis CFGs from caller-approved machine windows.
//! Code and immutable data are separate inputs: bytes in the image are never executed
//! unless the decode callback independently accepts their address.
mod dispatch;
mod targets;

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use arch_common::{Abi, Lifted};
use ir_core::{ast::*, provenance::{Address, Provenance, Site}};
use ir_passes::{ReadOnlyImage, cfg};

use crate::{value, view::{self, Linked, Location}};
use dispatch::{Dispatch, GUARD_BLOCKS, ValueIds};
use targets::Definitions;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub max_functions: usize,
    /// Per-function linked blocks, including machine guards and synthetic dispatch blocks.
    pub max_blocks_per_function: usize,
    /// Distinct candidate targets attempted per indirect machine exit.
    pub max_indirect_targets: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self { max_functions: 256, max_blocks_per_function: 4096, max_indirect_targets: 64 }
    }
}

/// The exact verified analysis view and its still-indirect terminator. On a later
/// invocation the view can contain guards for previously recovered targets.
pub struct IndirectRequest<'a> {
    pub function: &'a Function,
    pub block: BlockId,
    pub source: Address,
    pub context: &'a Operand,
    pub target: &'a Operand,
    pub readonly: &'a [(u64, &'a [u8])],
    pub max_targets: usize,
}

#[derive(Clone, Debug, Default)]
pub struct IndirectTargets {
    pub targets: Vec<Address>,
    /// A sound overapproximation of *all* transfers reaching the requested site.
    /// A bounded search, timeout, model sample, or unchecked memory read is not proof.
    pub exhaustive: bool,
}

pub trait IndirectResolver {
    fn resolve(&mut self, request: IndirectRequest<'_>) -> Result<IndirectTargets, String>;
}

impl<F> IndirectResolver for F
where
    F: for<'a> FnMut(IndirectRequest<'a>) -> Result<IndirectTargets, String>,
{
    fn resolve(&mut self, request: IndirectRequest<'_>) -> Result<IndirectTargets, String> {
        self(request)
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum DiagnosticKind {
    Unavailable,
    DecodeFailed(String),
    InvalidLift(String),
    UnsupportedInstruction,
    InvalidTarget,
    FunctionLimit,
    BlockLimit,
    IndirectLimit,
    IndirectAnalysisLimit,
    ReadOnlyBytesUnavailable,
    ValueAnalysisFailed(String),
    ResolverFailed(String),
    ResidualIndirect,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Diagnostic {
    pub function: Address,
    pub source: Address,
    pub target: Option<Address>,
    pub kind: DiagnosticKind,
}

#[derive(Default)]
pub struct Discovery {
    pub functions: BTreeMap<Address, Function>,
    /// Exact surviving analysis sites only, never raw window block/instruction indices.
    pub provenance: BTreeMap<Address, Provenance>,
    pub diagnostics: Vec<Diagnostic>,
}

struct Inputs<'a, 'i, 'r, D> {
    abi: Abi<'a>,
    limits: Limits,
    image: ReadOnlyImage<'i>,
    readonly: &'i [(u64, &'i [u8])],
    decode: D,
    resolver: Option<&'r mut dyn IndirectResolver>,
}

/// Decode only reachable, explicitly targeted windows. `None` means that the
/// address lies outside the caller's permitted code; `Err` is a decode diagnostic.
/// The callback must bound instruction fetch to the permitted code and is also
/// responsible for any mode or executable-range restrictions. Supply only genuinely
/// immutable data ranges, under the contract of [`ir_passes::fold_readonly_memory`].
/// Machine returns, traps and unresolved transfers never imply a next window.
pub fn discover(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
    resolver: Option<&mut dyn IndirectResolver>,
) -> Result<Discovery, String> {
    let mut input = Inputs { abi: *abi, limits, image: ReadOnlyImage::new(readonly)?, readonly, decode, resolver };
    let mut result = Discovery::default();
    let mut pending = VecDeque::new();
    pending.extend(entries.iter().copied().map(|addr| (addr, addr, addr)));
    let mut failed = BTreeMap::<Address, DiagnosticKind>::new();
    let mut diagnostics = BTreeSet::new();
    while let Some((function, source, entry)) = pending.pop_front() {
        if result.functions.contains_key(&entry) { continue; }
        let site = |kind| Diagnostic { function, source, target: Some(entry), kind };
        if let Some(kind) = failed.get(&entry) {
            diagnostics.insert(site(kind.clone()));
            continue;
        }
        if result.functions.len() >= limits.max_functions {
            diagnostics.insert(site(DiagnosticKind::FunctionLimit));
            continue;
        }
        let mut local = Local::new(entry);
        let exits = match local.admit(&mut input, entry, 0) {
            Ok(exits) => exits,
            Err(kind) => {
                diagnostics.insert(site(kind.clone()));
                failed.insert(entry, kind);
                continue;
            }
        };
        local.follow(&mut input, exits);
        let linked = local.recover(&mut input)?;
        diagnostics.extend(local.diagnostics);
        for (index, block) in linked.function.blocks.iter().enumerate() {
            if let Term::Call { context, target, .. } = &block.term {
                let source = view::source_address(
                    &linked.provenance,
                    Site::Term(BlockId(index as u32)),
                    linked.terminators[index].0,
                );
                if let Some(address) = immediate_address(context, target) {
                    pending.push_back((entry, source, address));
                } else {
                    diagnostics.insert(Diagnostic {
                        function: entry,
                        source,
                        target: None,
                        kind: DiagnosticKind::ResidualIndirect,
                    });
                }
            }
        }
        result.functions.insert(entry, linked.function);
        result.provenance.insert(entry, linked.provenance);
    }
    result.diagnostics.extend(diagnostics);
    Ok(result)
}

fn immediate_address(context: &Operand, target: &Operand) -> Option<Address> {
    let (Operand::Imm(context), Operand::Imm(target)) = (context, target) else { return None };
    Some(Address { context: ContextId(context.low_u64() as u32), pc: target.low_u64() })
}

type StaticExits = Vec<(Location, Address)>;

struct Local {
    entry: Address,
    units: BTreeMap<Address, Lifted>,
    refuted: BTreeMap<Address, DiagnosticKind>,
    blocked_static: BTreeMap<Location, (Address, DiagnosticKind)>,
    dispatch: BTreeMap<Location, Dispatch>,
    ids: BTreeMap<Address, ValueIds>,
    blocks: usize,
    diagnostics: BTreeSet<Diagnostic>,
}

impl Local {
    fn new(entry: Address) -> Self {
        Self {
            entry,
            units: BTreeMap::new(), refuted: BTreeMap::new(), blocked_static: BTreeMap::new(),
            dispatch: BTreeMap::new(), ids: BTreeMap::new(), blocks: 0, diagnostics: BTreeSet::new(),
        }
    }

    fn report(&mut self, source: Address, target: Option<Address>, kind: DiagnosticKind) {
        self.diagnostics.insert(Diagnostic { function: self.entry, source, target, kind });
    }

    fn admit<D>(
        &mut self,
        input: &mut Inputs<'_, '_, '_, D>,
        address: Address,
        reserve: usize,
    ) -> Result<StaticExits, DiagnosticKind>
    where D: FnMut(Address) -> Result<Option<Lifted>, String>,
    {
        let remaining = input.limits.max_blocks_per_function.saturating_sub(self.blocks);
        if let Some(kind) = self.refuted.get(&address) { return Err(kind.clone()); }
        if self.units.contains_key(&address) {
            return if reserve <= remaining { Ok(Vec::new()) } else { Err(DiagnosticKind::BlockLimit) };
        }
        if reserve >= remaining { return Err(DiagnosticKind::BlockLimit); }
        let lifted = (|| {
            if !view::fits(input.abi.pointer_width, address.pc) {
                return Err(DiagnosticKind::InvalidTarget);
            }
            let mut unit = (input.decode)(address).map_err(DiagnosticKind::DecodeFailed)?.ok_or(DiagnosticKind::Unavailable)?;
            let end = u64::try_from(unit.len).ok().and_then(|n| n.checked_sub(1)).and_then(|last| address.pc.checked_add(last));
            if end.is_none_or(|end| !view::fits(input.abi.pointer_width, end)) {
                return Err(DiagnosticKind::InvalidLift("empty or wrapping instruction window".into()));
            }
            if address != self.entry && !unit.function.params.is_empty() {
                return Err(DiagnosticKind::InvalidLift("local destination declares function parameters".into()));
            }
            view::attach_call(&mut unit, &input.abi).map_err(DiagnosticKind::InvalidLift)?;
            if unit.function.blocks.len() > remaining {
                return Err(DiagnosticKind::BlockLimit);
            }
            let (count, exits) = cfg::window_exits(address, &unit).map_err(DiagnosticKind::InvalidLift)?;
            Ok((unit, count, exits))
        })();
        let (unit, count, exits) = match lifted {
            Ok(unit) => unit,
            Err(kind) => {
                self.refuted.insert(address, kind.clone());
                return Err(kind);
            }
        };
        if count > remaining - reserve { return Err(DiagnosticKind::BlockLimit); }
        self.blocks += count;
        self.units.insert(address, unit);
        Ok(exits.into_iter().map(|(block, target)| ((address, block), target)).collect())
    }

    fn follow<D>(&mut self, input: &mut Inputs<'_, '_, '_, D>, exits: StaticExits)
    where D: FnMut(Address) -> Result<Option<Lifted>, String>,
    {
        let mut pending = VecDeque::from(exits);
        while let Some((site, target)) = pending.pop_front() {
            match self.admit(input, target, 0) {
                Ok(exits) => pending.extend(exits),
                Err(kind) => { self.blocked_static.insert(site, (target, kind)); }
            }
        }
    }

    fn recover<D>(&mut self, input: &mut Inputs<'_, '_, '_, D>) -> Result<Linked, String>
    where D: FnMut(Address) -> Result<Option<Lifted>, String>,
    {
        loop {
            let linked = view::with_sources(self.entry, &self.units, &input.image)?;
            let mut round = Round::default();
            let mut analysis = None;
            let mut definitions = None;
            for (index, block) in linked.function.blocks.iter().enumerate() {
                let site = linked.terminators[index];
                let id = BlockId(index as u32);
                let source = view::source_address(&linked.provenance, Site::Term(id), site.0);
                let Term::IndirectJump { context, target } = &block.term else {
                    if matches!(block.term, Term::TrapExit(TrapReason::Unimplemented)) {
                        round.issues.push((source, None, DiagnosticKind::UnsupportedInstruction));
                    }
                    continue;
                };
                if let Some((target, kind)) = self.blocked_static.get(&site) {
                    round.issues.push((source, Some(*target), kind.clone()));
                    continue;
                }
                let facts = analysis.get_or_insert_with(|| value::analyze_verified(&linked.function));
                let defs = definitions.get_or_insert_with(|| Definitions::new(&linked.function));
                let mut exit = Exit {
                    location: site,
                    source,
                    width: defs.width(target),
                    dispatch: self.dispatch.remove(&site).unwrap_or_default(),
                };
                let mut exhaustive = false;
                match facts {
                    Ok(facts) if facts.operand(id, target).is_none() => exhaustive = true,
                    Ok(facts) => {
                        let found = defs.targets(facts, id, &input.image, context, target);
                        if found.missing_memory {
                            self.report(source, None, DiagnosticKind::ReadOnlyBytesUnavailable);
                        }
                        if found.truncated {
                            self.report(source, None, DiagnosticKind::IndirectAnalysisLimit);
                        }
                        exhaustive = self.candidates(
                            input, &mut round, &mut exit, &found.targets, found.exhaustive,
                        )?;
                    }
                    Err(message) => {
                        round.issues.push((source, None, DiagnosticKind::ValueAnalysisFailed(message.clone())));
                    }
                }
                if !exhaustive && let Some(resolver) = input.resolver.as_deref_mut() {
                    match resolver.resolve(IndirectRequest {
                        function: &linked.function, block: id, source, context, target,
                        readonly: input.readonly, max_targets: input.limits.max_indirect_targets,
                    }) {
                        Ok(found) => {
                            let mut candidates = BTreeSet::new();
                            let mut exhaustive_reply = found.exhaustive;
                            for target in found.targets {
                                if candidates.insert(target)
                                    && candidates.len() > input.limits.max_indirect_targets
                                {
                                    candidates.remove(&target);
                                    self.report(source, None, DiagnosticKind::IndirectLimit);
                                    exhaustive_reply = false;
                                    break;
                                }
                            }
                            exhaustive = self.candidates(
                                input, &mut round, &mut exit, &candidates, exhaustive_reply,
                            )?;
                        }
                        Err(error) => self.report(source, None, DiagnosticKind::ResolverFailed(error)),
                    }
                }
                if exhaustive {
                    if let Some(last) = exit.dispatch.last_guard {
                        round.close.push((site.0, last));
                    }
                } else {
                    round.issues.push((source, None, DiagnosticKind::ResidualIndirect));
                }
                if !exit.dispatch.attempted.is_empty() {
                    self.dispatch.insert(exit.location, exit.dispatch);
                }
            }
            if round.grew { continue; }
            for (source, target, kind) in round.issues { self.report(source, target, kind); }
            if round.close.is_empty() { return Ok(linked); }
            for (window, guard) in round.close {
                dispatch::close(self.units.get_mut(&window).ok_or("missing dispatch window")?, guard)?;
            }
            // Remove proven-dead residual arms only after the explored graph has
            // stabilized. New local backedges can otherwise invalidate earlier facts.
            return view::with_sources(self.entry, &self.units, &input.image);
        }
    }

    fn candidates<D>(
        &mut self,
        input: &mut Inputs<'_, '_, '_, D>,
        round: &mut Round,
        exit: &mut Exit,
        candidates: &BTreeSet<Address>,
        mut exhaustive: bool,
    ) -> Result<bool, String>
    where D: FnMut(Address) -> Result<Option<Lifted>, String>,
    {
        for &target in candidates {
            if exit.dispatch.accepted.contains(&target) { continue; }
            if exit.dispatch.attempted.contains(&target) {
                exhaustive = false;
                continue;
            }
            if exit.dispatch.attempted.len() == input.limits.max_indirect_targets {
                self.report(exit.source, None, DiagnosticKind::IndirectLimit);
                exhaustive = false;
                break;
            }
            exit.dispatch.attempted.insert(target);
            let admitted = if view::fits(exit.width, target.pc) {
                self.admit(input, target, GUARD_BLOCKS)
            } else {
                Err(DiagnosticKind::InvalidTarget)
            };
            let exits = match admitted {
                Ok(exits) => exits,
                Err(kind) => {
                    exhaustive = false;
                    self.report(exit.source, Some(target), kind);
                    continue;
                }
            };
            let (window, old) = exit.location;
            let unit = self.units.get_mut(&window).ok_or("missing indirect source window")?;
            let ids = self.ids.entry(window).or_insert_with(|| ValueIds::new(&unit.function));
            exit.location.1 = dispatch::guard(unit, old, target, exit.width, ids)?;
            exit.dispatch.last_guard = Some(old);
            exit.dispatch.accepted.insert(target);
            self.blocks += GUARD_BLOCKS;
            round.grew = true;
            self.follow(input, exits);
        }
        Ok(exhaustive)
    }
}

struct Exit {
    location: Location,
    source: Address,
    width: Width,
    dispatch: Dispatch,
}

#[derive(Default)]
struct Round {
    grew: bool,
    close: Vec<Location>,
    issues: Vec<(Address, Option<Address>, DiagnosticKind)>,
}
