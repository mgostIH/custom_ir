//! Borrowed, single-function presentation plan. Only L1 owns operations,
//! operands and transfers; this layer selects views and their layout.
#[path = "_expr.rs"]
pub(super) mod expr;
#[path = "normalize.rs"]
mod normalize;
#[path = "render/region.rs"]
mod region;
#[path = "render/forward.rs"]
mod forward;
use super::{render::{field_name, identifier}, status::StatusRegisterModel};
use super::{
    PresentationOverlay, PseudoOptions, calls,
    cfg::{Cfg, NaturalLoop, index},
    facts::{
        Def, FlagObservations, Values, abi_elisions, elide_producers, entry_read, flag_writes,
        elide_status, register_unchanged, resolve_alias, scratch, unchanged_between, undefined_flags, value,
    },
    mechanics::{Mechanics, Preservation, ReturnValue, call_preservation, call_preserves},
    predicate::{FpPredicate, Guard, Match, Predicate},
};
use crate::dossier::Input;
use ir_analysis::effects::Effects;
use ir_core::{
    ast::*,
    provenance::{Address, Provenance, Site},
};
use ir_index::{display::Offset, overlay::{
    AnchorResolution, AnchoredLocal, FrameSlotAnchor, LocalAnchor, OrphanReason, SiteCandidate, resolve_local_anchor,
}};
use ir_passes::ReadOnlyImage;
use std::{
    borrow::Cow,
    cell::OnceCell,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
};

pub(super) type GuardEdges<'a> = (Guard<'a>, &'a Edge, &'a Edge, Option<usize>);

/// A pending SCC label is occupied for region matching but still lies in
/// the output stream. Reserving it must never make two other blocks adjacent.
struct Placement {
    occupied: Vec<bool>,
    pending: Vec<bool>,
    fallthrough: Option<usize>,
}

impl Placement {
    fn new(mut occupied: Vec<bool>, regions: Option<&ir_analysis::region::RegionTree>) -> Self {
        let mut pending = vec![false; occupied.len()];
        if let Some(tree) = regions {
            for scc in tree.loops.values().filter(|scc| scc.irreducible) {
                for &block in &scc.body {
                    let i = index(block);
                    if !occupied[i] {
                        pending[i] = true;
                        occupied[i] = true;
                    }
                }
            }
        }
        Self { occupied, pending, fallthrough: None }
    }

    /// The range ends at the prospective successor. A speculative branch
    /// can claim intervening blocks, but not a reserved label.
    fn can_follow(&self, mut before: std::ops::Range<usize>, planned: impl Fn(usize) -> bool) -> bool {
        before.start <= before.end && !self.occupied[before.end]
            && before.all(|i| !self.pending[i] && (self.occupied[i] || planned(i)))
    }
}

pub(super) struct FieldLabel<'a> {
    pub(super) name: Cow<'a, str>,
    pub(super) ty: Option<&'a str>,
    pub(super) evidence: &'static str,
    pub(super) alternatives: Option<String>,
}

impl FieldLabel<'_> {
    pub(super) fn inferred(&self) -> bool {
        matches!(self.evidence, "Retypd" | "indexed Retypd")
    }
}

struct FrameCoordinates<'a, 'b> {
    frame: &'a ir_analysis::frame::Frame,
    adrift: Option<&'b [bool]>,
}

impl FrameCoordinates<'_, '_> {
    pub(super) fn is_adrift(&self, n: usize) -> bool {
        self.adrift.is_some_and(|adrift| adrift[n])
    }
}

#[derive(Clone, Copy)]
pub(super) enum MemoryAddress<'a> {
    Field(&'a Operand, i64),
    Indexed(&'a Operand, u64),
    Local(i64),
    Stack(i64),
}

pub(super) fn emitted_operands<'a>(
    addresses: &HashMap<Site, MemoryAddress<'a>>, rewrites: &HashMap<Site, expr::Rewrite<'a>>,
    site: Site, inst: &'a Inst,
) -> impl Iterator<Item = &'a Operand> + use<'a> {
    let rewrite = rewrites.get(&site).map(expr::Rewrite::operands);
    let (base, skip) = if rewrite.is_some() {
        (None, inst.args.len())
    } else {
        match addresses.get(&site) {
            Some(MemoryAddress::Field(base, _) | MemoryAddress::Indexed(base, _)) => (Some(*base), 1),
            Some(MemoryAddress::Local(_) | MemoryAddress::Stack(_)) => (None, 1),
            None => (None, 0),
        }
    };
    rewrite.into_iter().flatten().chain(base).chain(inst.args.iter().skip(skip))
}

pub(super) struct Dispatch<'body, 'label> {
    pub(super) base: &'body Operand,
    pub(super) vptr: Option<i64>,
    pub(super) offset: i64,
    pub(super) field: Option<FieldLabel<'label>>,
    pub inline: bool,
}

/// A non-executable layout stream. Control actions borrow L1 edges; a bind
/// is always a single parallel transfer, never a sequence of assignments.
type Layout<'a> = Vec<Step<'a>>;
#[derive(Clone, Copy)]
pub(super) enum Step<'a> {
    Block(usize), Label(usize), Instructions(usize),
    Term(usize), Guard(usize), Call(usize),
    Linear { n: usize, bind: bool },
    Preheader(usize),
    Bind(&'a Edge, Option<Site>), Goto(&'a Edge, Option<Site>), Join(usize),
    If(usize, bool), ElseIf, Else, Close,
    Switch((Option<&'a Operand>, &'a Operand)),
    Case(usize, (Option<u64>, u64)), Default, Break,
    While(usize, bool), Do, DoWhile(usize, bool, Option<usize>),
    LoopTest(usize, bool), Continue,
    Loop, Backedge,
}

impl Step<'_> {
    /// A switch-arm jump, preheader or split backedge can be represented
    /// solely by a binding, a fallthrough or a loop test.
    fn structured_jump(self) -> Option<usize> {
        if let Self::Linear { n, .. } | Self::Preheader(n) | Self::DoWhile(_, _, Some(n)) = self {
            return Some(n);
        }
        if let Self::Bind(_, Some(Site::Term(b))) | Self::Goto(_, Some(Site::Term(b))) = self {
            return Some(index(b));
        }
        None
    }
}

/// Inputs with their L1 widths and the existing open structural observations.
#[derive(Default)]
pub(super) struct Signature<'a> {
    pub regs: Vec<RegId>,
    pub open: bool,
    pub capabilities: Option<&'a ir_analysis::Signature>,
}

/// Keep the original geometry even for an unprojected memory operand.
pub(super) struct AccessView<'a> {
    pub access: Access,
    pub address: &'a Operand,
    pub field: Option<FieldLabel<'a>>,
    pub strided: Option<&'a ir_analysis::StridedAccess>,
    pub array_note: Option<String>,
}

/// Orthogonal sources, bound to this exact selected body. Provenance is
/// keyed by L1 Site, not just PC (multiple effects can share one PC).
pub(super) struct Annotations<'a> {
    pub provenance: Option<&'a Provenance>,
    pub proofs: Option<&'a super::FunctionProofs>,
    pub fallback_run: Option<&'a super::ProofAuthority>,
    pub trace: Option<super::TracePresentation<'a>>,
}

pub(super) struct LocalNote<'a> {
    pub local: &'a AnchoredLocal,
    pub resolution: AnchorResolution,
}

impl LocalNote<'_> {
    pub fn status(&self) -> (&'static str, Option<OrphanReason>) {
        match self.resolution {
            AnchorResolution::ExactBody => ("exact", None),
            AnchorResolution::UniqueDisplayRemap => ("remapped", None),
            AnchorResolution::Orphaned(reason) => ("orphaned", Some(reason)),
        }
    }

    pub fn hint(&self) -> String {
        use std::fmt::Write;
        let local = self.local;
        let mut hint = match &local.anchor {
            LocalAnchor::Frame(f) => {
                let scope = f.scope_end_offset.map(|e| format!("..{}", Offset(e.into()))).unwrap_or_default();
                format!("frame[entry_sp{}{scope}:bv{}]", Offset(f.entry_sp_offset.into()), f.width_bits)
            }
            LocalAnchor::AbiParam(p) => format!("abi[{}]", p.reg),
            LocalAnchor::MachineOrigin(o) => format!("origin[{:#x}/ctx{}@{}.{}.{}:bv{}]",
                o.window_pc, o.window_ctx, o.local_site, o.phase, o.op_ordinal, o.width_bits),
        };
        let _ = write!(hint, " = {}", local.name.value);
        if let Some(ty) = &local.type_hint { let _ = write!(hint, " type={}", ty.value); }
        if let Some(en) = &local.enum_ref { let _ = write!(hint, " enum={en}"); }
        if let Some(body) = &local.body_id { let _ = write!(hint, " body={body:.8}"); }
        let _ = write!(hint, " [overlay:{}]", local.name.provenance);
        hint
    }
}

pub(super) struct PseudoPlan<'a> {
    pub input: &'a Input<'a>,
    pub entry: Address,
    pub opts: PseudoOptions<'a>,
    pub overlay: Option<&'a dyn PresentationOverlay>,
    pub annotations: Annotations<'a>,
    pub effects: &'a BTreeMap<Address, Effects>,
    pub effects_error: Option<&'a str>,
    pub(super) image: &'a ReadOnlyImage<'a>,
    pub(super) body: &'a Function,
    pub(super) cfg: Cfg,
    pub(super) regions: Option<ir_analysis::region::RegionTree>,
    pub(super) values: Values<'a>,
    pub(super) dead: Vec<Vec<bool>>,
    pub(super) folded: HashMap<ValueId, expr::Size>,
    pub(super) return_joins: HashMap<usize, usize>,
    pub(super) uses: HashMap<ValueId, (Site, usize)>,
    pub(super) comparisons: Vec<Option<Predicate<'a>>>,
    pub(super) fp_comparisons: Vec<Option<FpPredicate<'a>>>,
    pub(super) guards: Vec<Option<GuardEdges<'a>>>,
    pub(super) mechanics: Mechanics<'a>,
    pub(super) rendered: Vec<Vec<&'a Operand>>,
    pub(super) call_args: Vec<calls::CallArgs>,
    pub(super) short_call_notes: bool,
    pub(super) live_params: HashSet<ValueId>,
    pub(super) addresses: HashMap<Site, MemoryAddress<'a>>,
    pub(super) display_types: super::display_types::PropagatedTypes,
    pub(super) node_values: HashMap<ir_analysis::Node, Vec<ValueId>>,
    pub(super) stack_reads: HashMap<ValueId, i64>,
    pub(super) local_anchor: Option<i64>,
    pub(super) aliases: HashMap<ValueId, &'a Operand>,
    pub(super) rewrites: HashMap<Site, expr::Rewrite<'a>>,
    pub(super) entry_params: BTreeMap<RegId, Option<Width>>,
    pub(super) entry_aliases: HashMap<RegId, Cow<'a, str>>,
    pub(super) resolved_locals: HashMap<i64, &'a str>,
    pub(super) local_notes: Vec<LocalNote<'a>>,
    pub(super) elided_status: super::facts::ElidedStatus,
    pub(super) folded_call_reads: bool,
    pub(super) signature: Signature<'a>,
    pub(super) accesses: HashMap<Site, AccessView<'a>>,
    pub(super) immutable_reads: HashMap<Site, super::schedule::ImmutableRead>,
    pub(super) layout: Layout<'a>,
    pub(super) repeated: HashSet<usize>,
    pub(super) elided_flags: bool,
    pub(super) dispatches: HashMap<usize, Dispatch<'a, 'a>>,
    pub(super) status_model: Option<StatusRegisterModel>,
    pub(super) dominated_controls: usize,
    pub(super) retained_summaries: Vec<Option<RetainedCallSummary<'a>>>,
    pub(super) retained_sites: HashSet<Site>,
    pub(super) statements: Vec<Vec<Statement<'a>>>,
    pub(super) terms: Vec<PlanDisposition>,
    pub(super) folded_assignments: HashSet<Site>,
}

impl<'a> PseudoPlan<'a> {
    #[allow(
        clippy::too_many_arguments,
        reason = "borrowed report inputs and the selected body"
    )]
    pub(super) fn build(
        input: &'a Input<'a>,
        entry: Address,
        body: &'a Function,
        opts: &PseudoOptions<'a>,
        overlay: Option<&'a dyn PresentationOverlay>,
        image: &'a ReadOnlyImage<'a>,
        effects: &'a BTreeMap<Address, Effects>,
        register_names: &OnceCell<HashSet<&'static str>>,
        observations: FlagObservations<'_>,
    ) -> Result<Self, String> {
        let cfg = Cfg::new(body);
        let values = Values::new(body);
        let matcher = Match {
            values: &values,
            body,
            cfg: &cfg,
            input,
            entry,
            adrift: observations.reads.adrift(entry),
        };
        let mut guards: Vec<_> = (0..body.blocks.len())
            .map(|n| (!opts.strict).then(|| matcher.guard(n)).flatten())
            .collect();
        let mut repeated = if !opts.strict && abi_elisions(input) {
            forward::dominated_guards(&matcher, &mut guards)
        } else { HashSet::new() };
        // A proven predicate may discharge a bare terminal edge, never
        // a trap callback or its register snapshot. Keep those inline.
        for (n, guard) in guards.iter_mut().enumerate() {
            if let Some((Guard::Alignment { proved, .. } | Guard::ControlState { proved, .. }, trap, ..)) = guard
                && *proved && body.blocks[index(trap.block)].insts.iter().any(|i| !i.op.is_total_pure())
            {
                *proved = false;
                repeated.remove(&n);
            }
        }
        let mut hidden = vec![false; body.blocks.len()];
        // Rendering an inline guard does not discharge the fault's reaching
        // state, even for an empty trap_exit without a host callback.
        let mut omitted = vec![false; body.blocks.len()];
        for (guard, trap, _, _) in guards.iter().flatten() {
            hidden[index(trap.block)] = true;
            omitted[index(trap.block)] = guard.proved();
        }
        let callbacks: Vec<_> = body.blocks.iter().enumerate().map(|(n, b)| {
            hidden[n] && !omitted[n] && observations.reads.hidden_callback(entry, BlockId(n as u32), &b.insts)
        }).collect();
        // Inline terminal control guards are not additional normal loop exits.
        // Other terminating branches keep their original CFG geometry.
        let folded_loop_guard = |n: usize| guards[n].is_some_and(|(guard, trap, _, _)| {
            matches!(guard, Guard::Alignment { proved: true, .. } | Guard::ControlState { .. })
                || matches!(body.blocks[index(trap.block)].term, Term::Jump(_))
        });
        let loop_cfg = (!opts.strict && cfg.loops.iter().any(Option::is_some)
            && (0..body.blocks.len()).any(folded_loop_guard))
            .then(|| Cfg::with_edges(body, |n, i| {
                !folded_loop_guard(n) || guards[n].is_some_and(|(_, _, go, _)| {
                    body.blocks[n].term.edges().nth(i).is_some_and(|e| std::ptr::eq(e, go))
                })
            }));
        let tails = if opts.strict { Vec::new() } else {
            let sites = observations.reads.tails(entry);
            if sites.is_empty() { vec![false; body.blocks.len()] } else { sites.to_vec() }
        };
        let call_args = if opts.strict { Vec::new() } else { calls::call_evidence(input, entry, body, effects, observations.reads, &tails) };
        let mut dead = if opts.strict {
            body.blocks.iter().map(|b| vec![false; b.insts.len()]).collect()
        } else {
            flag_writes(body, input, &cfg, &values, effects, entry, observations, &omitted, &tails, &call_args)
        };
        let elided = !opts.strict && body.blocks.iter().enumerate().any(|(n, block)| {
            !hidden[n] && block.insts.iter().zip(&dead[n]).any(|(i, &dead)| dead && matches!(i.op, Op::WriteReg(..)))
        });
        let comparisons: Vec<_> = body.blocks.iter().zip(&guards).map(|(b, guard)| {
            if !opts.strict && guard.is_none() && let Term::BranchIf { cond, .. } = &b.term {
                matcher.predicate(cond)
            } else { None }
        }).collect();
        let fp_comparisons: Vec<_> = body.blocks.iter().zip(&guards).zip(&comparisons).map(|((b, guard), cmp)| {
            if !opts.strict && guard.is_none() && cmp.is_none() && let Term::BranchIf { cond, .. } = &b.term {
                matcher.fp_predicate(cond)
            } else { None }
        }).collect();
        let mechanics = if opts.strict {
            Mechanics::default()
        } else {
            Mechanics::plan(input, entry, body, &cfg, &values, &mut dead, observations.reads.retains_state(entry),
                tails, &call_args, observations.registers)
        };
        let rendered = if opts.strict { Vec::new() } else {
            body.blocks.iter().enumerate().map(|(n, b)| {
                let mut args = Vec::new();
                if hidden[n] { return args; }
                if let Some((guard, _, _, _)) = guards[n] {
                    match guard {
                        Guard::Alignment { ptr, proved: false, .. } | Guard::ControlState { capture: ptr, proved: false, .. } => args.push(ptr),
                        Guard::Fault { cond, .. } => args.push(cond),
                        Guard::Alignment { proved: true, .. } | Guard::ControlState { proved: true, .. } => {}
                    }
                } else if let Some(ret) = &mechanics.returns[n] {
                    args.extend(ret.iter().filter_map(|r| r.operand()));
                } else if let Some(p) = comparisons[n] {
                    args.extend([p.lhs, p.rhs]);
                } else if let Some(fp) = fp_comparisons[n] {
                    args.extend([fp.lhs, fp.rhs]);
                } else {
                    match &b.term {
                        Term::BranchIf { cond, .. } => args.push(cond),
                        Term::Call { context, target, .. } | Term::IndirectJump { context, target } =>
                            args.extend([context, target]),
                        Term::Return(values) => args.extend(values),
                        Term::Jump(_) | Term::TrapExit(_) => {}
                    }
                }
                args
            }).collect()
        };
        let mut listing = Self {
            input,
            entry,
            opts: *opts,
            overlay,
            image,
            body,
            cfg,
            values,
            dead,
            effects_error: None,
            folded: HashMap::new(),
            return_joins: HashMap::new(),
            uses: HashMap::new(),
            comparisons,
            fp_comparisons,
            guards,
            annotations: Annotations {
                provenance: input.provenance.get(&entry),
                proofs: opts.proofs_for(input, entry),
                fallback_run: None,
                trace: input.supplements.trace,
            },
            effects,
            mechanics,
            rendered,
            call_args,
            short_call_notes: false,
            live_params: HashSet::new(),
            addresses: HashMap::new(),
            display_types: super::display_types::PropagatedTypes::default(),
            node_values: HashMap::new(),
            stack_reads: HashMap::new(),
            local_anchor: None,
            aliases: HashMap::new(),
            rewrites: HashMap::new(),
            entry_params: BTreeMap::new(),
            entry_aliases: HashMap::new(),
            resolved_locals: HashMap::new(),
            local_notes: Vec::new(),
            elided_status: super::facts::ElidedStatus::default(),
            folded_call_reads: false,
            signature: Signature::default(),
            accesses: HashMap::new(),
            immutable_reads: HashMap::new(),
            layout: Vec::new(),
            regions: (!opts.strict).then(|| ir_analysis::region::RegionTree::build(body)).transpose()?,
            repeated,
            elided_flags: elided,
            dispatches: HashMap::new(),
            status_model: StatusRegisterModel::fp(input),
            dominated_controls: 0,
            retained_summaries: Vec::new(),
            retained_sites: HashSet::new(),
            statements: Vec::new(),
            terms: Vec::new(),
            folded_assignments: HashSet::new(),
        };
        for (n, b) in body.blocks.iter().enumerate() {
            for (i, inst) in b.insts.iter().enumerate() {
                if let Op::ReadMem(access) | Op::WriteMem(access) = inst.op {
                    let site = Site::Inst(BlockId(n as u32), i);
                    if matches!(inst.op, Op::ReadMem(_)) && !observations.reads.retains_state(entry)
                        && let Some(witness) = listing.immutable_read(&inst.args[0], access)
                    {
                        listing.immutable_reads.insert(site, witness);
                    }
                    listing.accesses.insert(site, AccessView {
                        access,
                        address: &inst.args[0],
                        field: None,
                        strided: input.analysis.strided.get(&(entry, site)),
                        array_note: None,
                    });
                }
            }
        }
        let deferred_locals = if !opts.strict {
            let host_observed = observations.reads.retains_state(entry);
            let coordinates = listing.frame_coordinates(observations.reads);
            let body_id = overlay.and_then(|_| input.functions.body_id(&entry)).map(|id| {
                use std::fmt::Write;
                let mut s = String::with_capacity(64);
                for b in id.digest() { let _ = write!(s, "{b:02x}"); }
                s
            });
            if let Some(overlay) = listing.overlay {
                let first_site = (entry, Site::Inst(BlockId(0), 0));
                let last_site = (entry, Site::Term(BlockId(u32::MAX)));
                let has_strided = input.analysis.strided.range(first_site..=last_site).next().is_some();
                if has_strided {
                    for (&(_, id), &node) in input.analysis.values.range((entry, ValueId(0))..=(entry, ValueId(u32::MAX))) {
                        listing.node_values.entry(node).or_default().push(id);
                    }
                    for ids in listing.node_values.values_mut() {
                        ids.sort_unstable_by_key(|v| v.0);
                        ids.dedup();
                    }
                }
                let ptr_storage_width = match input.abi.pointer_displacement {
                    arch_common::PointerDisplacement::Native => input.abi.pointer_width,
                    arch_common::PointerDisplacement::SignExtended(w) => w,
                };
                listing.display_types = super::display_types::PropagatedTypes::compute(
                    entry,
                    body,
                    &listing.cfg,
                    &listing.values,
                    &listing.aliases,
                    &input.analysis.strided,
                    &listing.node_values,
                    overlay,
                    input.abi.pointer_width,
                    ptr_storage_width,
                    body_id.as_deref(),
                    |inst, site| listing.param_origin(inst, site),
                    |reg| listing.reg(reg).into_owned(),
                );
            }
            listing.plan_memory_addresses(host_observed, coordinates.as_ref());
            for (n, b) in body.blocks.iter().enumerate() {
                if let Some(base) = listing.call_dispatch(n, &b.term).map(|dispatch| dispatch.base) {
                    listing.rendered[n].push(base);
                }
            }
            listing.plan_calls();
            listing.clean_producers(&hidden);
            if !listing.mechanics.link_carriers.is_empty() {
                for &(b, i, reg) in &listing.mechanics.link_carriers {
                    let n = index(b);
                    if !body.blocks[n].insts.iter().enumerate().skip(i + 1)
                        .any(|(j, inst)| !listing.dead[n][j] && matches!(inst.op, Op::ReadReg(r, _) if r == reg))
                    {
                        listing.dead[n][i] = true;
                    }
                }
                listing.clean_producers(&hidden);
            }
            if StatusRegisterModel::fp(input).is_some() && abi_elisions(input) {
                let controls: Vec<_> = listing.guards.iter().map(|g| match g {
                    Some((Guard::ControlState { capture: control, .. }, ..)) => Some(*control),
                    _ => None,
                }).collect();
                let edge_starts = listing.push_live_edges(&hidden);
                let calls = &listing.call_args;
                (listing.aliases, listing.elided_status) = elide_status(input, entry, body, &listing.cfg, &listing.values, &mut listing.dead,
                    &listing.rendered, Some(&edge_starts), &controls, |n, reg| {
                        let call = &calls[n];
                        callbacks[n] || call.observation.retains_state() || observations.reads.observes_fp_status(entry, BlockId(n as u32), call.target)
                            || call.target.is_none_or(|target| !input.functions.contains_key(&target))
                                && call.extra_reads.contains(&reg)
                    },
                    &listing.mechanics.tails, &omitted, observations.reads.observes_fp_return(entry));
                listing.pop_live_edges(edge_starts);
                if listing.elided_status.elided > 0 || !listing.aliases.is_empty() { listing.clean_producers(&hidden); }
            }
            if super::facts::frame_elisions(input, entry) {
                listing.elide_register_writes(&omitted, observations.registers);
                listing.clean_producers(&hidden);
                listing.plan_call_outputs(observations, &hidden, &callbacks);
                listing.fold_call_assignments();
                listing.clean_producers(&hidden);
                // Only rendered captures demand SP. Return-address mechanics and
                // substituted entry-relative addresses have already been selected.
                let sp = input.abi.stack_pointer;
                if !host_observed && !input.analysis.unmodeled.contains(&entry)
                    // A stack-return proof includes the pop. Link-register
                    // returns prove the PC, not the caller's restored SP.
                    && input.analysis.frames.get(&entry).is_some_and(|frame| frame.stack_pointer() == Some(sp)
                        && (matches!(input.abi.return_address, arch_common::ReturnAddress::Stack { .. })
                            || frame.preserved_registers.contains(&sp)))
                    && !observations.registers.is_some_and(|regs| regs.contains_key(&sp))
                {
                    listing.elide_writes([sp], &omitted, observations.registers);
                    listing.clean_producers(&hidden);
                }
            } else {
                listing.plan_call_outputs(observations, &hidden, &callbacks);
            }
            for (n, arg) in listing.mechanics.call_stack.iter().enumerate() {
                if let Some((base, _)) = arg { listing.rendered[n].push(base); }
            }
            let old_aliases = listing.aliases.len();
            if let Some(coordinates) = &coordinates { listing.forward_loads(coordinates); }
            listing.forward_parameters();
            listing.compress_aliases();
            listing.plan_expressions(&hidden);
            listing.forward_status_projections(&hidden);
            if !listing.rewrites.is_empty() || listing.aliases.len() != old_aliases { listing.clean_producers(&hidden); }
            listing.plan_entry_params();
            listing.plan_entry_aliases(register_names);
            listing.push_live_edges(&hidden);
            listing.fold(!host_observed && abi_elisions(input));
            // Keep the original displacement base even if a later summary hides
            // its lowest slot. Unannotated listings also keep the legacy legend.
            listing.local_anchor = listing.addresses.iter().filter_map(|(&site, addr)| listing.visible_local(site, addr)).min();
            overlay.map(|o| o.local_anchors(entry)).filter(|locals| !locals.is_empty())
                .map(|locals| (locals, body_id, coordinates.map(|c| c.frame)))
        } else { None };
        listing.signature = Signature {
            regs: calls::ordered_args(input.abi, |r| listing.entry_params.contains_key(&r)),
            open: !opts.strict && (listing.entry_params.values().any(Option::is_none)
                || effects.get(&entry).is_none_or(|e| !e.register_transfer_safe() || e.register_inputs_open || e.direct_inputs_incomplete)),
            capabilities: input.analysis.signatures.get(&entry),
        };
        listing.dominated_controls = listing.repeated.iter()
            .filter(|&&n| matches!(listing.guards[n], Some((Guard::ControlState { .. }, ..)))).count();
        for (n, b) in body.blocks.iter().enumerate() {
            if let Some(dispatch) = listing.call_dispatch(n, &b.term) {
                listing.dispatches.insert(n, dispatch);
            }
        }
        if !opts.strict && !opts.verbose {
            listing.plan_return_joins(&mut hidden);
            listing.plan_call_legend();
            listing.plan_retained_summaries();
        }
        if let Some((locals, body_id, frame)) = deferred_locals {
            // A retained push replaces the memory access, so it cannot carry a
            // local name or justify a legend for an otherwise fully named body.
            listing.plan_locals(locals, body_id.as_deref(), frame, register_names);
            if !listing.addresses.iter().any(|(&site, addr)| listing.visible_local(site, addr)
                .is_some_and(|off| !listing.resolved_locals.contains_key(&off))) {
                listing.local_anchor = None;
            }
        }
        listing.layout = listing.structure(loop_cfg.as_ref().unwrap_or(&listing.cfg), hidden);
        listing.account();
        listing.verify_accounting(body)?;
        Ok(listing)
    }

    fn structure(&self, structure: &Cfg, hidden: Vec<bool>) -> Layout<'a> {
        let body = self.body;
        let opts = self.opts;
        let cfg = &self.cfg;
        let mut steps = Vec::with_capacity(body.blocks.len() * 2);
        let out = &mut steps;
        let mut placement = Placement::new(hidden, self.regions.as_ref());
        for n in 0..body.blocks.len() {
            if std::mem::take(&mut placement.pending[n]) {
                out.push(Step::Block(n));
                out.push(Step::Term(n));
                continue;
            }
            if placement.occupied[n] {
                continue;
            }
            if !opts.strict && self.loop_at(out, structure, n, None, &mut placement) {
                continue;
            }
            if placement.fallthrough.take() == Some(n) {
                out.push(Step::Instructions(n));
            } else {
                out.push(Step::Block(n));
            }
            let emitted = &mut placement.occupied;
            emitted[n] = true;
            let mut n = n;
            if !opts.verbose {
                while let Some((_, _, go, _)) = self.guards[n] {
                    let next = index(go.block);
                    if emitted[next] || cfg.pred[next].as_slice() != [n] || !go.args.is_empty() { break; }
                    out.push(Step::Guard(n));
                    out.push(Step::Instructions(next));
                    emitted[next] = true;
                    n = next;
                }
            }
            if !opts.strict && !opts.verbose {
                while let Term::Jump(edge) | Term::Call { continuation: edge, .. } = &body.blocks[n].term {
                    let next = index(edge.block);
                    if emitted[next] || cfg.pred[next].as_slice() != [n] || next == 0
                        || self.edge_args(edge).next().is_some() || structure.loops[next].is_some()
                        || self.guards[next].is_some()
                    { break; }
                    self.region_linear_term(out, n, false);
                    out.push(Step::Instructions(next));
                    emitted[next] = true;
                    n = next;
                }
            }
            // A unique adjacent preheader can initialize the loop's bindings
            // directly, without a jump to the next printed label.
            if !opts.strict && !opts.verbose && let Term::Jump(edge) = &body.blocks[n].term {
                let header = index(edge.block);
                if header > n && placement.can_follow(0..header, |_| false)
                    && let Some(lp) = &structure.loops[header]
                    && structure.pred[header].iter().filter(|p| lp.latches.binary_search(p).is_err()).copied().eq([n])
                    && self.loop_at(out, structure, header, Some(n), &mut placement)
                { continue; }
            }
            if !opts.strict
                && (self.switch(out, n, &mut placement.occupied) || self.if_at(out, n, &mut placement))
            {
                continue;
            }
            out.push(Step::Term(n));
        }
        steps
    }

    pub(super) fn sat_proofs(&self) -> Option<&'a super::FunctionProofs> {
        self.annotations.proofs.filter(|proofs| proofs.authority.is_verified_sat())
    }

    /// Forward only projections proved identical on this path. An FP
    /// completion can supply its new C bit on the success edge, never at the
    /// trap or across a resuming callback. Repeated rounding conversions
    /// must refer to the very same immutable SSA capture.
    fn forward_status_projections(&mut self, hidden: &[bool]) {
        let Some(model) = self.status_model else { return; };
        if self.sat_proofs().is_some() || self.rewrites.is_empty() { return; }
        let mut modes = HashMap::new();
        let edges = self.rewrites.values().any(|r| matches!(r, expr::Rewrite::Rounding(_)))
            .then(|| self.push_live_edges(hidden));
        for (n, block) in self.body.blocks.iter().enumerate() {
            for (i, inst) in block.insts.iter().enumerate() {
                if self.dead[n][i] { continue; }
                if let Op::Extract { lo, width: Width::B1 } = inst.op
                    && 1u64.checked_shl(lo.into()) == Some(model.condition)
                    && let Some(Def { site: site @ Site::Inst(b, _), .. }) = self.values.def(&inst.args[0])
                    && let Some(expr::Rewrite::FpStatus(update)) = self.rewrites.get(&site)
                    && let Some(c) = update.condition
                    && let Some((Guard::Fault { cond, trap_on_true: true }, trap, _, _)) = self.guards[index(b)]
                    && cond == update.trap && n != index(b) && n != index(trap.block)
                    && matches!(self.body.blocks[index(trap.block)].term, Term::TrapExit(_))
                    && self.cfg.dominates(index(b), n)
                {
                    self.aliases.insert(inst.results[0].id, c);
                }
            }
            if edges.is_none() { continue; }
            let args = block.insts.iter().enumerate().filter(|(i, _)| !self.dead[n][*i])
                .flat_map(|(i, inst)| emitted_operands(&self.addresses, &self.rewrites, Site::Inst(BlockId(n as u32), i), inst))
                .chain(self.rendered[n].iter().copied());
            for arg in args {
                let mode = resolve_alias(&self.aliases, arg);
                if self.values.width(mode) == Width::B3
                    && let Some(Def { site: site @ Site::Inst(b, at), .. }) = self.values.def(mode)
                    && !self.dead[index(b)][at]
                    && let Some(expr::Rewrite::Rounding(word)) = self.rewrites.get(&site)
                {
                    // The mode is a pure projection of one immutable SSA
                    // capture. Only a dominating conversion can replace it.
                    let capture = resolve_alias(&self.aliases, word);
                    let first = modes.entry(capture).or_insert((b, at, mode));
                    if first.2 != mode {
                        let later = if b == first.0 && at < first.1
                            || b != first.0 && self.cfg.dominates(index(b), index(first.0))
                        {
                            std::mem::replace(first, (b, at, mode)).2
                        } else if b == first.0 || self.cfg.dominates(index(first.0), index(b)) {
                            mode
                        } else { continue };
                        self.aliases.insert(value(later).expect("rounding definition"), first.2);
                    }
                }
            }
        }
        if let Some(starts) = edges { self.pop_live_edges(starts); }
        self.compress_aliases();
    }
}

impl<'a> PseudoPlan<'a> {
    /// Offset-based rendering and disjointness proofs both need the
    /// recovered entry-SP coordinate to survive every path to the site.
    fn frame_coordinates<'b>(&self, reads: &'b super::facts::CallFlagReads) -> Option<FrameCoordinates<'a, 'b>> {
        let frame = self.input.analysis.frames.get(&self.entry)?;
        let abi = self.input.abi;
        if !super::facts::frame_elisions(self.input, self.entry) || frame.slots.is_empty() || frame.contract() != self.input.frame
            || frame.stack_pointer() != Some(abi.stack_pointer) || frame.stack_pointer_width() != Some(abi.pointer_width)
        { return None; }
        Some(FrameCoordinates { frame, adrift: reads.adrift(self.entry) })
    }

    fn plan_memory_addresses(&mut self, host_observed: bool, coordinates: Option<&FrameCoordinates<'_, '_>>) {
        if self.input.abi.pointer_displacement == arch_common::PointerDisplacement::Native
            && let Some(coordinates) = coordinates
        {
            let frame = coordinates.frame;
            use ir_analysis::frame::{SlotKind, SlotLifetime};
            // Aliasing loses the history of the bytes, not their addresses.
            // Only project those addresses through calls with recognized
            // machine setup, and never through a host-observable function.
            let stack = !host_observed && self.mechanics.call_pushes.iter().any(Option::is_some)
                && self.body.blocks.iter().zip(&self.mechanics.call_pushes).all(|(block, push)| {
                    !matches!(block.term, Term::Call { .. }) || push.is_some()
                });
            let sp = self.input.abi.stack_pointer;
            let width = self.input.abi.pointer_width;
            for slot in frame.slots.values().filter(|slot| {
                let bytes = i64::from(slot.width.bits().div_ceil(8));
                slot.kind == SlotKind::Local && (stack || slot.lifetime == SlotLifetime::NonEscaping)
                    && slot.offset.checked_add(bytes).is_some_and(|end| end <= 0)
            }) {
                let address = if slot.lifetime == SlotLifetime::NonEscaping {
                    MemoryAddress::Local(slot.offset)
                } else {
                    MemoryAddress::Stack(slot.offset)
                };
                for &site in slot.reads.iter().chain(&slot.writes) {
                    if let Site::Inst(block, i) = site && !coordinates.is_adrift(index(block)) {
                        self.addresses.insert(site, address);
                        if !stack { continue; }
                        // Recover the value of an actual SP capture from the
                        // proved address and its exact, full-width affine chain.
                        let inst = &self.body.blocks[index(block)].insts[i];
                        let mut base = &inst.args[0];
                        let mut offset = slot.offset;
                        while self.values.width(base) == width {
                            if let Some(def) = self.values.def(base) && def.inst.op == Op::ReadReg(sp, width) {
                                self.stack_reads.insert(def.inst.results[0].id, offset);
                                break;
                            }
                            let Some((arg, delta)) = self.values.base_offset(base) else { break; };
                            let Some(next) = offset.checked_sub(delta) else { break; };
                            (base, offset) = (arg, next);
                        }
                    }
                }
            }
        }
        for (n, b) in self.body.blocks.iter().enumerate() {
            for (i, inst) in b.insts.iter().enumerate() {
                if !matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_)) { continue; }
                let site = Site::Inst(BlockId(n as u32), i);
                if self.addresses.contains_key(&site) { continue; }
                let addr = &inst.args[0];
                let (base, offset) = self.values.base_offset(addr).unwrap_or((addr, 0));
                if let (Some(overlay), Op::ReadMem(access) | Op::WriteMem(access)) = (self.overlay, &inst.op)
                    && let Some(strided) = self.accesses.get(&site).and_then(|v| v.strided)
                    && let Some(note) = self.display_types.strided_note(overlay, strided, &self.node_values, *access)
                {
                    self.accesses.get_mut(&site).expect("memory site").array_note = Some(note);
                }
                if let Some(Def { inst, lane: 0, .. }) = self.values.def(addr)
                    && matches!(inst.op, Op::Binary(Binary::Add | Binary::Sub))
                    && expr::split_constant(&self.values, inst).is_some()
                    && self.affine_stack(inst).is_none()
                { continue; }
                let (Op::ReadMem(access) | Op::WriteMem(access)) = inst.op else { continue; };
                let field = self.field(base, offset, access);
                if field.as_ref().is_none_or(FieldLabel::inferred) && offset != 0
                    && self.values.width(base).bits() <= 64
                {
                    let absolute = Bits::from_u64(self.values.width(base), offset as u64).low_u64();
                    if self.image.ranges().iter().any(|&(start, bytes)| {
                        absolute.checked_sub(start).is_some_and(|off| off < bytes.len() as u64)
                    }) {
                        self.addresses.insert(site, MemoryAddress::Indexed(base, absolute));
                        continue;
                    }
                }
                if let Some(field) = field.filter(|f| offset != 0 || !f.inferred()) {
                    self.accesses.get_mut(&site).expect("memory site").field = Some(field);
                    self.addresses.insert(site, MemoryAddress::Field(base, offset));
                }
            }
        }
    }

    fn push_live_edges(&mut self, hidden: &[bool]) -> Vec<usize> {
        let body = self.body;
        let starts = self.rendered.iter().map(Vec::len).collect();
        for (n, b) in body.blocks.iter().enumerate() {
            if hidden[n] { continue; }
            let mut add_edge = |edge: &'a Edge| {
                self.rendered[n].extend(edge.args.iter().zip(&body.blocks[index(edge.block)].params)
                    .filter(|(_, param)| self.live_params.contains(&param.id)).map(|(arg, _)| arg));
            };
            if let Some((_, _, go, _)) = self.guards[n] { add_edge(go); }
            else { b.term.edges().for_each(add_edge); }
        }
        starts
    }

    fn pop_live_edges(&mut self, starts: Vec<usize>) {
        for (roots, start) in self.rendered.iter_mut().zip(starts) { roots.truncate(start); }
    }

    fn clean_producers(&mut self, hidden: &[bool]) {
        for (n, arg) in self.mechanics.call_stack.iter().enumerate() {
            if !hidden[n] && let Some((base, _)) = arg { self.rendered[n].push(base); }
        }
        let undef = |def: Def<'_>| undefined_flags(self.input, self.entry, &def.inst.op)
            && self.annotations.provenance.and_then(|p| p.get(&def.site))
                .is_some_and(|b| b.iter().any(ir_index::display::x86_undefined_flags));
        self.live_params = elide_producers(self.body, &self.values, &mut self.dead, &self.rendered, &self.aliases,
            |site, inst| emitted_operands(&self.addresses, &self.rewrites, site, inst), |def| {
                self.mechanics.reads.contains(&def.site) || self.immutable_reads.contains_key(&def.site)
                    || matches!(def.inst.op, Op::ReadReg(..))
            }, undef, |reg, width| super::facts::flag(self.input, reg, width) != 0);
        for (n, arg) in self.mechanics.call_stack.iter().enumerate() {
            if !hidden[n] && arg.is_some() { self.rendered[n].pop(); }
        }
    }

    // Collapse only wrapping operations in one bitvector ring. The base must
    // be a proved SP capture, never a converted pointer or a dynamic index.
    fn affine_stack(&self, inst: &Inst) -> Option<i64> {
        let abi = self.input.abi;
        let width = abi.pointer_width;
        if abi.pointer_displacement != arch_common::PointerDisplacement::Native
            || width != Width::B64 || inst.results.first()?.width != width
        { return None; }
        let mut current = inst;
        let mut offset = 0i64;
        for depth in 0..32 {
            if !matches!(current.op, Op::Binary(Binary::Add | Binary::Sub))
                || !current.args.iter().all(|arg| self.values.width(arg) == width) { return None; }
            let result = Operand::Value(current.results[0].id);
            let (base, delta) = self.values.base_offset(&result)?;
            offset = offset.wrapping_add(delta);
            let def = self.values.def(base)?;
            if def.inst.op == Op::ReadReg(abi.stack_pointer, width) {
                if let Some(start) = self.stack_reads.get(&def.inst.results[0].id) {
                    return Some(start.wrapping_add(offset));
                }
                return (depth != 0 && entry_read(self.input, self.body, &self.cfg, def.site, abi.stack_pointer)).then_some(offset);
            }
            current = def.inst;
        }
        None
    }

    fn plan_expressions(&mut self, hidden: &[bool]) {
        // Normalize the value DAG before computing flag demand and fold
        // budgets. A dead mask can be the only consumer of an overflow lane.
        normalize::dominated_constants(self);
        for (n, block) in self.body.blocks.iter().enumerate() {
            for (i, inst) in block.insts.iter().enumerate() {
                if self.dead[n][i] { continue; }
                let site = Site::Inst(BlockId(n as u32), i);
                if self.rewrites.contains_key(&site) { continue; }
                if let Some(arg) = normalize::identity(&self.values, &self.aliases, inst) {
                    self.aliases.entry(inst.results[0].id).or_insert(arg);
                } else if let Some(rewrite) = normalize::exact(&self.values, &self.aliases, inst) {
                    self.rewrites.insert(site, rewrite);
                }
            }
        }
        if !self.aliases.is_empty() { self.compress_aliases(); }
        if !self.rewrites.is_empty() || !self.aliases.is_empty() { self.clean_producers(hidden); }
        // Only discard the two flag bindings if neither is demanded by
        // instructions, projected terminators, or live parallel edge bindings.
        let mut unused = HashSet::new();
        for (n, b) in self.body.blocks.iter().enumerate() {
            for (i, inst) in b.insts.iter().enumerate() {
                if !self.dead[n][i] && matches!(inst.op, Op::Adc | Op::Sbb) {
                    unused.extend(inst.results[1..].iter().map(|b| b.id));
                }
            }
        }
        if !unused.is_empty() {
            let starts = self.push_live_edges(hidden);
            for (n, b) in self.body.blocks.iter().enumerate() {
                let args = b.insts.iter().enumerate().filter(|(i, _)| !self.dead[n][*i]).flat_map(|(i, inst)| {
                    emitted_operands(&self.addresses, &self.rewrites, Site::Inst(BlockId(n as u32), i), inst)
                });
                for arg in args.chain(self.rendered[n].iter().copied()) {
                    if let Some(id) = value(resolve_alias(&self.aliases, arg)) { unused.remove(&id); }
                }
            }
            self.pop_live_edges(starts);
        }
        for (n, block) in self.body.blocks.iter().enumerate() {
            for (i, inst) in block.insts.iter().enumerate() {
                if self.dead[n][i] { continue; }
                let site = Site::Inst(BlockId(n as u32), i);
                if self.rewrites.contains_key(&site) { continue; }
                let rewrite = if matches!(inst.op, Op::Binary(Binary::Add | Binary::Sub)) {
                    self.affine_stack(inst).map(expr::Rewrite::EntryStack)
                        .or_else(|| expr::shift_add(&self.values, inst))
                        .or_else(|| expr::split_constant(&self.values, inst))
                } else if matches!(inst.op, Op::Adc | Op::Sbb) && inst.results[1..].iter().all(|b| unused.contains(&b.id)) {
                    expr::borrow_mask(&self.values, inst).or_else(|| {
                        (self.values.small(&inst.args[2]) == Some(0)).then(|| {
                            let (a, b) = (&inst.args[0], &inst.args[1]);
                            (inst.op == Op::Sbb).then(|| normalize::difference(&self.values, a, b)).flatten()
                                .or_else(|| expr::split_constant(&self.values, inst))
                                .unwrap_or_else(|| expr::Rewrite::Binary(if inst.op == Op::Sbb { Binary::Sub } else { Binary::Add }, a, b))
                        })
                    })
                } else if matches!(inst.op, Op::Binary(Binary::LShr | Binary::AShr)) {
                    expr::shift_mask(&self.values, inst)
                } else if matches!(inst.op, Op::Extract { width: Width::B1, .. } | Op::Binary(Binary::Or) | Op::Unary(Unary::Not)) {
                    expr::signed_zero(&self.values, inst).or_else(|| {
                        (!self.opts.verbose && inst.op == Op::Binary(Binary::Or))
                            .then(|| StatusRegisterModel::fp(self.input)?.sse_completion(&self.values, inst).map(expr::Rewrite::SseComplete))
                            .flatten()
                    })
                } else if inst.op == Op::Concat {
                    StatusRegisterModel::fp(self.input)
                        .and_then(|model| {
                            (!self.opts.verbose).then(|| model.sse_status(&self.values, inst).map(expr::Rewrite::SseStatus)).flatten()
                                .or_else(|| model.rounding(&self.values, inst).map(expr::Rewrite::Rounding))
                        })
                        .or_else(|| (!self.opts.verbose).then(|| expr::insert_low(&self.values, inst)).flatten())
                } else if let Some(model) = StatusRegisterModel::fp(self.input) {
                    model.rounding(&self.values, inst).map(expr::Rewrite::Rounding)
                        .or_else(|| model.completion(&self.values, inst).map(expr::Rewrite::FpStatus))
                } else {
                    None
                };
                if let Some(rewrite) = rewrite {
                    self.rewrites.insert(Site::Inst(BlockId(n as u32), i), rewrite);
                }
            }
        }
    }

    fn plan_entry_params(&mut self) {
        for (n, block) in self.body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            for (i, inst) in block.insts.iter().enumerate() {
                if !self.dead[n][i] && let Op::ReadReg(_, width) = inst.op
                    && let Some(reg) = self.param_origin(inst, Site::Inst(id, i))
                {
                    self.entry_params.entry(reg).and_modify(|previous| {
                        if *previous != Some(width) { *previous = None; }
                    }).or_insert(Some(width));
                }
            }
        }
        let ranges = self.input.analysis.ranges.get(&self.entry);
        for (n, call) in self.call_args.iter().enumerate() {
            for arg in &call.regs {
                let Some(reg) = arg.entry else { continue; };
                if self.entry_params.contains_key(&reg) || !call.witnesses_input(arg.reg) { continue; }
                let width = ranges.and_then(|r| r.register(BlockId(n as u32), arg.reg)).map(|v| v.width())
                    .or_else(|| {
                        let callee = self.input.functions.get(&call.target?)?;
                        callee.blocks.iter().flat_map(|b| &b.insts).find_map(|inst| {
                            if let Op::ReadReg(r, w) = inst.op && r == arg.reg { Some(w) } else { None }
                        })
                    });
                self.entry_params.insert(reg, width);
            }
        }
    }

    fn register_names<'r>(&self, cell: &'r OnceCell<HashSet<&'static str>>) -> &'r HashSet<&'static str> {
        cell.get_or_init(|| self.input.supplements.reg_names
            .into_iter().flat_map(|names| (0..=u16::MAX).filter_map(move |id| names(RegId(id)))).collect())
    }

    fn plan_entry_aliases(&mut self, register_names: &OnceCell<HashSet<&'static str>>) {
        if self.overlay.is_none() { return; }
        for &reg in self.entry_params.keys() {
            let name = self.reg(reg);
            let Some(label) = self.param_label(&name, false) else { continue; };
            let alias = identifier(label);
            let reserved = self.register_names(register_names);
            if reserved.contains(alias.as_ref()) || reserved_local(&alias)
                || label.strip_prefix("entry_") == Some(&*self.reg(self.input.abi.stack_pointer)) && self.has_entry_stack()
                || self.input.abi.all_arg_registers().any(|other| other != reg && {
                    let other = self.reg(other);
                    self.param_label(&other, false) == Some(label) || label.strip_prefix("entry_") == Some(&*other)
                })
            {
                continue;
            }
            self.entry_aliases.insert(reg, alias);
        }
    }

    pub(super) fn visible_local(&self, site: Site, address: &MemoryAddress<'_>) -> Option<i64> {
        let (Site::Inst(block, i), MemoryAddress::Local(offset)) = (site, address) else { return None; };
        let n = index(block);
        self.visible(n, i, &self.body.blocks[n].insts[i]).then_some(*offset)
    }

    fn plan_locals(&mut self, locals: &'a [AnchoredLocal], body_id: Option<&str>,
        frame: Option<&ir_analysis::frame::Frame>, register_names: &OnceCell<HashSet<&'static str>>) {
        use ir_analysis::frame::{SlotKind, SlotLifetime};
        let candidate = SiteCandidate {
            body_id: body_id.unwrap_or_default(), origin: None, frame: None, abi_reg: None, synthetic: false,
            overlapping_lifetime: false, ambiguous_derived: false, unsupported_realignment: false,
        };
        let regs: Vec<_> = self.entry_params.keys().map(|&reg| (reg, self.reg(reg))).collect();
        let mut sites: Vec<_> = regs.iter().map(|(_, reg)| SiteCandidate { abi_reg: Some(reg), ..candidate }).collect();
        let mut frames = HashMap::new();
        if let Some(frame) = frame {
            // Escaping is not a lifetime count. Separate intersecting byte
            // extents from distinct def-use webs reusing one physical slot.
            let mut webs = HashMap::<_, usize>::new();
            for web in frame.scoped.iter().filter(|w| w.realigned.is_none()) {
                *webs.entry((web.offset, web.width)).or_default() += 1;
            }
            let mut slots = frame.slots.values().peekable();
            let mut previous_end = i128::MIN;
            while let Some(slot) = slots.next() {
                let start = i128::from(slot.offset);
                let end = start + i128::from(slot.width.bits().div_ceil(8));
                let overlaps = start < previous_end || slots.peek().is_some_and(|s| i128::from(s.offset) < end);
                previous_end = previous_end.max(end);
                if slot.kind != SlotKind::Local { continue; }
                let count = webs.get(&(slot.offset, slot.width)).copied().unwrap_or_default();
                let projected = slot.reads.iter().chain(&slot.writes).any(|&site| {
                    self.addresses.get(&site).and_then(|addr| self.visible_local(site, addr)) == Some(slot.offset)
                });
                let key = FrameSlotAnchor { entry_sp_offset: slot.offset, width_bits: slot.width.bits(), scope_end_offset: None };
                frames.insert(key, sites.len());
                sites.push(SiteCandidate {
                    frame: Some(key), overlapping_lifetime: overlaps || count > 1,
                    ambiguous_derived: slot.lifetime == SlotLifetime::Escaping || count == 0 || !projected,
                    ..candidate
                });
            }
        }

        // Count all competing claims before binding any of them. Overlay
        // order must not decide who owns an alias or a storage location.
        let mut hits = vec![0usize; sites.len()];
        let mut names = HashMap::<&str, usize>::new();
        let mut bindings = Vec::with_capacity(locals.len());
        for local in locals {
            let range = match &local.anchor {
                LocalAnchor::AbiParam(_) => 0..regs.len(),
                LocalAnchor::Frame(key) => frames.get(key).map_or(0..0, |&i| i..i + 1),
                // L1 site provenance is not an authenticated instruction-local op ordinal.
                LocalAnchor::MachineOrigin(_) => {
                    self.local_notes.push(LocalNote { local, resolution: AnchorResolution::Orphaned(OrphanReason::NotFound) });
                    continue;
                }
            };
            let (resolution, found) = resolve_local_anchor(local, body_id, &sites[range.clone()]);
            if let Some(n) = found {
                let site = range.start + n;
                hits[site] += 1;
                *names.entry(&local.name.value).or_default() += 1;
                bindings.push((self.local_notes.len(), site));
            }
            self.local_notes.push(LocalNote { local, resolution });
        }
        if bindings.is_empty() { return; }
        let registers = self.register_names(register_names);
        for (note, site) in bindings {
            let note = &mut self.local_notes[note];
            let name = note.local.name.value.as_str();
            let reg = regs.get(site).map(|(r, _)| *r);
            let rejection = if !super::render::simple_identifier(name) {
                Some(OrphanReason::InvalidIdentifier)
            } else if registers.contains(name) || name.strip_prefix("entry_").is_some_and(|r| registers.contains(r))
                || reserved_local(name) {
                Some(OrphanReason::ReservedName)
            } else if hits[site] != 1 || names[name] != 1 || reg.is_some_and(|r| self.entry_aliases.contains_key(&r))
                || self.entry_aliases.values().any(|alias| alias == name) {
                Some(OrphanReason::NameCollision)
            } else {
                None
            };
            if let Some(reason) = rejection {
                note.resolution = AnchorResolution::Orphaned(reason);
            } else if let Some(reg) = reg {
                self.entry_aliases.insert(reg, Cow::Borrowed(name));
            } else if let Some(frame) = sites[site].frame {
                self.resolved_locals.insert(frame.entry_sp_offset, name);
            }
        }
    }
}

fn reserved_local(name: &str) -> bool {
    matches!(name, "fn" | "let" | "if" | "else" | "while" | "for" | "do" | "loop" | "switch" | "case" | "default"
        | "goto" | "break" | "continue" | "return" | "ret" | "call" | "tailcall" | "jump" | "trap" | "trap_exit"
        | "true" | "false" | "struct" | "enum" | "union" | "typedef" | "const" | "static" | "extern" | "volatile"
        | "void" | "char" | "int" | "float" | "double" | "short" | "long" | "signed" | "unsigned" | "sizeof"
        | "auto" | "register" | "restrict" | "inline" | "bool" | "NULL"
        | "_Bool" | "_Atomic" | "_Alignas" | "_Alignof" | "_Static_assert" | "_Thread_local" | "_Generic"
        | "_Complex" | "_Imaginary" | "_Noreturn" | "_BitInt" | "_Decimal32" | "_Decimal64" | "_Decimal128"
        | "alignas" | "alignof" | "static_assert" | "thread_local" | "constexpr" | "nullptr" | "typeof" | "typeof_unqual")
        || name.strip_prefix("local_").is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
        || ["bb", "bv"].into_iter().any(|p| name.strip_prefix(p)
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())))
}

impl<'a> PseudoPlan<'a> {

    fn elide_register_writes(&mut self, omitted: &[bool], observed: Option<&super::facts::RegisterReturns>) {
        let abi = self.input.abi;
        let mut regs: BTreeSet<_> = abi.all_arg_registers().chain(abi.all_result_registers())
            .filter(|r| !abi.callee_saved.contains(r)).collect();
        regs.extend(&self.mechanics.spilled);
        // No "not callee saved" complement: that would include control
        // state, the link register and, on PIC ABIs, implicit call inputs.
        // Track only documented scratch lanes and synthetic fetch commits.
        for inst in self.body.blocks.iter().flat_map(|b| &b.insts) {
            if let Op::WriteReg(reg, width) = inst.op && width == abi.pointer_width
                && !abi.callee_saved.contains(&reg) && reg != abi.stack_pointer
                && scratch(self.input, reg)
            { regs.insert(reg); }
            // Upper YMM halves (ymm0h..15h) are volatile on both SysV and Win64;
            // elide constant-zero writes (vzeroupper / scalar VEX.128) when never
            // read or witnessed before exit/clobber in non-strict pseudo.
            if self.input.isa == "x86"
                && let Op::WriteReg(reg, _) = inst.op
                && arch_common::registers::x86::is_ymm_high(reg)
                && !abi.callee_saved.contains(&reg)
                && matches!(
                    inst.args.first(),
                    Some(Operand::Imm(b))
                        if b.as_biguint().map_or(
                            b.low_u64() == 0,
                            |v| v.iter_u64_digits().all(|d| d == 0)
                        )
                )
                && !observed.is_some_and(|o| o.contains_key(&reg))
            { regs.insert(reg); }
        }
        regs.extend(abi.program_counter.filter(|_| matches!(self.input.isa, "x86" | "mips" | "gba")));
        self.elide_writes(regs, omitted, observed);
    }

    fn elide_writes(&mut self, regs: impl IntoIterator<Item = RegId>, omitted: &[bool], observed: Option<&super::facts::RegisterReturns>) {
        let abi = self.input.abi;
        let fetch = abi.program_counter;
        let exposed = |reg| observed.is_some_and(|outputs| outputs.contains_key(&reg));
        let len = self.body.blocks.len();
        let mut writes = Vec::new();
        let mut live_in = vec![false; len];
        let mut queued = vec![false; len];
        let mut work = VecDeque::new();
        for reg in regs {
            let volatile = scratch(self.input, reg);
            live_in.fill(false);
            queued.fill(true);
            work.extend((0..len).rev());
            let before_term = |n: usize, live_in: &[bool]| {
                let b = &self.body.blocks[n];
                let after = b.term.edges().any(|e| live_in[index(e.block)]);
                if omitted[n] { return false; }
                if reg == abi.stack_pointer {
                    return match &b.term {
                        // An explicit call_stack assignment supplies the
                        // pre-push value. Its operands are independent roots.
                        Term::Call { .. } => self.mechanics.call_stack[n].is_none()
                            || self.call_args[n].observation.retains_state(),
                        // A proved frame-ready tail restores the entry SP
                        // implicitly unless the call observes SP as data.
                        Term::IndirectJump { .. } if self.mechanics.tails[n] =>
                            self.call_args[n].reads(self.input, reg),
                        Term::IndirectJump { .. } => self.mechanics.returns[n].is_none(),
                        Term::TrapExit(_) | Term::Return(_) => true,
                        Term::Jump(_) | Term::BranchIf { .. } => after,
                    };
                }
                match &b.term {
                    Term::Call { .. } => self.call_args[n].reads(self.input, reg)
                        || volatile && !self.call_args[n].known && ir_analysis::extract::destination(&b.term).is_none()
                        || after && !self.call_kills(n, reg),
                    Term::IndirectJump { .. } if self.mechanics.returns[n].is_some() => {
                        // Only mechanics can discharge the final Thumb PC
                        // commit: it must equal the proved BX target.
                        abi.is_result_register(reg) || exposed(reg)
                            || self.input.isa == "gba" && Some(reg) == fetch
                                && b.insts.iter().rposition(|i| matches!(i.op, Op::WriteReg(r, _) if r == reg))
                                    .is_none_or(|i| !self.dead[n][i])
                    }
                    Term::IndirectJump { .. } if self.mechanics.tails[n] => {
                        self.call_args[n].reads(self.input, reg)
                            || volatile && !self.call_args[n].known
                            || (abi.is_result_register(reg) || exposed(reg)) && !self.call_kills(n, reg)
                    }
                    Term::Return(_) => exposed(reg) || abi.is_result_register(reg),
                    Term::TrapExit(_) | Term::IndirectJump { .. } => true,
                    Term::Jump(_) | Term::BranchIf { .. } => after,
                }
            };
            let transfer = |n: usize, mut live: bool, mut dead_write: Option<&mut Vec<(usize, usize)>>| {
                let b = &self.body.blocks[n];
                for (i, inst) in b.insts.iter().enumerate().rev() {
                    if self.dead[n][i] { continue; }
                    if let Op::ReadReg(r, _) = inst.op && r == reg {
                        live |= reg == abi.stack_pointer || Some(reg) == fetch
                            || self.param_origin(inst, Site::Inst(BlockId(n as u32), i)).is_none();
                    } else if let Op::WriteReg(r, _) = inst.op && r == reg {
                        if !live && let Some(writes) = dead_write.as_deref_mut() { writes.push((n, i)); }
                        live = false;
                    } else {
                        live |= super::facts::observes_snapshot(self.input, &self.values, inst);
                    }
                }
                live
            };
            while let Some(n) = work.pop_front() {
                queued[n] = false;
                let before = transfer(n, before_term(n, &live_in), None);
                if std::mem::replace(&mut live_in[n], before) == before { continue; }
                for &p in &self.cfg.pred[n] {
                    if !std::mem::replace(&mut queued[p], true) { work.push_back(p); }
                }
            }
            for n in 0..len {
                transfer(n, before_term(n, &live_in), Some(&mut writes));
            }
        }
        for (n, i) in writes { self.dead[n][i] = true; }
    }

    fn fold(&mut self, across_blocks: bool) {
        let abi = self.input.abi;
        let mut call_reads = HashMap::new();
        if abi_elisions(self.input) && let Some(&result) = abi.results.first() {
            for (n, b) in self.body.blocks.iter().enumerate() {
                let [pred] = self.cfg.pred[n].as_slice() else { continue; };
                if !matches!(self.body.blocks[*pred].term, Term::Call { .. })
                    || !self.call_args[*pred].outputs.contains(&result) { continue; }
                for (i, inst) in b.insts.iter().enumerate() {
                    if !self.dead[n][i] && inst.op == Op::ReadReg(result, abi.pointer_width) {
                        call_reads.insert(inst.results[0].id, Vec::new());
                    }
                }
            }
        }
        let mut note_use = |arg: &Operand, site| {
            if let Some(id) = value(resolve_alias(&self.aliases, arg)) {
                let uses = self.uses.entry(id).or_insert((site, 0));
                if uses.1 != 0 && let Some(sites) = call_reads.get_mut(&id) {
                    if sites.is_empty() { sites.push(uses.0); }
                    sites.push(site);
                }
                uses.1 += 1;
            }
        };
        for (n, b) in self.body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            for (i, inst) in b.insts.iter().enumerate() {
                if !self.dead[n][i] {
                    emitted_operands(&self.addresses, &self.rewrites, Site::Inst(id, i), inst)
                        .for_each(|arg| note_use(arg, Site::Inst(id, i)));
                }
            }
            let site = Site::Term(id);
            for arg in &self.rendered[n] { note_use(arg, site); }
        }
        for (n, b) in self.body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            for (i, inst) in b.insts.iter().enumerate() {
                let Some(result) = inst.results.first() else { continue; };
                if self.dead[n][i] { continue; }
                let site = Site::Inst(id, i);
                if let Some(&offset) = self.stack_reads.get(&result.id) {
                    let size = if offset == 0 { expr::Size::ATOM } else {
                        expr::Size::expression([expr::Size::ATOM; 2].into_iter()).expect("two atoms fit")
                    };
                    self.folded.insert(result.id, size);
                    continue;
                }
                let param = matches!(inst.op, Op::ReadReg(..)).then(|| self.param_origin(inst, site)).flatten();
                if let Some(reg) = param && self.entry_params.get(&reg) == Some(&Some(result.width)) {
                    // This is the immutable entry value, not a delayed register read.
                    self.folded.insert(result.id, expr::Size::ATOM);
                    continue;
                }
                if matches!(self.rewrites.get(&site), Some(expr::Rewrite::FpStatus(_) | expr::Rewrite::SseComplete(_))) { continue; }
                let carry = self.simple_carry(inst) || matches!(self.rewrites.get(&site), Some(expr::Rewrite::BorrowMask { .. }));
                if !carry && (inst.results.len() != 1 || !(param.is_some() || inst.op.is_total_pure())) {
                    continue;
                }
                let args = emitted_operands(&self.addresses, &self.rewrites, site, inst);
                let factor = matches!(self.rewrites.get(&site), Some(expr::Rewrite::Multiply(..)));
                let costs = args.map(|arg| {
                    value(resolve_alias(&self.aliases, arg)).and_then(|id| self.folded.get(&id))
                        .copied().unwrap_or(expr::Size::ATOM)
                });
                let Some(size) = expr::Size::expression(costs.chain(factor.then_some(expr::Size::ATOM))) else {
                    continue;
                };
                let can_fold = match self.uses.get(&result.id) {
                    Some((Site::Inst(block, user), 1)) => {
                        *block == id && !matches!(b.insts[*user].op, Op::Fp(_))
                    }
                    Some((Site::Term(block), 1)) => *block == id
                        && (!matches!(inst.op, Op::ReadReg(..)) || !self.capture_before_guard(n, result.id)),
                    _ => false,
                };
                if can_fold {
                    self.folded.insert(result.id, size);
                }
            }
        }
        if !self.opts.verbose && self.input.memory == ir_core::memory::MemoryContract::Normal {
            self.fold_dispatches();
        }
        for (n, b) in self.body.blocks.iter().enumerate() {
            let block = BlockId(n as u32);
            for (i, inst) in b.insts.iter().enumerate() {
                let Op::ReadReg(reg, width) = inst.op else { continue; };
                let [result] = inst.results.as_slice() else { continue; };
                if width == Width::B1 || self.dead[n][i] || self.folded.contains_key(&result.id) { continue; }
                let capture = Site::Inst(block, i);
                let Some(&(first, count)) = self.uses.get(&result.id) else { continue; };
                let assumed = if count == 1 {
                    self.register_fold_use(capture, reg, result.id, first, across_blocks)
                } else if let Some(sites) = call_reads.get(&result.id) {
                    sites.iter().try_fold(false, |assumed, &use_site| {
                        self.register_fold_use(capture, reg, result.id, use_site, across_blocks)
                            .map(|preserved| assumed || preserved)
                    })
                } else {
                    None
                };
                if let Some(assumed) = assumed {
                    self.folded.insert(result.id, expr::Size::ATOM);
                    self.folded_call_reads |= count > 1;
                    if assumed { self.call_args[n].assume_preserved(reg); }
                }
            }
        }
    }

    // Fold only the final, single-use suffix of a dispatch chain. A saved
    // table pointer can have other uses even when the slot itself does not.
    fn fold_dispatches(&mut self) {
        for (n, block) in self.body.blocks.iter().enumerate() {
            let (Term::Call { context, target, .. } | Term::IndirectJump { context, target }) = &block.term else { continue; };
            let site = Site::Term(BlockId(n as u32));
            if !matches!(block.term, Term::Call { .. }) && !self.mechanics.tails[n]
                || self.call_args[n].observation.retains_state() || self.annotations.proofs.is_some()
                || !matches!(context, Operand::Imm(bits) if bits.low_u64() == u64::from(self.entry.context.0))
            { continue; }
            let Some(slot_id) = self.foldable_load(n, target, site) else { continue; };
            let Some(dispatch) = self.call_dispatch(n, &block.term) else {
                // Global callback slots have no receiver; keep the explicit
                // indirect transfer and the load's exact address.
                if self.values.def(target).is_some_and(|d| matches!(d.inst.args[0], Operand::Imm(_))) {
                    self.folded.insert(slot_id, expr::Size::ATOM);
                }
                continue;
            };
            // Overlay field names need not be unique. Keep the annotated
            // capture so the byte displacement remains part of its identity.
            if dispatch.field.as_ref().is_some_and(|field| field.evidence == "overlay" || field.alternatives.is_some()) { continue; }
            let Some((ptr, _, slot, _)) = self.loaded_field(target) else { continue; };
            let table_id = if dispatch.vptr.is_some() {
                self.foldable_load(n, ptr, slot)
            } else { None };
            if (dispatch.vptr.is_none() || table_id.is_some()) && !self.register_current(dispatch.base, site) {
                continue;
            }
            self.folded.insert(slot_id, expr::Size::ATOM);
            if let Some(id) = table_id { self.folded.insert(id, expr::Size::ATOM); }
        }
    }

    fn foldable_load(&self, n: usize, arg: &Operand, user: Site) -> Option<ValueId> {
        let id = value(arg)?;
        let Def { inst, site: Site::Inst(b, i), .. } = self.values.def(arg)? else { return None; };
        let Op::ReadMem(access) = inst.op else { return None; };
        if index(b) != n || access.width != self.input.abi.pointer_width || access.endian != Endian::Little || access.align != 1
            || self.dead[n][i] || self.addresses.get(&Site::Inst(b, i)).is_some_and(|a| !matches!(a, MemoryAddress::Field(..)))
        { return None; }
        // Address arithmetic may have already been replaced by a field
        // spelling, or may still be a single folded add.
        let &(use_site, 1) = self.uses.get(&id)? else { return None; };
        if use_site != user {
            let Site::Inst(block, add) = use_site else { return None; };
            if block != b { return None; }
            let address = self.body.blocks[n].insts[add].results.first()?.id;
            if !self.folded.contains_key(&address) || self.uses.get(&address) != Some(&(user, 1)) {
                return None;
            }
        }
        let block = &self.body.blocks[n];
        let end = match user { Site::Inst(_, j) => j, Site::Term(_) => block.insts.len() };
        for (j, inst) in block.insts.iter().enumerate().take(end).skip(i + 1) {
            let op = &inst.op;
            if op.is_total_pure() || matches!(op, Op::ReadReg(..) | Op::WriteReg(..)) { continue; }
            // The target of a machine call is evaluated BEFORE its implicit
            // return-address push. No other store, even a hidden spill, moves.
            if matches!(user, Site::Term(_)) && self.mechanics.call_pushes[n] == Some(j) { continue; }
            // Even a discarded ReadInput can fault before transfer.
            return None;
        }
        Some(id)
    }

    fn register_fold_use(
        &self, capture: Site, reg: RegId, mut id: ValueId, mut use_site: Site, across_blocks: bool,
    ) -> Option<bool> {
        let Site::Inst(origin, _) = capture else { return None; };
        let mut assumed = false;
        loop {
            let block = match use_site { Site::Inst(block, _) | Site::Term(block) => block };
            let n = index(block);
            if block != origin && (!across_blocks || self.cfg.pred[n].as_slice() != [index(origin)]) {
                return None;
            }
            let user = &self.body.blocks[n];
            match use_site {
                Site::Inst(_, i) if !matches!(user.insts[i].op, Op::Fp(_)) => {
                    let Some(binding) = user.insts[i].results.first()
                        .filter(|binding| self.folded.contains_key(&binding.id)) else { break; };
                    id = binding.id;
                    let &(next, 1) = self.uses.get(&id)? else { return None; };
                    use_site = next;
                }
                Site::Term(_) => {
                    if self.capture_before_guard(n, id)
                        || reg == self.input.abi.stack_pointer && self.mechanics.call_stack[n].is_some()
                    {
                        return None;
                    }
                    // The continuation operands are evaluated before transfer in
                    // L1 but printed after the call, including folded expressions.
                    if let Term::Call { continuation, .. } = &user.term
                        && self.edge_args(continuation).any(|arg| value(resolve_alias(&self.aliases, arg)) == Some(id))
                    {
                        if block != origin { return None; }
                        match call_preservation(self.input, self.entry, block, &user.term, reg) {
                            Preservation::Proved => {}
                            Preservation::Assumed => assumed = true,
                            Preservation::Clobbered | Preservation::Unknown => return None,
                        }
                    }
                    break;
                }
                Site::Inst(..) => return None,
            }
        }
        unchanged_between(self.body, &self.cfg, capture, use_site, |op| {
            matches!(*op, Op::WriteReg(r, _) if r == reg)
                || self.input.memory.register_effect(op) == ir_core::memory::RegisterEffect::Clobber
        }, |_| true).then_some(assumed)
    }

    fn capture_before_guard(&self, n: usize, id: ValueId) -> bool {
        self.guards[n].is_some_and(|(_, trap, go, callback)| {
            callback.is_some() && matches!(self.body.blocks[index(trap.block)].term, Term::Jump(_))
                && self.edge_args(go).any(|arg| value(resolve_alias(&self.aliases, arg)) == Some(id))
        })
    }

    pub(super) fn visible(&self, n: usize, i: usize, inst: &Inst) -> bool {
        !self.dead[n][i]
            && !self.retained_sites.contains(&Site::Inst(BlockId(n as u32), i))
            && !inst
                .results
                .first()
                .is_some_and(|b| self.folded.contains_key(&b.id))
    }

    pub fn reg(&self, reg: RegId) -> Cow<'static, str> {
        self.input
            .supplements
            .reg_names
            .and_then(|names| names(reg))
            .map_or_else(|| Cow::Owned(format!("r#{}", reg.0)), Cow::Borrowed)
    }

    pub(super) fn simple_carry(&self, inst: &Inst) -> bool {
        !self.opts.strict && matches!(inst.op, Op::Adc | Op::Sbb)
            && inst.results[1..].iter().all(|b| !self.uses.contains_key(&b.id))
    }

    pub(super) fn has_entry_stack(&self) -> bool {
        !self.stack_reads.is_empty() || self.addresses.values().any(|a| matches!(a, MemoryAddress::Stack(_)))
            || self.rewrites.values().any(|r| matches!(r, expr::Rewrite::EntryStack(_)))
    }

    pub(super) fn entry_param(&self, base: &Operand) -> Option<RegId> {
        if self.values.width(base) != self.input.abi.pointer_width { return None; }
        let Def { inst, site, .. } = self.values.def(base)?;
        self.param_origin(inst, site)
    }

    pub(super) fn param_origin(&self, inst: &Inst, site: Site) -> Option<RegId> {
        let Op::ReadReg(reg, width) = inst.op else { return None; };
        let Site::Inst(block, end) = site else { return None; };
        self.reaching_param(block, end, reg, width, &mut 128)
    }

    fn reaching_param(&self, block: BlockId, end: usize, reg: RegId, width: Width, fuel: &mut usize) -> Option<RegId> {
        *fuel = fuel.checked_sub(1)?;
        let n = index(block);
        for inst in self.body.blocks[n].insts[..end].iter().rev() {
            if let Op::WriteReg(r, w) = inst.op && r == reg {
                if w != width { return None; }
                let Def { inst, site: Site::Inst(block, end), .. } = self.values.def(&inst.args[0])? else { return None; };
                let Op::ReadReg(source, w) = inst.op else { return None; };
                if w != width { return None; }
                return self.reaching_param(block, end, source, width, fuel);
            }
            if self.input.memory.register_effect(&inst.op) == ir_core::memory::RegisterEffect::Clobber {
                return None;
            }
        }
        let preds = &self.cfg.pred[n];
        if n == 0 { return (preds.is_empty() && self.input.abi.is_arg_register(reg)).then_some(reg); }
        let from = |&p: &usize, fuel: &mut usize| {
            let pred = &self.body.blocks[p];
            let id = BlockId(p as u32);
            if matches!(pred.term, Term::Call { .. }) && !call_preserves(self.input, self.entry, id, &pred.term, reg) {
                return None;
            }
            self.reaching_param(id, pred.insts.len(), reg, width, fuel)
        };
        let (first, rest) = preds.split_first()?;
        let origin = from(first, fuel)?;
        rest.iter().all(|p| from(p, fuel) == Some(origin)).then_some(origin)
    }

    fn field(&self, base: &Operand, offset: i64, access: Access) -> Option<FieldLabel<'a>> {
        let reg = self.entry_param(base);
        let indexed_type = reg.and_then(|reg| {
            self.input
                .supplements
                .index?
                .summary(self.entry)?
                .local().input_types
                .get(&reg.0)
        });
        if let Some(reg) = reg
            && let Some(overlay) = self.overlay
        {
            let name = self.reg(reg);
            let explicit = self.param_label(&name, true);
            let rendered_type = indexed_type.map(ToString::to_string);
            let hint = explicit.or(rendered_type.as_deref()).unwrap_or(&name);
            match overlay.struct_access(hint, offset, access.width.bits(), access.endian) {
                Some(super::FieldMatch::Exact(field)) => {
                    return Some(FieldLabel {
                        name: field.name.into(),
                        ty: field.type_hint,
                        evidence: "overlay",
                        alternatives: None,
                    });
                }
                Some(super::FieldMatch::Overlapping { candidates, .. }) => {
                    let alts = candidates
                        .iter()
                        .map(|c| {
                            if c.width_bits > 0 {
                                format!("{}@{}:bv{}", c.name, Offset(c.offset.into()), c.width_bits)
                            } else {
                                format!("{}@{}", c.name, Offset(c.offset.into()))
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    return Some(FieldLabel {
                        name: field_name("field", offset).into(),
                        ty: None,
                        evidence: "overlay alt, non-authoritative",
                        alternatives: Some(alts),
                    });
                }
                None => {}
            }
            if explicit.is_some() {
                return Some(FieldLabel {
                    name: field_name("field", offset).into(),
                    ty: None,
                    evidence: "overlay type",
                    alternatives: None,
                });
            }
        }
        // Transitive display-only type propagation (e.g., q = p->child; q->hp).
        if let Some(overlay) = self.overlay
            && let Some(base_ty) = self.display_types.operand_type(base, overlay, self.input.abi.pointer_width)
            && let Some((struct_name, _)) = base_ty.struct_target()
        {
            match overlay.struct_access(struct_name, offset, access.width.bits(), access.endian) {
                Some(super::FieldMatch::Exact(field)) => {
                    return Some(FieldLabel {
                        name: field.name.into(),
                        ty: field.type_hint,
                        evidence: "overlay (propagated)",
                        alternatives: None,
                    });
                }
                Some(super::FieldMatch::Overlapping { candidates, .. }) => {
                    let alts = candidates
                        .iter()
                        .map(|c| {
                            if c.width_bits > 0 {
                                format!("{}@{}:bv{}", c.name, Offset(c.offset.into()), c.width_bits)
                            } else {
                                format!("{}@{}", c.name, Offset(c.offset.into()))
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    return Some(FieldLabel {
                        name: field_name("field", offset).into(),
                        ty: None,
                        evidence: "overlay alt, non-authoritative",
                        alternatives: Some(alts),
                    });
                }
                None => {}
            }
        }
        let inferred = value(base)
            .and_then(|id| self.input.analysis.values.get(&(self.entry, id)))
            .and_then(|node| self.input.analysis.types.get(node.0))
            .is_some_and(|t| {
                t.tags.contains(&ir_analysis::Tag::Pointer)
                    && t.fields().any(|(f, _)| f.offset == offset)
                    && (offset != 0 || t.fields().any(|(f, _)| f.offset != 0))
            });
        if inferred || indexed_type.is_some_and(|ty| ty.is_pointer() && ty.shape.is_some())
        {
            return Some(FieldLabel {
                name: field_name("field", offset).into(),
                ty: None,
                evidence: if inferred { "Retypd" } else { "indexed Retypd" },
                alternatives: None,
            });
        }
        None
    }

    pub(super) fn register_current(&self, base: &Operand, use_site: Site) -> bool {
        let Some(def) = self.values.def(base) else {
            return true;
        };
        let Op::ReadReg(reg, _) = def.inst.op else {
            return true;
        };
        register_unchanged(self.input, self.body, &self.cfg, def.site, use_site, reg)
    }

    pub(super) fn param_label(&self, name: &str, ty: bool) -> Option<&'a str> {
        let overlay = self.overlay?;
        if ty { overlay.param_type(self.entry, name) } else { overlay.param_name(self.entry, name) }
    }

    pub fn dispatch(
        &self,
        target: &Operand,
        slot: Option<ir_index::DispatchSlot>,
    ) -> Option<Dispatch<'a, 'a>> {
        if self.opts.strict {
            return None;
        }
        let (ptr, offset, _, access) = self.loaded_field(target)?;
        let inline = self.folded.contains_key(&value(target)?);
        if let Some((base, vptr, _, _)) = self.loaded_field(ptr)
            && slot.is_none_or(|s| s.offset == offset && s.vptr.is_none_or(|off| off == vptr))
        {
            let captured = inline && !self.folded.contains_key(&value(ptr)?);
            return Some(Dispatch {
                base: if captured { ptr } else { base },
                vptr: (!captured).then_some(vptr),
                offset,
                field: None,
                inline,
            });
        }
        let field = self.field(ptr, offset, access)?;
        Some(Dispatch {
            base: ptr,
            vptr: None,
            offset,
            field: Some(field),
            inline,
        })
    }

    fn loaded_field(&self, target: &Operand) -> Option<(&'a Operand, i64, Site, Access)> {
        let Def {
            inst,
            lane: 0,
            site,
        } = self.values.def(target)?
        else {
            return None;
        };
        let Op::ReadMem(access) = inst.op else {
            return None;
        };
        if access.width != self.input.abi.pointer_width {
            return None;
        }
        let addr = &inst.args[0];
        let (base, offset) = self.values.base_offset(addr).unwrap_or((addr, 0));
        value(base)?;
        Some((base, offset, site, access))
    }

    // A return-only merge is an edge operation. Do this after liveness and
    // frame recovery so visible restores, callbacks and even unused loads
    // prevent the fold. A discharged alignment guard is not a second exit.
    fn plan_return_joins(&mut self, emitted: &mut [bool]) {
        for (start, block) in self.body.blocks.iter().enumerate().skip(1) {
            let [param] = block.params.as_slice() else { continue; };
            // A resuming trap and its bypass are one rendered predecessor.
            if emitted[start] || self.cfg.pred[start].len() < 2
                || self.cfg.pred[start].iter().any(|&p| emitted[p]) { continue; }
            let Some(&(Site::Term(end), 1)) = self.uses.get(&param.id) else { continue; };
            let end = index(end);
            let result = match (&self.mechanics.returns[end], &self.body.blocks[end].term) {
                (Some(results), _) => match results.as_slice() {
                    [ReturnValue::Expr(arg)] => *arg,
                    _ => continue,
                },
                (None, Term::Return(args)) => match args.as_slice() {
                    [arg] => arg,
                    _ => continue,
                },
                _ => continue,
            };
            if value(result) != Some(param.id) { continue; }
            let mut n = start;
            loop {
                let b = &self.body.blocks[n];
                if self.has_visible_instructions(n)
                    || b.insts.iter().flat_map(|i| &i.args).any(|arg| {
                        value(arg) == Some(param.id) && !std::ptr::eq(arg, result)
                    })
                { break; }
                if n == end {
                    self.return_joins.insert(start, end);
                    emitted[start] = true;
                    while n != start {
                        emitted[n] = true;
                        n = self.cfg.pred[n][0];
                    }
                    break;
                }
                let Some((guard, _, go, _)) = self.guards[n] else { break; };
                if !guard.proved() { break; }
                let k = index(go.block);
                if k == 0 || !go.args.is_empty() || self.cfg.pred[k].as_slice() != [n] { break; }
                n = k;
            }
        }
    }

    pub(super) fn edge_args<'b>(&'b self, edge: &'b Edge) -> impl Iterator<Item = &'b Operand> + 'b {
        edge.args.iter().zip(&self.body.blocks[index(edge.block)].params)
            .filter(|(_, param)| self.opts.strict || self.live_params.contains(&param.id)).map(|(arg, _)| arg)
    }

}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ElisionReason {
    DominatedControlGuard, DominatedAlignmentGuard, FrameAlignment, DeadStatusUpdate, DeadRegister, UnusedProducer,
    ImmutableRead,
}

pub(super) struct RetainedPush {
    pub site: Site,
    pub sp_site: Site,
    pub bits: u16,
    pub return_pc: u64,
}

pub(super) struct RetainedCallSummary<'a> {
    pub push: Option<RetainedPush>,
    pub writes: Vec<(Site, RegId, Width, &'a Operand)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SummaryKind {
    Frame, FpStatusUpdate, StructuredTransfer, ReturnJoin, RetainedState,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanDisposition {
    Printed,
    FoldedInto(Site),
    Elided(ElisionReason),
    Summarized(SummaryKind),
    InlineGuard { trap_block: BlockId },
    PreservedFallback,
}

/// The site is implicit in the dense (block, instruction) position. A folded
/// definition can have multiple uses; FoldedInto names the first witness.
pub(super) struct Statement<'a> {
    pub inst: &'a Inst,
    pub disposition: PlanDisposition,
    pub verbatim: bool,
    pub result_count: usize,
}

impl Statement<'_> {
    pub fn visible(&self) -> bool {
        matches!(self.disposition, PlanDisposition::Printed | PlanDisposition::PreservedFallback
            | PlanDisposition::Summarized(SummaryKind::FpStatusUpdate))
    }
}

impl<'a> PseudoPlan<'a> {
    fn plan_retained_summaries(&mut self) {
        self.retained_summaries = (0..self.body.blocks.len()).map(|_| None).collect();
        if self.input.isa != "x86" {
            return;
        }
        let abi = self.input.abi;
        let sp = abi.stack_pointer;
        let expected_offset = i64::from(abi.call_return_stack_adjust).wrapping_neg();
        for (n, block) in self.body.blocks.iter().enumerate() {
            if !self.call_args[n].observation.retains_state() || !matches!(block.term, Term::Call { .. }) {
                continue;
            }
            let id = BlockId(n as u32);
            let mut writes_rev: Vec<(usize, Site, RegId, Width, &'a Operand)> = Vec::new();
            let mut sp_write: Option<usize> = None;
            let mut push_candidate: Option<usize> = None;
            for (i, inst) in block.insts.iter().enumerate().rev() {
                if !self.visible(n, i, inst) {
                    if matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_) | Op::Trap(_) | Op::Barrier(_) | Op::Observe(_) | Op::DeviceRead(..) | Op::DeviceWrite(..))
                        || self.input.memory.register_effect(&inst.op) != ir_core::memory::RegisterEffect::Preserve
                    {
                        break;
                    }
                    continue;
                }
                match inst.op {
                    Op::WriteReg(reg, width) => {
                        if reg == sp {
                            if sp_write.is_some() || push_candidate.is_some() {
                                break;
                            }
                            sp_write = Some(i);
                        }
                        writes_rev.push((i, Site::Inst(id, i), reg, width, &inst.args[0]));
                    }
                    Op::WriteMem(access)
                        if push_candidate.is_none()
                            && sp_write.is_some()
                            && access.width == abi.pointer_width
                            && access.endian == Endian::Little
                            && access.align == 1
                            && writes_rev.last().is_some_and(|(idx, ..)| Some(*idx) == sp_write) =>
                    {
                        push_candidate = Some(i);
                        // Stop collecting so writes preceding the push stay in place before it.
                        break;
                    }
                    Op::Observe(_)
                    | Op::Const(_)
                    | Op::Unary(_)
                    | Op::Binary(_)
                    | Op::Adc
                    | Op::Sbb
                    | Op::Select
                    | Op::Extract { .. }
                    | Op::Concat
                    | Op::ZExt(_)
                    | Op::SExt(_)
                    | Op::Trunc(_)
                    | Op::LaneMap { .. }
                    | Op::ByteSelect
                    | Op::Fp(_)
                    | Op::ReadReg(..)
                    | Op::ReadMem(_)
                    | Op::WriteMem(_)
                    | Op::ReadInput(..)
                    | Op::Havoc(_)
                    | Op::Trap(_)
                    | Op::Barrier(_)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..) => break,
                }
            }
            let push = if let (Some(push_idx), Some(sp_idx)) = (push_candidate, sp_write)
                && push_idx < sp_idx
                && let Some(source) = self.annotations.provenance.and_then(|p| p.get(&Site::Term(id))).and_then(|b| b.first())
                && !source.bytes.is_empty()
                && let Some(next_pc) = source.address.pc.checked_add(source.bytes.len() as u64)
                && block.insts[push_idx + 1..].iter().enumerate().all(|(rel, other)| {
                    !matches!(other.op, Op::ReadMem(_) | Op::WriteMem(_))
                        && !matches!(other.op, Op::ReadReg(r, _) if r == sp)
                        && (push_idx + 1 + rel == sp_idx || !matches!(other.op, Op::WriteReg(r, _) if r == sp))
                        && self.input.memory.register_effect(&other.op) == ir_core::memory::RegisterEffect::Preserve
                })
                && block.insts[sp_idx].op == Op::WriteReg(sp, abi.pointer_width)
                && block.insts[push_idx].args[0] == block.insts[sp_idx].args[0]
                && self.values.small(&block.insts[push_idx].args[1]) == Some(next_pc)
                && self.annotations.provenance.and_then(|p| p.get(&Site::Inst(id, push_idx))).and_then(|b| b.first()) == Some(source)
                && self.annotations.provenance.and_then(|p| p.get(&Site::Inst(id, sp_idx))).and_then(|b| b.first()).is_none_or(|s| s == source)
                && let Some((base, offset)) = self.values.base_offset(&block.insts[sp_idx].args[0])
                && offset == expected_offset
                && self.values.def(base).is_some_and(|def| {
                    def.inst.op == Op::ReadReg(sp, abi.pointer_width)
                        && super::facts::register_unchanged(self.input, self.body, &self.cfg, def.site, Site::Inst(id, sp_idx), sp)
                })
            {
                Some(RetainedPush {
                    site: Site::Inst(id, push_idx),
                    sp_site: Site::Inst(id, sp_idx),
                    bits: abi.pointer_width.bits(),
                    return_pc: next_pc,
                })
            } else {
                None
            };
            if push.is_some() {
                writes_rev.retain(|(idx, _, _, _, _)| Some(*idx) != sp_write);
            } else if let Some(push_idx) = push_candidate {
                // Drop any writes preceding an unverified push store so original order holds verbatim.
                writes_rev.retain(|(idx, _, _, _, _)| *idx > push_idx);
            }
            writes_rev.reverse();
            if push.is_none() && writes_rev.len() < 2 {
                continue;
            }
            if let Some(p) = &push {
                self.retained_sites.insert(p.site);
                self.retained_sites.insert(p.sp_site);
            }
            let writes: Vec<_> = writes_rev
                .into_iter()
                .map(|(_, site, reg, width, arg)| {
                    self.retained_sites.insert(site);
                    (site, reg, width, arg)
                })
                .collect();
            self.retained_summaries[n] = Some(RetainedCallSummary { push, writes });
        }
    }

    fn account(&mut self) {
        use PlanDisposition::*;
        let mut traps = vec![None; self.body.blocks.len()];
        for (n, guard) in self.guards.iter().enumerate() {
            if let Some((kind, trap, _, _)) = guard {
                traps[index(trap.block)] = Some((n, kind.proved()));
            }
        }
        let guard_reason = |n| if self.repeated.contains(&n) {
            if matches!(self.guards[n], Some((Guard::ControlState { .. }, ..))) {
                ElisionReason::DominatedControlGuard
            } else {
                ElisionReason::DominatedAlignmentGuard
            }
        } else { ElisionReason::FrameAlignment };
        let mut joins = HashSet::new();
        for (&start, &end) in &self.return_joins {
            let mut n = end;
            loop {
                joins.insert(n);
                if n == start { break; }
                n = self.cfg.pred[n][0];
            }
        }
        for (n, block) in self.body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            let term = if self.opts.strict { PreservedFallback }
            else if let Some((owner, proved)) = traps[n] {
                if proved { Elided(guard_reason(owner)) } else { FoldedInto(Site::Term(BlockId(owner as u32))) }
            } else if let Some((kind, trap, _, _)) = self.guards[n] {
                if kind.proved() { Elided(guard_reason(n)) } else { InlineGuard { trap_block: trap.block } }
            } else if joins.contains(&n) { Summarized(SummaryKind::ReturnJoin) }
            else { Printed };
            self.terms.push(term);
            let statements = block.insts.iter().enumerate().map(|(i, inst)| {
                let site = Site::Inst(id, i);
                let disposition = if self.opts.strict { PreservedFallback }
                else if let Some((owner, true)) = traps[n] { Elided(guard_reason(owner)) }
                else if self.folded_assignments.contains(&site) { FoldedInto(Site::Term(id)) }
                else if self.retained_sites.contains(&site) { Summarized(SummaryKind::RetainedState) }
                else if self.dead[n][i] {
                    match inst.op {
                        Op::WriteReg(reg, w) if StatusRegisterModel::for_register(self.input, reg, w).is_some() =>
                            Elided(ElisionReason::DeadStatusUpdate),
                        Op::WriteReg(reg, _) if self.mechanics.spilled.contains(&reg) || reg == self.input.abi.stack_pointer =>
                            Summarized(SummaryKind::Frame),
                        Op::WriteReg(..) => Elided(ElisionReason::DeadRegister),
                        Op::ReadMem(_) if self.immutable_reads.contains_key(&site) => Elided(ElisionReason::ImmutableRead),
                        Op::WriteMem(_) | Op::ReadMem(_) => Summarized(SummaryKind::Frame),
                        Op::ReadInput(..) => Elided(ElisionReason::DeadStatusUpdate),
                        Op::ReadReg(..) | Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                        | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                        | Op::LaneMap { .. } | Op::ByteSelect => Elided(ElisionReason::UnusedProducer),
                        Op::Fp(_) | Op::Observe(_) | Op::Havoc(_) | Op::Barrier(_) | Op::Trap(_)
                        | Op::DeviceRead(..) | Op::DeviceWrite(..) => unreachable!("undischarged L1 effect"),
                    }
                } else if let Some(binding) = inst.results.first().filter(|r| self.folded.contains_key(&r.id)) {
                    FoldedInto(self.uses[&binding.id].0)
                } else if matches!(self.rewrites.get(&site), Some(expr::Rewrite::FpStatus(_) | expr::Rewrite::SseComplete(_))) {
                    Summarized(SummaryKind::FpStatusUpdate)
                } else { Printed };
                let verbatim = self.opts.strict && !(self.opts.infix && matches!(inst.op, Op::Binary(_)))
                    && !matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_))
                    || (self.opts.strict || self.opts.verbose)
                        && matches!(inst.op, Op::Fp(_))
                        && !inst.args.iter().any(|a| value(a).is_some_and(|id| self.aliases.contains_key(&id)));
                let result_count = if self.simple_carry(inst) || matches!(self.rewrites.get(&site), Some(expr::Rewrite::BorrowMask { .. })) {
                    1
                } else if !self.opts.strict && !self.opts.verbose && disposition == Printed
                    && let Op::ReadMem(access) = inst.op
                    && !self.uses.contains_key(&inst.results[0].id)
                    && let Some(pc) = self.values.small(&inst.args[0])
                    && self.image.read_bytes(pc, access).is_some()
                {
                    // A generic bus can still observe the event even after
                    // the image supplied every use of its value.
                    0
                } else { inst.results.len() };
                Statement { inst, disposition, verbatim, result_count }
            }).collect();
            self.statements.push(statements);
        }
        if !self.opts.strict {
            for step in &self.layout {
                if let Some(n) = step.structured_jump()
                    && matches!(self.body.blocks[n].term, Term::Jump(_))
                { self.terms[n] = Summarized(SummaryKind::StructuredTransfer); }
            }
        }
    }

    /// Check both the dense accounting ledger and the independent layout.
    /// A forgotten layout action must not pass just because it had a row.
    pub fn verify_accounting(&self, body: &Function) -> Result<(), String> {
        use PlanDisposition::*;
        if !std::ptr::eq(body, self.body) || self.statements.len() != body.blocks.len() || self.terms.len() != body.blocks.len() {
            return Err("body or block count mismatch".into());
        }
        let mut coverage = vec![(false, false); body.blocks.len()];
        let mut claim = |n: usize, insts: bool, term: bool| {
            let Some((a, b)) = coverage.get_mut(n) else { return Err(format!("unknown bb{n}")); };
            if *a && insts || *b && term { return Err(format!("duplicate layout at bb{n}")); }
            *a |= insts;
            *b |= term;
            Ok(())
        };
        let mut emitted_guards = vec![false; body.blocks.len()];
        for step in &self.layout {
            if let Some(n) = step.structured_jump() { claim(n, false, true)?; }
            match *step {
                Step::Block(n) | Step::Instructions(n) => claim(n, true, false)?,
                Step::Term(n) | Step::Guard(n) => {
                    claim(n, false, true)?;
                    if self.guards[n].is_some() { emitted_guards[n] = true; }
                }
                Step::Call(n)
                | Step::If(n, ..) | Step::Case(n, ..) | Step::While(n, ..) | Step::DoWhile(n, ..)
                | Step::LoopTest(n, ..) => claim(n, false, true)?,
                Step::Linear { .. } | Step::Preheader(..) |
                Step::Bind(..) | Step::Goto(..) | Step::Join(_) | Step::Switch(..) | Step::Default
                | Step::Break | Step::Close | Step::Else | Step::ElseIf | Step::Label(..)
                | Step::Do | Step::Continue | Step::Loop | Step::Backedge => {}
            }
        }
        for (&start, &end) in &self.return_joins {
            let mut n = end;
            loop {
                claim(n, true, true)?;
                if self.guards[n].is_some() { emitted_guards[n] = true; }
                if n == start { break; }
                n = self.cfg.pred[n][0];
            }
        }
        for (owner, guard) in self.guards.iter().enumerate() {
            if let Some((kind, trap, _, _)) = guard
                && emitted_guards[owner]
            {
                let trap_idx = index(trap.block);
                claim(trap_idx, true, true)?;
                if kind.proved() && (!matches!(body.blocks[trap_idx].term, Term::TrapExit(_))
                    || body.blocks[trap_idx].insts.iter().any(|i| !i.op.is_total_pure()))
                {
                    return Err(format!("invalid proved trap bb{trap_idx}"));
                }
            }
        }
        let valid = |site: Site, d: PlanDisposition| {
            if self.opts.strict && !matches!(d, Printed | PreservedFallback) { return false; }
            match d {
                FoldedInto(target) => site != target && match target {
                    Site::Term(id) => index(id) < body.blocks.len(),
                    Site::Inst(id, i) => body.blocks.get(index(id)).is_some_and(|b| i < b.insts.len()),
                },
                InlineGuard { trap_block } => index(trap_block) < body.blocks.len(),
                Printed | Elided(_) | Summarized(_) | PreservedFallback => true,
            }
        };
        for (n, b) in body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            let (instructions, term) = coverage[n];
            if !term || !valid(Site::Term(id), self.terms[n]) { return Err(format!("missing or invalid terminator bb{n}")); }
            if self.statements[n].len() != b.insts.len() { return Err(format!("instruction count mismatch bb{n}")); }
            for (i, stmt) in self.statements[n].iter().enumerate() {
                let site = Site::Inst(id, i);
                if !std::ptr::eq(stmt.inst, &b.insts[i]) || !valid(site, stmt.disposition)
                    || stmt.visible() != self.visible(n, i, stmt.inst) || stmt.visible() && !instructions
                { return Err(format!("missing or invalid instruction bb{n}:{i}")); }
                if !self.opts.strict && stmt.inst.results.iter().enumerate().any(|(lane, result)| {
                    self.uses.contains_key(&result.id) && (self.dead[n][i] || lane >= stmt.result_count)
                }) {
                    return Err(format!("displayed use of a suppressed result at bb{n}:{i}"));
                }
                if stmt.disposition == Elided(ElisionReason::ImmutableRead)
                    && (!self.immutable_reads.contains_key(&site) || !matches!(stmt.inst.op, Op::ReadMem(_))
                        || stmt.inst.results.iter().any(|r| self.uses.contains_key(&r.id)))
                { return Err(format!("invalid immutable read discharge at bb{n}:{i}")); }
                if matches!(stmt.disposition, Summarized(SummaryKind::RetainedState)) {
                    let owned = matches!(b.term, Term::Call { .. })
                        && self.call_args[n].observation.retains_state()
                        && self.retained_sites.contains(&site)
                        && self.retained_summaries.get(n).and_then(Option::as_ref).is_some_and(|summary| {
                            summary.push.as_ref().is_some_and(|p| p.site == site || p.sp_site == site)
                                || summary.writes.iter().any(|&(w, _, _, _)| w == site)
                        });
                    if !owned || !instructions {
                        return Err(format!("invalid retained summary at bb{n}:{i}"));
                    }
                }
                if matches!(stmt.disposition, Elided(_) | Summarized(SummaryKind::Frame))
                    && matches!(stmt.inst.op, Op::Fp(_) | Op::Observe(_) | Op::Havoc(_) | Op::Barrier(_) | Op::Trap(_) | Op::DeviceRead(..) | Op::DeviceWrite(..))
                {
                    return Err(format!("undischarged effect at bb{n}:{i}"));
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn control_guards_need_dominance_and_unchanged_control_bits() -> Result<(), Box<dyn std::error::Error>> {
    use crate::dossier::{Image, Supplements, ReadonlyContract};
    use ir_analysis::{discover::{Discovery, Limits}, frame::FrameContract, view::IrView};
    use ir_core::{memory::MemoryContract, text::parse};
    use arch_common::abi::{WIN64, O32};

    let entry = Address { pc: 0x1000, context: ContextId(0) };
    for (isa, abi, model, mask, expected, sticky, control) in [
        ("x86", &WIN64, StatusRegisterModel::MXCSR, 0xffff9fc0u32, 0x1f80, 1, 0x40),
        ("mips", &O32, StatusRegisterModel::FCSR, 0xf80, 0, 4, 0x80),
    ] {
        for (change, bypass, redundant, callback) in [
            (sticky, false, true, false), (control, false, false, false),
            (sticky, true, false, false), (sticky, false, false, true),
        ] {
            let reg = model.reg.0;
            let snapshot = if callback {
                format!("write_reg[{reg}, bv32] %again\n    trap[fp_control_state]")
            } else { String::new() };
            let other = if bypass { "update" } else { "check" };
            let body = parse(&format!("fn @guards(%branch: bv1) -> () {{
entry:
    %old: bv32 = read_reg[{reg}, bv32]
    br_if %branch, check, {other}
check:
    %a: bv32 = and %old, {mask}:bv32
    %ok: bv1 = eq %a, {expected}:bv32
    br_if %ok, update, bad
bad:
    trap_exit[fp_control_state]
update:
    %new: bv32 = or %old, {change}:bv32
    write_reg[{reg}, bv32] %new
    %again: bv32 = read_reg[{reg}, bv32]
    %b: bv32 = and %again, {mask}:bv32
    %good: bv1 = eq %b, {expected}:bv32
    br_if %good, done, snapshot
snapshot:
    {snapshot}
    trap_exit[fp_control_state]
done:
    ret
}}"))?;
            let functions = BTreeMap::from([(entry, body)]);
            let provenance = BTreeMap::new();
            let frame = FrameContract::AbiPrivateLocals;
            let analysis = ir_analysis::analyze_with_options(&functions, abi, 100_000, &provenance, frame)?;
            let discovery = Discovery::default();
            let names = |r| (r == model.reg).then_some(model.name);
            let input = Input {
                module: "test", isa, abi_name: abi.name, abi,
                image: Image { readonly_contract: ReadonlyContract::Supplied, placement: ir_index::ImagePlacement::Unmapped,
                    origin: "test", digest: None, mappings: &[], readonly: &[] },
                discovery: &discovery, view: IrView::Canonical, functions: &functions, provenance: &provenance,
                analysis: &analysis, memory: MemoryContract::Normal, frame, limits: Limits::default(),
                supplements: Supplements { reg_names: Some(&names), ..Default::default() },
            };
            for strict in [false, true] {
                let listing = super::render_pseudo_to_string(&input, &PseudoOptions { strict, ..Default::default() }, None)?;
                if strict {
                    assert_eq!(listing.matches("trap_exit[fp_control_state]").count(), 2, "{listing}");
                    assert_eq!(listing.contains("trap[fp_control_state];"), callback, "{listing}");
                } else {
                    assert_eq!(listing.contains("snapshot: {"), callback, "{listing}");
                    assert_eq!(listing.contains("dominated"), redundant, "{listing}");
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn accounting_covers_folds_elisions_and_strict_fallback() -> Result<(), Box<dyn std::error::Error>> {
    use crate::dossier::{Image, Supplements, ReadonlyContract};
    use ir_analysis::{discover::{Discovery, Limits}, frame::FrameContract, view::IrView};
    use ir_core::{memory::MemoryContract, text::parse};
    use PlanDisposition::*;

    let entry = Address { pc: 0x1000, context: ContextId(0) };
    let body = parse("fn @ledger(%x: bv32) -> bv32 {
        bb0:
            %unused: bv32 = add %x, 1:bv32
            %result: bv32 = sub %x, 2:bv32
            ret %result
    }")?;
    let functions = BTreeMap::from([(entry, body)]);
    let provenance = BTreeMap::new();
    let frame = FrameContract::AbiPrivateLocals;
    let analysis = ir_analysis::analyze_with_options(&functions, &arch_common::abi::AAPCS, 100_000, &provenance, frame)?;
    let abi = arch_common::abi::AAPCS;
    let discovery = Discovery::default();
    let input = Input {
        module: "fixture", isa: "gba", abi_name: abi.name, abi: &abi,
        image: Image { readonly_contract: ReadonlyContract::Supplied, placement: ir_index::ImagePlacement::Unmapped,
            origin: "fixture", digest: None, mappings: &[], readonly: &[] },
        discovery: &discovery, view: IrView::Canonical, functions: &functions, provenance: &provenance,
        analysis: &analysis, memory: MemoryContract::Normal, frame, limits: Limits::default(),
        supplements: Supplements::default(),
    };

    let image = ReadOnlyImage::new(&[])?;
    let effects = BTreeMap::new();
    let reads = super::facts::CallFlagReads::default();
    let body = &functions[&entry];
    for strict in [false, true] {
        let opts = PseudoOptions { strict, ..PseudoOptions::default() };
        let mut plan = PseudoPlan::build(&input, entry, body, &opts, None, &image, &effects, &OnceCell::new(),
            FlagObservations { callers: Default::default(), registers: None, reads: &reads })?;
        plan.verify_accounting(body)?;
        if strict {
            assert!(plan.statements[0].iter().all(|s| s.disposition == PreservedFallback));
            assert_eq!(plan.terms, [PreservedFallback]);
            for invalid in [Elided(ElisionReason::UnusedProducer), Summarized(SummaryKind::Frame)] {
                plan.terms[0] = invalid;
                assert!(plan.verify_accounting(body).is_err());
            }
            plan.terms[0] = PreservedFallback;
        } else {
            assert_eq!(plan.statements[0][0].disposition, Elided(ElisionReason::UnusedProducer));
            assert_eq!(plan.statements[0][1].disposition, FoldedInto(Site::Term(BlockId(0))));
        }
        let mut first = Vec::new();
        let mut second = Vec::new();
        super::render::function(&mut first, &plan)?;
        super::render::function(&mut second, &plan)?;
        assert_eq!(first, second);
        plan.layout.push(Step::Term(0));
        assert!(plan.verify_accounting(body).is_err());
        plan.layout.pop();
        plan.layout.push(Step::Term(1));
        assert!(plan.verify_accounting(body).is_err());
        plan.layout.pop();
        plan.layout.pop();
        assert!(plan.verify_accounting(body).is_err());
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn pending_irreducible_scc_blocks_fallthrough_across_its_label() -> Result<(), Box<dyn std::error::Error>> {
    use crate::dossier::{Image, ReadonlyContract, Supplements};
    use ir_analysis::{discover::{Discovery, Limits}, frame::FrameContract, view::IrView};
    use ir_core::{memory::MemoryContract, text::parse};
    let body = parse("fn @scc_fallthrough(%c0: bv1, %c1: bv1, %c2: bv1, %c3: bv1) -> () {
entry:
    br_if %c0, early, cont
early:
    ret
left:
    br_if %c2, right, exit
right:
    br_if %c3, left, exit
cont:
    br_if %c1, left, right
exit:
    ret
}")?;
    let entry = Address { pc: 0x1000, context: ContextId(0) };
    let functions = BTreeMap::from([(entry, body)]);
    let provenance = BTreeMap::new();
    let frame = FrameContract::AbiPrivateLocals;
    let abi = arch_common::abi::AAPCS;
    let analysis = ir_analysis::analyze_with_options(&functions, &abi, 100_000, &provenance, frame)?;
    let discovery = Discovery::default();
    let input = Input {
        module: "fixture", isa: "gba", abi_name: abi.name, abi: &abi,
        image: Image { readonly_contract: ReadonlyContract::Supplied, placement: ir_index::ImagePlacement::Unmapped,
            origin: "fixture", digest: None, mappings: &[], readonly: &[] },
        discovery: &discovery, view: IrView::Canonical, functions: &functions, provenance: &provenance,
        analysis: &analysis, memory: MemoryContract::Normal, frame, limits: Limits::default(),
        supplements: Supplements::default(),
    };
    let text = super::render_pseudo_to_string(&input, &PseudoOptions::default(), None)?;
    assert!(
        text.contains("goto bb4;"),
        "early-return branch must explicitly jump over pending SCC blocks bb2/bb3 to bb4:\n{text}"
    );
    let cont_pos = text.find("bb4:").ok_or("missing bb4 label")?;
    let scc_pos = text.find("bb2:").ok_or("missing bb2 label")?;
    assert!(scc_pos < cont_pos, "expected pending SCC bb2 before bb4:\n{text}");
    let if_pos = text.find("if (").ok_or("missing early-return if")?;
    assert!(
        text[if_pos..scc_pos].contains("goto bb4;"),
        "expected explicit jump to bb4 before pending SCC bb2:\n{text}"
    );
    Ok(())
}
