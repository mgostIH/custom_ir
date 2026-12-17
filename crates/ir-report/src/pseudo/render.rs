#[path = "_expr.rs"]
mod expr;

use super::{
    PresentationOverlay, PseudoOptions, calls,
    cfg::{Cfg, NaturalLoop, index},
    facts::{
        Def, FlagObservations, Values, abi_elisions, elide_producers, entry_read, flag_writes,
        mxcsr_status, register_unchanged, resolve_alias, unchanged_between, undefined_flags, value,
    },
    mechanics::{Mechanics, Preservation, ReturnValue, call_preservation, call_preserves},
    predicate::{Guard, Match, Predicate},
};
use crate::dossier::Input;
use ir_analysis::effects::Effects;
use ir_core::{
    ast::*,
    provenance::{Address, Provenance, Site},
    text::display_inst,
};
use ir_index::display::Offset;
use ir_passes::ReadOnlyImage;
use std::{
    borrow::Cow,
    cell::{OnceCell, RefCell},
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    io::{self, Write},
};

struct BranchShape {
    block: usize,
    yes: Vec<RegionNode>,
    no: Vec<RegionNode>,
}

enum RegionNode {
    Linear(usize),
    Branch(BranchShape),
    Guard(usize),
    Escape(usize, bool),
}

type GuardEdges<'a> = (Guard<'a>, &'a Edge, &'a Edge, Option<usize>);

struct FieldLabel<'a> {
    name: Cow<'a, str>,
    ty: Option<&'a str>,
    evidence: &'static str,
}

impl FieldLabel<'_> {
    fn inferred(&self) -> bool {
        matches!(self.evidence, "Retypd" | "indexed Retypd")
    }
}

#[derive(Clone, Copy)]
enum MemoryAddress<'a> {
    Field(&'a Operand, i64),
    Local(i64),
    Stack(i64),
}

pub(super) enum EntryName<'a> {
    Alias(Cow<'a, str>),
    Register(Cow<'static, str>),
}

impl std::fmt::Display for EntryName<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Alias(name) => out.write_str(name),
            Self::Register(name) => write!(out, "entry_{name}"),
        }
    }
}

fn emitted_operands<'a>(
    addresses: &HashMap<Site, MemoryAddress<'a>>, rewrites: &HashMap<Site, expr::Rewrite<'a>>,
    site: Site, inst: &'a Inst,
) -> impl Iterator<Item = &'a Operand> + use<'a> {
    let (base, skip) = if let Some(rewrite) = rewrites.get(&site) {
        (rewrite.operand(), inst.args.len())
    } else {
        match addresses.get(&site) {
            Some(MemoryAddress::Field(base, _)) => (Some(*base), 1),
            Some(MemoryAddress::Local(_) | MemoryAddress::Stack(_)) => (None, 1),
            None => (None, 0),
        }
    };
    base.into_iter().chain(inst.args.iter().skip(skip))
}

pub(super) struct Dispatch<'body, 'label> {
    pub(super) base: &'body Operand,
    vptr: Option<i64>,
    offset: i64,
    field: Option<FieldLabel<'label>>,
    pub inline: bool,
}

pub(super) struct Listing<'a, 'i, 'o> {
    pub input: &'a Input<'i>,
    pub entry: Address,
    pub opts: &'a PseudoOptions<'a>,
    pub overlay: Option<&'o dyn PresentationOverlay>,
    pub provenance: Option<&'i Provenance>,
    pub effects: &'a BTreeMap<Address, Effects>,
    image: &'a ReadOnlyImage<'i>,
    pub(super) body: &'a Function,
    pub(super) cfg: &'a Cfg,
    pub(super) values: &'a Values<'a>,
    pub(super) dead: Vec<Vec<bool>>,
    folded: HashMap<ValueId, expr::Size>,
    return_joins: HashMap<usize, usize>,
    uses: HashMap<ValueId, (Site, usize)>,
    comparisons: Vec<Option<Predicate<'a>>>,
    guards: Vec<Option<GuardEdges<'a>>>,
    pub(super) mechanics: Mechanics<'a>,
    pub(super) rendered: Vec<Vec<&'a Operand>>,
    pub(super) call_args: Vec<calls::CallArgs>,
    pub(super) short_call_notes: bool,
    live_params: HashSet<ValueId>,
    addresses: HashMap<Site, MemoryAddress<'a>>,
    stack_reads: HashMap<ValueId, i64>,
    local_anchor: Option<i64>,
    aliases: HashMap<ValueId, &'a Operand>,
    rewrites: HashMap<Site, expr::Rewrite<'a>>,
    entry_params: BTreeMap<RegId, Option<Width>>,
    entry_aliases: HashMap<RegId, String>,
    elided_mxcsr_status: bool,
    folded_call_reads: bool,
    noted_sites: RefCell<HashSet<Address>>,
    trace_sites: RefCell<HashSet<Address>>,
    statement_sites: RefCell<HashSet<Address>>,
}

#[allow(
    clippy::too_many_arguments,
    reason = "borrowed report inputs and the selected body"
)]
pub(super) fn function<'i>(
    out: &mut impl Write,
    input: &Input<'i>,
    entry: Address,
    body: &Function,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
    image: &ReadOnlyImage<'i>,
    effects: &BTreeMap<Address, Effects>,
    register_names: &OnceCell<HashSet<&'static str>>,
    observations: FlagObservations<'_>,
) -> io::Result<()> {
    let cfg = Cfg::new(body);
    let values = Values::new(body);
    let matcher = Match {
        values: &values,
        body,
        cfg: &cfg,
        input,
        entry,
    };
    let guards: Vec<_> = (0..body.blocks.len())
        .map(|n| (!opts.strict).then(|| matcher.guard(n)).flatten())
        .collect();
    let mut hidden = vec![false; body.blocks.len()];
    // Rendering an inline guard does not discharge the fault's reaching
    // state, even for an empty trap_exit without a host callback.
    let mut omitted = vec![false; body.blocks.len()];
    for (guard, trap, _, _) in guards.iter().flatten() {
        hidden[index(trap.block)] = true;
        omitted[index(trap.block)] = matches!(guard, Guard::Alignment { proved: true, .. });
    }
    let callbacks: Vec<_> = body.blocks.iter().enumerate().map(|(n, b)| {
        hidden[n] && observations.reads.hidden_callback(entry, BlockId(n as u32), &b.insts)
    }).collect();
    // Inline terminal MXCSR guards are not additional normal loop exits.
    // Other terminating branches keep their original CFG geometry.
    let folded_loop_guard = |n: usize| guards[n].is_some_and(|(guard, trap, _, _)| {
        matches!(guard, Guard::Alignment { proved: true, .. } | Guard::Mxcsr(_))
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
                    Guard::Alignment { ptr, proved: false, .. } | Guard::Mxcsr(ptr) => args.push(ptr),
                    Guard::Fault { cond, .. } => args.push(cond),
                    Guard::Alignment { proved: true, .. } => {}
                }
            } else if let Some(ret) = &mechanics.returns[n] {
                args.extend(ret.iter().filter_map(|r| r.operand()));
            } else if let Some(p) = comparisons[n] {
                args.extend([p.lhs, p.rhs]);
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
    let mut listing = Listing {
        input,
        entry,
        opts,
        overlay,
        image,
        body,
        cfg: &cfg,
        values: &values,
        dead,
        folded: HashMap::new(),
        return_joins: HashMap::new(),
        uses: HashMap::new(),
        comparisons,
        guards,
        provenance: input.provenance.get(&entry),
        effects,
        mechanics,
        rendered,
        call_args,
        short_call_notes: false,
        live_params: HashSet::new(),
        addresses: HashMap::new(),
        stack_reads: HashMap::new(),
        local_anchor: None,
        aliases: HashMap::new(),
        rewrites: HashMap::new(),
        entry_params: BTreeMap::new(),
        entry_aliases: HashMap::new(),
        elided_mxcsr_status: false,
        folded_call_reads: false,
        noted_sites: RefCell::default(),
        trace_sites: RefCell::default(),
        statement_sites: RefCell::default(),
    };
    if !opts.strict {
        let host_observed = observations.reads.retains_state(entry);
        listing.plan_memory_addresses(host_observed, observations.reads);
        for (n, b) in body.blocks.iter().enumerate() {
            if let Some(base) = listing.call_dispatch(n, &b.term).map(|dispatch| dispatch.base) {
                listing.rendered[n].push(base);
            }
        }
        listing.plan_calls();
        listing.clean_producers(&hidden);
        if input.isa == "x86" && abi_elisions(input) {
            let controls: Vec<_> = listing.guards.iter().map(|g| match g {
                Some((Guard::Mxcsr(control), ..)) => Some(*control),
                _ => None,
            }).collect();
            let edge_starts = listing.push_live_edges(&hidden);
            let calls = &listing.call_args;
            (listing.aliases, listing.elided_mxcsr_status) = mxcsr_status(input, entry, body, &cfg, &values, &mut listing.dead,
                &listing.rendered, &controls, |n, reg| {
                    let call = &calls[n];
                    callbacks[n] || call.observation.retains_state() || observations.reads.observes_mxcsr_status(entry, BlockId(n as u32), call.target)
                        || call.target.is_none_or(|target| !input.functions.contains_key(&target))
                            && call.extra_reads.contains(&reg)
                },
                &listing.mechanics.tails, &omitted, observations.reads.observes_mxcsr_return(entry));
            listing.pop_live_edges(edge_starts);
            if listing.elided_mxcsr_status || !listing.aliases.is_empty() { listing.clean_producers(&hidden); }
        }
        if abi_elisions(input) {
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
        listing.plan_expressions();
        if !listing.rewrites.is_empty() { listing.clean_producers(&hidden); }
        listing.plan_entry_params();
        listing.plan_entry_aliases(register_names);
        listing.push_live_edges(&hidden);
        listing.fold(!host_observed && abi_elisions(input));
        listing.local_anchor = listing.addresses.iter().filter_map(|(&site, address)| {
            let (Site::Inst(block, i), MemoryAddress::Local(offset)) = (site, address) else { return None; };
            listing.visible(index(block), i, &body.blocks[index(block)].insts[i]).then_some(*offset)
        }).min();
    }
    listing.header(out, elided)?;
    if !opts.strict { listing.call_legend(out)?; }
    if let Some(proofs) = listing.proofs() {
        for note in &proofs.branches { writeln!(out, "  // {}", note_text(note))?; }
    }
    let mut emitted = vec![false; body.blocks.len()];
    for (n, &guard) in listing.guards.iter().enumerate() {
        if let Some((kind, trap, _, resumes)) = guard {
            emitted[index(trap.block)] = true;
            if let Guard::Alignment {
                bytes,
                proved: true,
                ..
            } = kind
            {
                write!(
                    out,
                    "  // proved: {bytes}B stack alignment under {} frame",
                    input.abi_name
                )?;
                listing.guard_trace(out, n, trap, resumes, true)?;
                writeln!(out)?;
            }
        }
    }
    if !opts.strict && !opts.verbose {
        listing.plan_return_joins(&mut emitted);
    }
    let mut fallthrough = None;
    for n in 0..body.blocks.len() {
        if emitted[n] {
            continue;
        }
        if !opts.strict && listing.loop_at(out, loop_cfg.as_ref().unwrap_or(&cfg), n, None, &mut emitted, &mut fallthrough)? {
            continue;
        }
        if fallthrough == Some(n) {
            listing.instructions(out, n, 2)?;
            fallthrough = None;
        } else {
            listing.block(out, n, 1)?;
        }
        emitted[n] = true;
        let mut n = n;
        if !opts.verbose {
            while let Some(guard @ (_, _, go, _)) = listing.guards[n] {
                let next = index(go.block);
                if emitted[next] || cfg.pred[next].as_slice() != [n] || !go.args.is_empty() { break; }
                listing.render_guard(out, n, 2, guard)?;
                listing.instructions(out, next, 2)?;
                emitted[next] = true;
                n = next;
            }
        }
        if !opts.strict && !opts.verbose {
            while let Term::Jump(edge) | Term::Call { continuation: edge, .. } = &body.blocks[n].term {
                let next = index(edge.block);
                if emitted[next] || cfg.pred[next].as_slice() != [n] || next == 0
                    || listing.edge_args(edge).next().is_some() || loop_cfg.as_ref().unwrap_or(&cfg).loops[next].is_some()
                    || listing.guards[next].is_some()
                { break; }
                listing.region_linear_term(out, n, 2)?;
                listing.instructions(out, next, 2)?;
                emitted[next] = true;
                n = next;
            }
        }
        // A unique adjacent preheader can initialize the loop's bindings
        // directly, without a jump to the next printed label.
        let structure = loop_cfg.as_ref().unwrap_or(&cfg);
        if !opts.strict && !opts.verbose && let Term::Jump(edge) = &body.blocks[n].term {
            let header = index(edge.block);
            if header > n && emitted[..header].iter().all(|&done| done)
                && let Some(lp) = &structure.loops[header]
                && structure.pred[header].iter().filter(|&&p| p != lp.latch).copied().eq([n])
                && listing.loop_at(out, structure, header, Some((n, edge)), &mut emitted, &mut fallthrough)?
            { continue; }
        }
        if !opts.strict
            && (listing.switch(out, n, &mut emitted)? || listing.if_at(out, n, &mut emitted, &mut fallthrough)?)
        {
            continue;
        }
        listing.term(out, n, 2)?;
    }
    listing.elided_site_notes(out)?;
    writeln!(out, "}}")
}

impl<'a> Listing<'a, '_, '_> {
    fn plan_memory_addresses(&mut self, host_observed: bool, reads: &super::facts::CallFlagReads) {
        if abi_elisions(self.input)
            && self.input.abi.pointer_displacement == arch_common::PointerDisplacement::Native
            && let Some(frame) = self.input.analysis.frames.get(&self.entry)
            && frame.stack_pointer() == Some(self.input.abi.stack_pointer)
        {
            use ir_analysis::frame::{SlotKind, SlotLifetime};
            // After a call containing an unmodeled instruction, its return
            // need not leave the frame at the recovered entry-SP coordinate.
            let mut adrift = vec![false; self.body.blocks.len()];
            let mut work: Vec<_> = self.input.analysis.unmodeled_calls
                .range((self.entry, BlockId(0))..=(self.entry, BlockId(u32::MAX)))
                .flat_map(|&(_, block)| self.body.blocks[index(block)].term.edges().map(|edge| index(edge.block)))
                .collect();
            for (n, block) in self.body.blocks.iter().enumerate() {
                if !matches!(block.term, Term::Call { .. }) { continue; }
                let id = BlockId(n as u32);
                let delta = self.input.analysis.calls.get(&(self.entry, id)).and_then(ir_analysis::CallInfo::return_stack_delta);
                let resident = self.call_args[n].target.is_some_and(|target| self.input.functions.contains_key(&target));
                let expected = i64::from(self.input.abi.call_return_stack_adjust);
                let candidate_adrift = reads.candidates_at(self.entry, id)
                    .filter(|target| self.input.functions.contains_key(target))
                    .any(|target| {
                        !self.effects.get(&target).is_some_and(Effects::register_transfer_safe)
                            || self.input.analysis.return_stack_delta(target) != Some(expected)
                            // Raw frame facts can also carry stack addresses in callee-saved registers.
                            || self.input.abi.callee_saved.iter().copied().any(|reg| {
                                reg != self.input.abi.stack_pointer && !self.input.analysis.preserves_at_call(target, reg)
                            })
                    });
                if candidate_adrift || delta.map_or(resident, |delta| delta != expected) {
                    work.extend(block.term.edges().map(|edge| index(edge.block)));
                }
            }
            while let Some(n) = work.pop() {
                if !std::mem::replace(&mut adrift[n], true) {
                    work.extend(self.body.blocks[n].term.edges().map(|edge| index(edge.block)));
                }
            }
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
                    if let Site::Inst(block, i) = site && !adrift[index(block)] {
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
                if self.field(base, offset).is_some() {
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
            && self.provenance.and_then(|p| p.get(&def.site))
                .is_some_and(|b| b.iter().any(ir_index::display::x86_undefined_flags));
        self.live_params = elide_producers(self.body, self.values, &mut self.dead, &self.rendered, &self.aliases,
            |site, inst| emitted_operands(&self.addresses, &self.rewrites, site, inst), |def| {
                self.mechanics.reads.contains(&def.site) || matches!(def.inst.op, Op::ReadReg(..))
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
                return (depth != 0 && entry_read(self.input, self.body, self.cfg, def.site, abi.stack_pointer)).then_some(offset);
            }
            current = def.inst;
        }
        None
    }

    fn plan_expressions(&mut self) {
        for (n, block) in self.body.blocks.iter().enumerate() {
            for (i, inst) in block.insts.iter().enumerate() {
                if self.dead[n][i] { continue; }
                let rewrite = if matches!(inst.op, Op::Binary(Binary::Add | Binary::Sub)) {
                    self.affine_stack(inst).map(expr::Rewrite::EntryStack)
                        .or_else(|| expr::shift_add(self.values, inst))
                } else if self.input.isa == "x86" && matches!(inst.op, Op::Concat | Op::ZExt(Width::B3)) {
                    expr::mxcsr_rounding(self.values, inst, |reg| super::facts::mxcsr(self.input, reg))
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

    fn plan_entry_aliases(&mut self, register_names: &OnceCell<HashSet<&'static str>>) {
        if self.overlay.is_none() { return; }
        for &reg in self.entry_params.keys() {
            let name = self.reg(reg);
            let Some(label) = self.param_label(&name, false) else { continue; };
            let alias = identifier(label);
            let reserved = register_names.get_or_init(|| self.input.supplements.reg_names
                .into_iter().flat_map(|names| (0..=u16::MAX).filter_map(move |id| names(RegId(id)))).collect());
            if reserved.contains(alias.as_ref())
                || label.strip_prefix("entry_") == Some(&*self.reg(self.input.abi.stack_pointer)) && self.has_entry_stack()
                || self.input.abi.all_arg_registers().any(|other| other != reg && {
                    let other = self.reg(other);
                    self.param_label(&other, false) == Some(label) || label.strip_prefix("entry_") == Some(&*other)
                })
            {
                continue;
            }
            self.entry_aliases.insert(reg, alias.into_owned());
        }
    }
}

impl<'a> Listing<'a, '_, '_> {

    fn elide_register_writes(&mut self, omitted: &[bool], observed: Option<&super::facts::RegisterReturns>) {
        let abi = self.input.abi;
        let mut regs: BTreeSet<_> = abi.all_arg_registers().chain(abi.all_result_registers())
            .filter(|r| !abi.callee_saved.contains(r)).collect();
        regs.extend(&self.mechanics.spilled);
        // Synthetic x86 fetch commits are not ABI outputs. Use the same
        // backward demand as other writes: an observing call, read or trap
        // needs exactly the last reaching commit on every incoming path.
        let fetch = abi.program_counter.filter(|_| self.input.isa == "x86");
        regs.extend(fetch);
        self.elide_writes(regs, omitted, observed);
    }

    fn elide_writes(&mut self, regs: impl IntoIterator<Item = RegId>, omitted: &[bool], observed: Option<&super::facts::RegisterReturns>) {
        let abi = self.input.abi;
        let fetch = abi.program_counter.filter(|_| self.input.isa == "x86");
        let exposed = |reg| observed.is_some_and(|outputs| outputs.contains_key(&reg));
        let len = self.body.blocks.len();
        let mut writes = Vec::new();
        let mut live_in = vec![false; len];
        let mut queued = vec![false; len];
        let mut work = VecDeque::new();
        for reg in regs {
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
                    Term::Call { .. } => self.call_args[n].reads(self.input, reg) || after && !self.call_kills(n, reg),
                    Term::IndirectJump { .. } if self.mechanics.returns[n].is_some() =>
                        abi.is_result_register(reg) || exposed(reg),
                    Term::IndirectJump { .. } if self.mechanics.tails[n] => {
                        self.call_args[n].reads(self.input, reg)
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
                        live |= super::facts::observes_snapshot(self.input, self.values, inst);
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
                let carry = self.simple_carry(inst);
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
                || self.call_args[n].observation.retains_state() || self.proofs().is_some()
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
            if dispatch.field.as_ref().is_some_and(|field| field.evidence == "overlay") { continue; }
            let Some((ptr, _, slot)) = self.loaded_field(target) else { continue; };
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
        unchanged_between(self.body, self.cfg, capture, use_site, |op| {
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

    fn header(&self, out: &mut impl Write, elided: bool) -> io::Result<()> {
        write!(
            out,
            "fn {}(",
            calls::name(self.input, self.overlay, self.entry)
        )?;
        let regs = (!self.opts.strict).then(|| calls::ordered_args(self.input.abi, |r| self.entry_params.contains_key(&r)));
        let open = !self.opts.strict && (self.entry_params.values().any(Option::is_none)
            || self.effects.get(&self.entry).is_none_or(|e| {
                !e.register_transfer_safe() || e.register_inputs_open || e.direct_inputs_incomplete
            }));
        for (i, param) in self.body.params.iter().enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            write!(out, "{param}")?;
        }
        if let Some(regs) = regs {
            let mut separator = if self.body.params.is_empty() { "" } else { ", " };
            for reg in regs {
                write!(out, "{separator}{}: ", self.entry_name(reg))?;
                if let Some(width) = self.entry_params[&reg] { write!(out, "{width}")?; }
                else { write!(out, "?")?; }
                separator = ", ";
            }
            if open { write!(out, "{separator}...")?; }
        }
        write!(out, ")")?;
        if !self.body.returns.is_empty() {
            write!(out, " -> (")?;
            for (i, width) in self.body.returns.iter().enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{width}")?;
            }
            write!(out, ")")?;
        }
        let display_entry = self.input.supplements.display_entry(self.entry);
        write!(
            out,
            " {{ // @{:#x} (ctx {})",
            display_entry.pc, display_entry.context.0
        )?;
        self.runtime_notes(out, self.entry)?;
        if !self.opts.strict {
            write!(out, "; witnessed {} register inputs; {}arity unproved", self.input.abi_name,
                if open { "open entry, " } else { "" })?;
            if self.has_entry_stack() {
                write!(out, "; entry_{} is the immutable entry stack pointer", self.reg(self.input.abi.stack_pointer))?;
            }
        }
        writeln!(out)?;
        if let Some(comment) = self.overlay.and_then(|o| o.function_comment(self.entry)) {
            writeln!(out, "  // {}", note_text(comment))?;
        }
        if self.opts.strict && let Some(signature) = self.input.analysis.signatures.get(&self.entry) {
            let mut used = self.input.abi.all_arg_registers()
                .filter(|reg| signature.inputs.contains_key(reg)).peekable();
            if used.peek().is_some() {
                write!(out, "  // ABI inputs:")?;
                for reg in used {
                    let name = self.reg(reg);
                    write!(out, " {name}")?;
                    if let Some(alias) = self.param_label(&name, false)
                    {
                        write!(out, "={}", note_text(alias))?;
                    }
                }
                writeln!(out)?;
            }
        }
        if !self.mechanics.implicit_restores.is_empty() {
            write!(out, "  // Prologue saves and exit restores are implicit for:")?;
            for &reg in &self.mechanics.implicit_restores { write!(out, " {}", self.reg(reg))?; }
            writeln!(out)?;
        }
        if let Some(anchor) = self.local_anchor {
            writeln!(out, "  // local_N: entry {}{} + hex byte offset N", self.reg(self.input.abi.stack_pointer), Offset(anchor.into()))?;
        }
        if !self.opts.strict { self.compact_notes(out, elided)?; }
        let targets = self.effects.get(&self.entry).map(|e| &e.transitive_callees);
        let local;
        let targets = if let Some(set) = targets {
            set
        } else {
            local = self
                .body
                .blocks
                .iter()
                .filter_map(|b| ir_analysis::extract::destination(&b.term))
                .filter(|target| self.input.functions.contains_key(target))
                .collect::<BTreeSet<_>>();
            &local
        };
        if !targets.is_empty() && (self.opts.strict || self.opts.verbose) {
            let limit = if self.opts.verbose {
                targets.len()
            } else {
                self.opts.max_inline_callees
            };
            write!(out, "  // via modeled calls: {}", targets.len())?;
            for (i, &target) in targets.iter().take(limit).enumerate() {
                write!(
                    out,
                    "{}{}",
                    if i == 0 { ": " } else { ", " },
                    calls::name(self.input, self.overlay, target)
                )?;
            }
            if targets.len() > limit {
                write!(out, " … ({} more)", targets.len() - limit)?;
            }
            writeln!(out)?;
        }
        Ok(())
    }

    fn compact_notes(&self, out: &mut impl Write, elided: bool) -> io::Result<()> {
        let open_abi_call = super::facts::open_call_flag_elisions(self.input) && self.call_args.iter().enumerate().any(|(n, call)| {
            !call.known && !call.observation.retains_state()
                && (matches!(self.body.blocks[n].term, Term::Call { .. }) || self.mechanics.tails[n])
        });
        let rounding = self.rewrites.iter().any(|(&site, rewrite)| {
            let Site::Inst(b, i) = site else { return false; };
            !self.dead[index(b)][i] && matches!(rewrite, expr::Rewrite::MxcsrRounding(_))
        });
        let fields = !self.opts.verbose && self.addresses.iter().any(|(&site, address)| {
            let (Site::Inst(b, i), &MemoryAddress::Field(base, offset)) = (site, address) else { return false; };
            let n = index(b);
            let block = &self.body.blocks[n];
            if self.visible(n, i, &block.insts[i]) {
                return self.overlay.is_none() || self.field(base, offset).is_some_and(|field| field.inferred());
            }
            // A folded single-level call still spells field_N; a vtable
            // dispatch instead spells its two offsets as vtable_N/slot_N.
            block.insts[i].results.first().is_some_and(|r| self.folded.contains_key(&r.id)
                && self.uses.get(&r.id) == Some(&(Site::Term(b), 1)))
                && self.call_dispatch(n, &block.term).is_some_and(|d| d.field.is_some_and(|field| field.inferred()))
        });
        let notes = [
            fields.then_some("field_N: inferred hex byte offset N (mN = -N)."),
            elided.then_some("ABI-dead flags elided (assumes ABI-conforming callers)."),
            open_abi_call.then_some("The standard ABI does not pass arithmetic flags as arguments to suspected open calls."),
            self.elided_mxcsr_status.then_some("Unobserved MXCSR sticky-status updates elided; control checks and rounding kept (opaque ABI calls do not observe incoming status)."),
            self.folded_call_reads.then_some("Redundant call-result captures use the unchanged register in their continuation."),
            rounding.then_some("rm(x):bv3 = concat(0:bv1, x[13] ^ x[14], x[14]); x[14:13] 00/01/10/11 -> 000/010/011/001."),
        ];
        let mut notes = notes.into_iter().flatten();
        if let Some(first) = notes.next() {
            write!(out, "  // {first}")?;
            for note in notes { write!(out, " {note}")?; }
            writeln!(out)?;
        }
        Ok(())
    }

    fn block(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        self.label(out, n, depth)?;
        self.instructions(out, n, depth + 1)
    }

    fn label(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        indent(out, depth)?;
        write!(out, "bb{n}")?;
        let mut params = self.body.blocks[n].params.iter()
            .filter(|p| self.opts.strict || self.live_params.contains(&p.id)).peekable();
        if params.peek().is_some() {
            write!(out, "(")?;
            for (i, param) in params.enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{param}")?;
            }
            write!(out, ")")?;
        }
        writeln!(out, ":")
    }

    fn instructions(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        for (i, inst) in self.body.blocks[n].insts.iter().enumerate() {
            if !self.visible(n, i, inst) {
                continue;
            }
            let site = Site::Inst(BlockId(n as u32), i);
            indent(out, depth)?;
            let infix = self.opts.infix && matches!(inst.op, Op::Binary(_));
            if self.opts.strict && !infix && !matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_))
                || matches!(inst.op, Op::Fp(_))
            {
                write!(
                    out,
                    "{};",
                    display_inst(inst, self.input.supplements.reg_names)
                )?;
            } else {
                let result_len = if self.simple_carry(inst) { 1 } else { inst.results.len() };
                for (i, result) in inst.results[..result_len].iter().enumerate() {
                    if i != 0 {
                        write!(out, ", ")?;
                    }
                    write!(out, "{result}")?;
                }
                if !inst.results.is_empty() {
                    write!(out, " = ")?;
                }
                self.expression(out, inst, Some(site))?;
                write!(out, ";")?;
            }
            self.trace(out, site, false)?;
            writeln!(out)?;
        }
        Ok(())
    }

    fn visible(&self, n: usize, i: usize, inst: &Inst) -> bool {
        !self.dead[n][i]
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

    fn proofs(&self) -> Option<&super::FunctionProofs> {
        if self.opts.strict { return None; }
        self.opts.proofs?.get(&self.entry)
    }

    pub fn operand(&self, out: &mut impl Write, arg: &Operand, address: bool) -> io::Result<()> {
        let arg = resolve_alias(&self.aliases, arg);
        match arg {
            Operand::Imm(bits) => self.literal(out, bits, address),
            Operand::Value(id) => {
                if let Some(proofs) = self.proofs() && let Some(bits) = proofs.constants.get(id) {
                    self.literal(out, bits, address)?;
                    if proofs.receipt_premises.is_empty() { return write!(out, " /* proved by sat-smt */"); }
                    return write!(out, " /* proved by sat-smt under {} */", note_text(&proofs.receipt_premises));
                }
                if self.folded.contains_key(id) {
                    let def = self.values.def(arg).expect("a folded SSA definition");
                    if let Op::Const(bits) = &def.inst.op { self.literal(out, bits, address) }
                    else { self.expression(out, def.inst, Some(def.site)) }
                } else {
                    write!(out, "%{}", id.0)
                }
            }
        }
    }

    pub(super) fn note_operand(&self, out: &mut impl Write, arg: &Operand) -> io::Result<()> {
        let arg = resolve_alias(&self.aliases, arg);
        if let Operand::Value(id) = arg && let Some(proofs) = self.proofs()
            && let Some(bits) = proofs.constants.get(id)
        {
            write!(out, "{bits}:{} (proved by sat-smt", bits.width())?;
            if !proofs.receipt_premises.is_empty() {
                let premises = note_text(&proofs.receipt_premises);
                write!(out, " under ")?;
                for (i, part) in premises.split("/*").enumerate() {
                    if i != 0 { out.write_all(b"/ *")?; }
                    out.write_all(part.as_bytes())?;
                }
            }
            return write!(out, ")");
        }
        if value(arg).is_some_and(|id| self.folded.contains_key(&id)) {
            let mut rendered = Vec::new();
            self.operand(&mut rendered, arg, false)?;
            let text = std::str::from_utf8(&rendered).map_err(io::Error::other)?;
            // Folded expressions can carry field, label or proof annotations.
            // Keep the expression, but render those delimiters as brackets.
            for (i, section) in text.split("/*").enumerate() {
                if i != 0 { out.write_all(b"[")?; }
                for (j, part) in section.split("*/").enumerate() {
                    if j != 0 { out.write_all(b"]")?; }
                    out.write_all(part.as_bytes())?;
                }
            }
            return Ok(());
        }
        self.exact_value(out, arg)
    }

    fn literal(&self, out: &mut impl Write, bits: &Bits, address: bool) -> io::Result<()> {
        if bits.width().bits() <= 64 {
            let addr = bits.low_u64();
            if !self.opts.strict
                && (address
                    || self.has_address_label(addr)
                    || self
                        .overlay
                        .is_some_and(|o| o.image_preview(addr).is_some()))
            {
                self.address(out, addr)?;
            } else {
                write!(out, "{addr:#x}")?;
            }
        } else if let Some(num) = bits.as_biguint() {
            write!(out, "0x{num:x}")?;
        }
        write!(out, ":{}", bits.width())
    }

    pub fn has_address_label(&self, addr: u64) -> bool {
        self.overlay.is_some_and(|o| o.global_name(addr).is_some())
            || self.readonly_string(addr).is_some()
    }

    pub fn address(&self, out: &mut impl Write, addr: u64) -> io::Result<()> {
        if let Some(name) = self.overlay.and_then(|o| o.global_name(addr)) {
            write!(out, "{} /* {addr:#x} */", identifier(name))?;
        } else {
            write!(out, "{addr:#x}")?;
        }
        if let Some(preview) = self.overlay.and_then(|o| o.image_preview(addr)) {
            write!(out, " /* .rdata: {:?} */", note_text(&preview))?;
        } else if let Some(string) = self.readonly_string(addr) {
            // Input's readonly spans do not retain section names.
            write!(out, " /* readonly: {:?} */", note_text(string))?;
        }
        Ok(())
    }

    fn readonly_string(&self, addr: u64) -> Option<&str> {
        let ranges = self.image.ranges();
        let (base, bytes) = ranges[ranges
            .partition_point(|&(base, _)| base <= addr)
            .checked_sub(1)?];
        let tail = bytes.get(usize::try_from(addr - base).ok()?..)?;
        let end = tail.iter().take(81).position(|&b| b == 0)?;
        let text = std::str::from_utf8(&tail[..end]).ok()?;
        (end >= 3 && text.chars().all(|c| !c.is_control())).then_some(text)
    }

    fn simple_carry(&self, inst: &Inst) -> bool {
        !self.opts.strict && matches!(inst.op, Op::Adc | Op::Sbb)
            && self.values.small(&inst.args[2]) == Some(0)
            && inst.results[1..].iter().all(|b| !self.uses.contains_key(&b.id))
    }

    fn expression(&self, out: &mut impl Write, inst: &Inst, site: Option<Site>) -> io::Result<()> {
        if let Some(rewrite) = site.and_then(|site| self.rewrites.get(&site)) {
            return match rewrite {
                expr::Rewrite::Multiply(base, factor) => {
                    let width = factor.width();
                    write!(out, "(")?;
                    self.operand(out, base, false)?;
                    if let Some(wide) = factor.as_biguint() {
                        write!(out, " * 0x{wide:x}:{width})")
                    } else {
                        write!(out, " * {:#x}:{width})", factor.low_u64())
                    }
                }
                expr::Rewrite::EntryStack(offset) => self.entry_stack(out, *offset),
                expr::Rewrite::MxcsrRounding(capture) => {
                    write!(out, "rm(")?;
                    self.operand(out, capture, false)?;
                    write!(out, ")")
                }
            };
        }
        let args = inst.args.as_slice();
        match (&inst.op, args) {
            (Op::Const(bits), []) => return self.literal(out, bits, false),
            (Op::ReadReg(reg, width), []) => {
                if let Some(offset) = inst.results.first().and_then(|b| self.stack_reads.get(&b.id)) {
                    return self.entry_stack(out, *offset);
                }
                if let Some(site) = site && !self.opts.strict && let Some(origin) = self.param_origin(inst, site) {
                    return write!(out, "{}:{width}", self.entry_name(origin));
                }
                let name = self.reg(*reg);
                if inst.results.first().is_some_and(|b| self.folded.contains_key(&b.id)) {
                    return write!(out, "{name}:{width}");
                }
                write!(out, "read_reg<{width}>({name})")?;
                if self.input.abi.is_arg_register(*reg)
                    && let Some(site) = site
                    && let Some(alias) = self.param_label(&name, false)
                    && entry_read(self.input, self.body, self.cfg, site, *reg)
                {
                    write!(out, " /* {} */", note_text(alias))?;
                }
                return Ok(());
            }
            (Op::WriteReg(reg, width), [arg]) => {
                write!(out, "{}:{width} = ", self.reg(*reg))?;
                return self.operand(out, arg, false);
            }
            (Op::ReadMem(access), [addr]) => return self.memory(out, *access, addr, site, false),
            (Op::WriteMem(access), [addr, data]) => {
                self.memory(out, *access, addr, site, true)?;
                write!(out, " = ")?;
                return self.operand(out, data, false);
            }
            (Op::Binary(op), [a, b]) => return self.binary(out, *op, a, b),
            (Op::Unary(op), [_]) => write!(out, "{}<{}>", op.name(), inst.results[0].width)?,
            (Op::Adc | Op::Sbb, [a, b, _]) if self.simple_carry(inst) => {
                return self.binary(out, if inst.op == Op::Adc { Binary::Add } else { Binary::Sub }, a, b);
            }
            (Op::Adc, _) => write!(out, "adc<{}>", inst.results[0].width)?,
            (Op::Sbb, _) => write!(out, "sbb<{}>", inst.results[0].width)?,
            (Op::Select, _) => write!(out, "select<{}>", inst.results[0].width)?,
            (Op::Extract { lo, width }, _) => write!(out, "extract<{lo}, {width}>")?,
            (Op::Concat, _) => write!(out, "concat<{}>", inst.results[0].width)?,
            (Op::ZExt(w), _) => write!(out, "zext{}", w.bits())?,
            (Op::SExt(w), _) => write!(out, "sext{}", w.bits())?,
            (Op::Trunc(w), _) => write!(out, "trunc{}", w.bits())?,
            (Op::LaneMap { lane, op }, _) => write!(out, "lane_map<{lane}, {}>", op.name())?,
            (Op::ByteSelect, _) => write!(out, "byte_select<{}>", inst.results[0].width)?,
            (Op::ReadInput(id, w), _) => write!(out, "read_input[{id}, {w}]")?,
            (Op::Havoc(w), _) => write!(out, "havoc<{w}>")?,
            (Op::Trap(reason), _) => write!(out, "trap[{reason}]")?,
            (Op::Barrier(reason), _) => write!(out, "barrier[{reason}]")?,
            (Op::DeviceRead(id, w), _) => write!(out, "device_read[{id}, {w}]")?,
            (Op::DeviceWrite(id, w), _) => write!(out, "device_write[{id}, {w}]")?,
            _ => unreachable!("verified L1 instruction"),
        }
        self.operands(out, args)
    }

    fn binary(&self, out: &mut impl Write, op: Binary, a: &Operand, b: &Operand) -> io::Result<()> {
        let operator = match op {
            Binary::Add => "+",
            Binary::Sub => "-",
            Binary::Mul => "*",
            Binary::And => "&",
            Binary::Or => "|",
            Binary::Xor => "^",
            Binary::Eq => "==",
            Binary::Ne => "!=",
            Binary::ULt | Binary::SLt => "<",
            Binary::ULe | Binary::SLe => "<=",
            Binary::Shl if !self.opts.strict => "<<",
            Binary::LShr if !self.opts.strict => ">>",
            Binary::AShr if !self.opts.strict => ">>s",
            Binary::UDiv
            | Binary::SDiv
            | Binary::URem
            | Binary::SRem
            | Binary::Shl
            | Binary::LShr
            | Binary::AShr
            | Binary::Rol
            | Binary::Ror => {
                write!(out, "{}<{}>(", op.name(), self.values.width(a))?;
                self.operand(out, a, false)?;
                write!(out, ", ")?;
                self.operand(out, b, false)?;
                return write!(out, ")");
            }
        };
        let width = self.values.width(a);
        if op == Binary::Add && !self.opts.strict {
            for (base, addend) in [(a, b), (b, a)] {
                let addend = resolve_alias(&self.aliases, addend);
                if let Some(bits) = self.values.bits(addend) && let Some(magnitude) = negative_addend(bits) {
                    write!(out, "(")?;
                    self.operand(out, base, false)?;
                    if let Some(wide) = magnitude.as_biguint() {
                        return write!(out, " - 0x{wide:x}:{width})");
                    }
                    // A typed entry pointer fixes the modular width of a
                    // displacement. Do not elide the type on an arbitrary SSA sum.
                    if matches!(width, Width::B32 | Width::B64) && magnitude.low_u64() <= u16::MAX.into()
                        && self.entry_param(base).is_some()
                    {
                        return write!(out, " - {:#x})", magnitude.low_u64());
                    }
                    return write!(out, " - {:#x}:{width})", magnitude.low_u64());
                }
            }
        }
        if op.is_comparison() {
            if !self.opts.strict && matches!(op, Binary::Eq | Binary::Ne) && width == self.values.width(b) {
                write!(out, "(")?;
                self.equality(out, a, operator, b)?;
                return write!(out, ")");
            }
            let ty = if matches!(op, Binary::SLt | Binary::SLe) {
                's'
            } else {
                'u'
            };
            write!(out, "({ty}{}(", width.bits())?;
            self.operand(out, a, false)?;
            write!(out, ") {operator} {ty}{}(", width.bits())?;
            self.operand(out, b, false)?;
            return write!(out, "))");
        }
        if self.opts.strict || self.values.width(b) != width { write!(out, "{width}")?; }
        write!(out, "(")?;
        self.operand(out, a, false)?;
        write!(out, " {operator} ")?;
        self.operand(out, b, false)?;
        write!(out, ")")
    }

    fn equality(&self, out: &mut impl Write, lhs: &Operand, op: &str, rhs: &Operand) -> io::Result<()> {
        for (i, (arg, other)) in [(lhs, rhs), (rhs, lhs)].into_iter().enumerate() {
            if i != 0 { write!(out, " {op} ")?; }
            if self.values.small(arg) == Some(0) && self.values.bits(other).is_none()
                && !self.has_address_label(0) && self.overlay.is_none_or(|o| o.image_preview(0).is_none())
                && !value(arg).is_some_and(|id| self.proofs().is_some_and(|p| p.constants.contains_key(&id)))
            {
                write!(out, "0")?;
            } else {
                self.operand(out, arg, false)?;
            }
        }
        Ok(())
    }

    fn memory(
        &self,
        out: &mut impl Write,
        access: Access,
        addr: &Operand,
        site: Option<Site>,
        store: bool,
    ) -> io::Result<()> {
        let Access {
            width,
            endian,
            align,
        } = access;
        if let Some(MemoryAddress::Local(offset)) = site.and_then(|site| self.addresses.get(&site)) {
            let displacement = offset.abs_diff(self.local_anchor.expect("known local anchor"));
            if store { write!(out, "{width} ")?; }
            write!(out, "local_{displacement:x}")?;
        } else if let Some(&MemoryAddress::Stack(offset)) = site.and_then(|site| self.addresses.get(&site)) {
            if store { write!(out, "*({width}*)")?; }
            else { write!(out, "*")?; }
            if offset == 0 { write!(out, "(")?; }
            self.entry_stack(out, offset)?;
            if offset == 0 { write!(out, ")")?; }
        } else if let Some(&MemoryAddress::Field(base, offset)) = site.and_then(|site| self.addresses.get(&site)) {
            let field = self.field(base, offset).expect("planned field spelling");
            let compact = !self.opts.verbose && field.inferred();
            if compact && store { write!(out, "{width} ")?; }
            self.object(out, base)?;
            write!(out, "->{}", identifier(&field.name))?;
            if !compact {
                write!(out, " /* {}:{width} ({})", Offset(offset.into()), field.evidence)?;
                if let Some(ty) = field.ty {
                    write!(out, " ({})", note_text(ty))?;
                }
                write!(out, "; base=")?;
                self.exact_value(out, base)?;
                write!(out, " */")?;
            }
        } else if !self.opts.strict && store && width == self.input.abi.pointer_width
            && let Some(reg) = self.entry_param(addr)
        {
            // Same width spelling as a local store. The entry parameter is
            // already typed; retain the access width, endianness and alignment.
            write!(out, "{width} *{}", self.entry_name(reg))?;
        } else if !self.opts.strict && !store {
            write!(out, "*")?;
            if self.entry_param(addr).is_some() {
                self.object(out, addr)?;
            } else if value(addr).is_some_and(|id| !self.folded.contains_key(&id)) {
                self.operand(out, addr, true)?;
            } else {
                write!(out, "(")?;
                self.operand(out, addr, true)?;
                write!(out, ")")?;
            }
        } else {
            write!(out, "*({width}*)(")?;
            self.operand(out, addr, true)?;
            write!(out, ")")?;
        }
        if endian == Endian::Big || align != 1 {
            write!(
                out,
                " /* {} align={align} */",
                if endian == Endian::Big { "be" } else { "le" }
            )?;
        }
        Ok(())
    }

    fn has_entry_stack(&self) -> bool {
        !self.stack_reads.is_empty() || self.addresses.values().any(|a| matches!(a, MemoryAddress::Stack(_)))
            || self.rewrites.values().any(|r| matches!(r, expr::Rewrite::EntryStack(_)))
    }

    fn entry_stack(&self, out: &mut impl Write, offset: i64) -> io::Result<()> {
        let abi = self.input.abi;
        if offset == 0 { return write!(out, "entry_{}:{}", self.reg(abi.stack_pointer), abi.pointer_width); }
        write!(out, "(entry_{}:{} {} {:#x}:{})", self.reg(abi.stack_pointer), abi.pointer_width,
            if offset < 0 { "-" } else { "+" }, offset.unsigned_abs(), abi.pointer_width)
    }

    pub(super) fn entry_param(&self, base: &Operand) -> Option<RegId> {
        if self.values.width(base) != self.input.abi.pointer_width { return None; }
        let Def { inst, site, .. } = self.values.def(base)?;
        self.param_origin(inst, site)
    }

    fn param_origin(&self, inst: &Inst, site: Site) -> Option<RegId> {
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

    fn field(&self, base: &Operand, offset: i64) -> Option<FieldLabel<'_>> {
        let reg = self.entry_param(base);
        let indexed_type = reg.and_then(|reg| {
            self.input
                .supplements
                .index?
                .summary(self.entry)?
                .input_types
                .get(&reg.0)
                .map(String::as_str)
        });
        if let Some(reg) = reg
            && let Some(overlay) = self.overlay
        {
            let name = self.reg(reg);
            let explicit = self.param_label(&name, true);
            let hint = explicit.or(indexed_type).unwrap_or(&name);
            if let Some((field, ty)) = overlay.struct_field(hint, offset) {
                return Some(FieldLabel {
                    name: field.into(),
                    ty,
                    evidence: "overlay",
                });
            }
            if explicit.is_some() {
                return Some(FieldLabel {
                    name: field_name("field", offset).into(),
                    ty: None,
                    evidence: "overlay type",
                });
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
        if inferred || indexed_type.is_some_and(|ty| ty.starts_with("ptr") && ty.contains(" -> S"))
        {
            return Some(FieldLabel {
                name: field_name("field", offset).into(),
                ty: None,
                evidence: if inferred { "Retypd" } else { "indexed Retypd" },
            });
        }
        None
    }

    fn register_current(&self, base: &Operand, use_site: Site) -> bool {
        let Some(def) = self.values.def(base) else {
            return true;
        };
        let Op::ReadReg(reg, _) = def.inst.op else {
            return true;
        };
        register_unchanged(self.input, self.body, self.cfg, def.site, use_site, reg)
    }

    fn object(&self, out: &mut impl Write, base: &Operand) -> io::Result<()> {
        if let Some(reg) = self.entry_param(base) {
            write!(out, "{}", self.entry_name(reg))
        } else {
            self.operand(out, base, false)
        }
    }

    pub(super) fn entry_name(&self, reg: RegId) -> EntryName<'_> {
        self.entry_aliases.get(&reg).map_or_else(|| EntryName::Register(self.reg(reg)),
            |name| EntryName::Alias(Cow::Borrowed(name)))
    }

    fn param_label(&self, name: &str, ty: bool) -> Option<&str> {
        let overlay = self.overlay?;
        if ty { overlay.param_type(self.entry, name) } else { overlay.param_name(self.entry, name) }
    }

    fn exact_value(&self, out: &mut impl Write, base: &Operand) -> io::Result<()> {
        // Avoid nesting address-preview comments inside the spelling's annotation.
        if let Some(id) = value(base) {
            write!(out, "%{}", id.0)
        } else if let Operand::Imm(bits) = base {
            write!(out, "{bits}:{}", bits.width())
        } else {
            unreachable!()
        }
    }

    /// A dispatch shape is evidence about captured loads, not permission
    /// to reload them. Only fold_dispatches can authorize the inline form.
    pub fn dispatch(
        &self,
        target: &Operand,
        slot: Option<ir_index::DispatchSlot>,
    ) -> Option<Dispatch<'a, '_>> {
        if self.opts.strict {
            return None;
        }
        let (ptr, offset, _) = self.loaded_field(target)?;
        let inline = self.folded.contains_key(&value(target)?);
        if let Some((base, vptr, _)) = self.loaded_field(ptr)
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
        let field = self.field(ptr, offset)?;
        Some(Dispatch {
            base: ptr,
            vptr: None,
            offset,
            field: Some(field),
            inline,
        })
    }

    pub fn call_stack(&self, out: &mut impl Write, n: usize) -> io::Result<()> {
        if let Some((base, offset)) = self.mechanics.call_stack.get(n).copied().flatten() {
            let abi = self.input.abi;
            write!(out, "{}:{} = ", self.reg(abi.stack_pointer), abi.pointer_width)?;
            self.operand(out, base, false)?;
            if offset != 0 {
                write!(out, " {} {:#x}:{}", if offset < 0 { "-" } else { "+" }, offset.unsigned_abs(), abi.pointer_width)?;
            }
            write!(out, "; ")?;
        }
        Ok(())
    }

    pub fn dispatch_name(
        &self,
        out: &mut impl Write,
        dispatch: &Dispatch<'_, '_>,
        annotate: bool,
    ) -> io::Result<()> {
        if dispatch.inline || self.entry_param(dispatch.base).is_some() {
            self.object(out, dispatch.base)?;
        } else if !annotate {
            self.note_operand(out, dispatch.base)?;
        } else {
            self.operand(out, dispatch.base, false)?;
        }
        if let Some(vptr) = dispatch.vptr {
            if vptr == 0 {
                write!(out, "->vtable")?;
            } else {
                write!(out, "->{}", field_name("vtable", vptr))?;
            }
            write!(out, "->{}", field_name("slot", dispatch.offset))
        } else {
            match &dispatch.field {
                Some(field) => write!(out, "->{}", identifier(&field.name)),
                None => write!(out, "->{}", field_name("slot", dispatch.offset)),
            }
        }
    }

    pub fn dispatch_details(
        &self,
        out: &mut impl Write,
        dispatch: &Dispatch<'_, '_>,
    ) -> io::Result<()> {
        let offset = Offset(dispatch.offset.into());
        if let Some(vptr) = dispatch.vptr {
            write!(
                out,
                "vptr{}, slot{offset}; dispatch shape",
                Offset(vptr.into())
            )
        } else {
            let field = dispatch.field.as_ref().expect("a one-level dispatch field");
            write!(out, "{offset}; {}", field.evidence)
        }
    }

    fn loaded_field(&self, target: &Operand) -> Option<(&'a Operand, i64, Site)> {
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
        Some((base, offset, site))
    }

    fn operands(&self, out: &mut impl Write, args: &[Operand]) -> io::Result<()> {
        write!(out, "(")?;
        for (i, arg) in args.iter().enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            self.operand(out, arg, false)?;
        }
        write!(out, ")")
    }

    fn trace(&self, out: &mut impl Write, site: Site, started: bool) -> io::Result<bool> {
        self.statement_sites.borrow_mut().clear();
        self.trace_part(out, site, started)
    }

    // Folded operands and any additional sites on this same statement
    // share one first-seen address set. A new printed statement resets it.
    fn trace_part(&self, out: &mut impl Write, site: Site, mut started: bool) -> io::Result<bool> {
        let visit = |out: &mut _, arg: &Operand, started| {
            if value(arg).is_some_and(|id| self.folded.contains_key(&id)) {
                self.trace_part(out, self.values.def(arg).expect("a folded SSA definition").site, started)
            } else {
                Ok(started)
            }
        };
        match site {
            Site::Inst(b, i) => {
                let args = &self.body.blocks[index(b)].insts[i].args;
                if let Some(rewrite) = self.rewrites.get(&site) {
                    let mut fuel = 8;
                    for arg in args { started = self.trace_condition(out, arg, started, &mut fuel)?; }
                    if let Some(arg) = rewrite.operand() {
                        started = visit(out, resolve_alias(&self.aliases, arg), started)?;
                    }
                } else if let Some(MemoryAddress::Field(base, _)) = self.addresses.get(&site)
                    && value(base).is_some_and(|id| self.folded.contains_key(&id))
                    && matches!(self.values.def(base).map(|d| &d.inst.op), Some(Op::ReadMem(_)))
                {
                    started = visit(out, base, started)?;
                } else {
                    for arg in args { started = visit(out, arg, started)?; }
                }
            }
            Site::Term(b) => {
                if self.opts.strict {
                    let mut status: io::Result<()> = Ok(());
                    self.body.blocks[index(b)].term.visit_operands(|arg| {
                        if status.is_ok() {
                            status = visit(out, arg, started).map(|next| { started = next; });
                        }
                    });
                    status?;
                } else {
                    for arg in &self.rendered[index(b)] { started = visit(out, arg, started)?; }
                    if let Term::BranchIf { cond, .. } = &self.body.blocks[index(b)].term {
                        started = self.trace_condition(out, cond, started, &mut 32)?;
                    }
                }
            }
        }
        self.trace_provenance(out, site, started)
    }

    fn trace_condition(&self, out: &mut impl Write, cond: &Operand, mut started: bool, fuel: &mut u8) -> io::Result<bool> {
        if *fuel != 0 && let Some(Def { inst, site: site @ Site::Inst(b, i), .. }) = self.values.def(cond)
            && self.dead[index(b)][i]
        {
            *fuel -= 1;
            for arg in &inst.args { started = self.trace_condition(out, arg, started, fuel)?; }
            started = self.trace_provenance(out, site, started)?;
        }
        Ok(started)
    }

    fn trace_provenance(&self, out: &mut impl Write, site: Site, mut started: bool) -> io::Result<bool> {
        if let Some(bundle) = self
            .provenance
            .and_then(|p| p.get(&site))
            .filter(|b| !b.is_empty())
        {
            if !started {
                write!(out, " //")?;
            }
            started = true;
            for src in bundle.iter() {
                if !self.opts.strict && !self.opts.verbose && !self.statement_sites.borrow_mut().insert(src.address) {
                    continue;
                }
                write!(out, " @{:#x}", src.address.pc)?;
                if src.address.context != self.entry.context {
                    write!(out, ":c{}", src.address.context.0)?;
                }
                let notes = self.site_notes(src.address);
                if notes.0.is_some() || notes.1.is_some() {
                    if !self.opts.strict { self.noted_sites.borrow_mut().insert(src.address); }
                    write_site_notes(out, notes)?;
                }
                self.runtime_notes(out, src.address)?;
            }
            if self.opts.verbose {
                let block = match site { Site::Inst(b, _) | Site::Term(b) => b };
                write!(out, " (bb{})", block.0)?;
            }
        }
        Ok(started)
    }

    fn runtime_notes(&self, out: &mut impl Write, address: Address) -> io::Result<()> {
        let Some(presentation) = self.input.supplements.trace else { return Ok(()); };
        let trace = presentation.trace;
        let hits = trace.hits_at(address.into());
        let mut observed = trace.edges_at(address.into(),self.entry.into())
            .filter(|(edge, _)| edge.kind != ir_index::trace::EdgeKind::DirectCall).peekable();
        if hits.is_none() && observed.peek().is_none() || !self.trace_sites.borrow_mut().insert(address) { return Ok(()); }
        if let Some(hits) = hits { write!(out, " /* trace: hit {hits}× */")?; }
        if observed.peek().is_some() {
            for (edge, count) in observed.by_ref().take(8) {
                let dst = trace.code(edge.dst,edge.dst_context);
                let label = if self.opts.strict { "Corroborated" } else { "Observed" };
                write!(out, " /* {label} ({}) -> {:#x}", ir_index::trace::PROVENANCE, dst.0)?;
                if let Some(ctx) = dst.1 { write!(out,"/ctx{ctx}")?; }
                write!(out," hit {count}×")?;
                if let Some(vptr) = edge.vptr {
                    write!(out, " vptr={vptr:#x}")?;
                    if let Some(class) = presentation.classes.get(&vptr) {
                        write!(out, " RTTI {}", note_text(class))?;
                    }
                }
                write!(out, " */")?;
            }
            let omitted = observed.count();
            if omitted > 0 { write!(out, " /* trace: {omitted} more observed witnesses */")?; }
        }
        Ok(())
    }

    fn site_notes(&self, address: Address) -> (Option<&str>, Option<&str>) {
        self.overlay.map_or((None, None), |overlay| (
            overlay.site_note(self.entry, address),
            overlay.site_note_utf16le(self.entry, address),
        ))
    }

    fn elided_site_notes(&self, out: &mut impl Write) -> io::Result<()> {
        if self.opts.strict || self.overlay.is_none() && self.input.supplements.trace.is_none() { return Ok(()); }
        let Some(provenance) = self.provenance else { return Ok(()); };
        let mut written = self.noted_sites.borrow_mut();
        for src in provenance.values().flat_map(|bundle| bundle.iter()) {
            if written.contains(&src.address) { continue; }
            let notes = self.site_notes(src.address);
            let at = src.address;
            let observed = self.input.supplements.trace.is_some_and(|p| !self.trace_sites.borrow().contains(&at)
                && (p.trace.hits_at(at.into()).is_some() || p.trace.edges_at(at.into(),self.entry.into())
                    .any(|(edge,_)| edge.kind != ir_index::trace::EdgeKind::DirectCall)));
            if notes.0.is_none() && notes.1.is_none() && !observed { continue; }
            written.insert(src.address);
            write!(out, "  // elided site @{:#x}", src.address.pc)?;
            if src.address.context != self.entry.context { write!(out, ":c{}", src.address.context.0)?; }
            write_site_notes(out, notes)?;
            self.runtime_notes(out, at)?;
            writeln!(out)?;
        }
        Ok(())
    }

    fn condition(
        &self,
        out: &mut impl Write,
        n: usize,
        cond: &Operand,
        inverted: bool,
    ) -> io::Result<()> {
        let complement = if inverted {
            match self.comparisons[n].and_then(Predicate::operator) {
                Some("==") => Some("!="),
                Some("!=") => Some("=="),
                Some("<") => Some(">="),
                Some("<=") => Some(">"),
                Some(">") => Some("<="),
                Some(">=") => Some("<"),
                _ => None,
            }
        } else {
            None
        };
        let inverted = inverted && complement.is_none();
        if inverted {
            write!(out, "!(")?;
        }
        if let Some(pred) = self.comparisons[n] {
            let sign = if pred.signed() { 's' } else { 'u' };
            let width = self.values.width(pred.lhs).bits();
            let op = complement.unwrap_or_else(|| pred.operator().expect("a renderable predicate"));
            if pred.equality().is_some() && self.values.width(pred.lhs) == self.values.width(pred.rhs) {
                return self.equality(out, pred.lhs, op, pred.rhs);
            }
            if pred.test {
                write!(out, "(")?;
            }
            write!(out, "{sign}{width}(")?;
            self.operand(out, pred.lhs, false)?;
            write!(out, ") {} {sign}{width}(", if pred.test { "&" } else { op })?;
            self.operand(out, pred.rhs, false)?;
            write!(out, ")")?;
            if pred.test {
                write!(out, ") {op} 0")?;
            }
        } else {
            self.operand(out, cond, false)?;
        }
        if inverted {
            write!(out, ")")?;
        }
        Ok(())
    }

    fn term(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        let site = Site::Term(BlockId(n as u32));
        let term = &self.body.blocks[n].term;
        if let Some(guard @ (_, _, go, _)) = self.guards[n] {
            self.render_guard(out, n, depth, guard)?;
            return self.goto(out, go, depth, None);
        }
        match term {
            Term::Jump(edge) => return self.goto(out, edge, depth, Some(site)),
            Term::BranchIf { cond, yes, no } => {
                indent(out, depth)?;
                write!(out, "if (")?;
                self.condition(out, n, cond, false)?;
                if !self.opts.strict && !self.opts.verbose
                    && self.edge_args(yes).next().is_none() && self.edge_args(no).next().is_none()
                {
                    write!(out, ") goto bb{}; else goto bb{};", yes.block.0, no.block.0)?;
                    self.trace(out, site, false)?;
                    return writeln!(out);
                }
                write!(out, ") {{")?;
                self.trace(out, site, false)?;
                writeln!(out)?;
                self.goto(out, yes, depth + 1, None)?;
                indent(out, depth)?;
                writeln!(out, "}} else {{")?;
                self.goto(out, no, depth + 1, None)?;
                indent(out, depth)?;
                return writeln!(out, "}}");
            }
            Term::Call { continuation, .. } => {
                indent(out, depth)?;
                self.call(out, n, term)?;
                if !self.opts.strict && !self.opts.verbose && !self.return_joins.contains_key(&index(continuation.block)) {
                    write!(out, " goto bb{}", continuation.block.0)?;
                    self.edge_operands(out, continuation)?;
                    write!(out, ";")?;
                    self.trace(out, site, false)?;
                    return writeln!(out);
                }
                self.trace(out, site, false)?;
                writeln!(out)?;
                return self.goto(out, continuation, depth, None);
            }
            Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => {}
        }
        indent(out, depth)?;
        if !self.opts.strict && self.mechanics.tails[n] {
            self.call(out, n, term)?;
            self.trace(out, site, false)?;
            return writeln!(out);
        }
        if !self.opts.strict && let Some(results) = &self.mechanics.returns[n] {
            write!(out, "return")?;
            if let [arg] = results.as_slice() {
                write!(out, " ")?;
                self.return_value(out, *arg)?;
            } else if !results.is_empty() {
                write!(out, " (")?;
                for (i, arg) in results.iter().enumerate() {
                    if i != 0 { write!(out, ", ")?; }
                    self.return_value(out, *arg)?;
                }
                write!(out, ")")?;
            }
            write!(out, ";")?;
            self.trace(out, site, false)?;
            return writeln!(out);
        }
        match term {
            Term::IndirectJump { context, target } => {
                write!(out, "jump_indirect(")?;
                self.operand(out, context, false)?;
                write!(out, ", ")?;
                self.operand(out, target, true)?;
                write!(out, ")")?;
            }
            Term::Return(args) if args.is_empty() => write!(out, "return")?,
            Term::Return(args) => {
                write!(out, "return ")?;
                self.operands(out, args)?;
            }
            Term::TrapExit(reason) => write!(out, "trap_exit[{reason}]")?,
            Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } => unreachable!(),
        }
        write!(out, ";")?;
        self.trace(out, site, false)?;
        writeln!(out)
    }

    fn return_value(&self, out: &mut impl Write, value: ReturnValue<'_>) -> io::Result<()> {
        match value {
            ReturnValue::Expr(arg) => self.operand(out, arg, false),
            ReturnValue::Reg(reg, width) => write!(out, "{}:{width}", self.reg(reg)),
        }
    }

    fn render_guard(&self, out: &mut impl Write, n: usize, depth: usize, guard: GuardEdges<'_>) -> io::Result<()> {
        let (guard, trap, _, resumes) = guard;
        let site = Site::Term(BlockId(n as u32));
        let trap_block = &self.body.blocks[index(trap.block)];
        let mode = if matches!(trap_block.term, Term::Jump(_)) { "resumes" } else { "exits" };
        let reason = if let Term::TrapExit(reason) = trap_block.term { reason }
            else if let Some(i) = resumes && let Op::Trap(reason) = trap_block.insts[i].op { reason }
            else { unreachable!("recognized guard") };
        if matches!(guard, Guard::Alignment { proved: true, .. }) { return Ok(()); }
        let explicit_callback = resumes.is_some();
        indent(out, depth)?;
        match guard {
            Guard::Alignment { ptr, bytes, .. } => {
                write!(out, "require_aligned(")?;
                self.operand(out, ptr, false)?;
                write!(out, ", {bytes})")?;
            }
            Guard::Mxcsr(captured) => {
                write!(out, "require_default_mxcsr(")?;
                let base = resolve_alias(&self.aliases, captured);
                if self.values.def(base).is_none_or(|d| !matches!(d.inst.op, Op::ReadReg(..)))
                    || !self.register_current(base, site)
                { self.operand(out, base, false)?; }
                write!(out, ")")?;
            }
            Guard::Fault { cond, trap_on_true } => {
                write!(out, "require(")?;
                if trap_on_true { write!(out, "!(")?; }
                self.operand(out, cond, false)?;
                if trap_on_true { write!(out, ")")?; }
                write!(out, ")")?;
            }
        }
        // The guard matcher has proved a single-predecessor flush-only
        // prefix, followed by the matching trap. Keep the architectural
        // commits in order, and all their source PCs, on the same statement.
        if let Some(i) = resumes && i != 0 && matches!(trap_block.term, Term::TrapExit(_))
            && trap_block.insts[i].args.is_empty()
        {
            write!(out, " else trap_exit[{reason}]; // trap[{reason}](); snapshot: {{")?;
            for (j, flush) in trap_block.insts[..i].iter().enumerate() {
                if !self.visible(index(trap.block), j, flush) { continue; }
                write!(out, " ")?;
                self.expression(out, flush, Some(Site::Inst(trap.block, j)))?;
                write!(out, ";")?;
            }
            write!(out, " }}")?;
            self.guard_trace(out, n, trap, resumes, true)?;
            for j in 0..i { self.trace_part(out, Site::Inst(trap.block, j), true)?; }
            return writeln!(out);
        }
        if explicit_callback {
            write!(out, " else {{ // trap[{reason}] ({mode})")?;
            self.guard_trace(out, n, trap, resumes, true)?;
            writeln!(out)?;
            self.instructions(out, index(trap.block), depth + 1)?;
            if matches!(trap_block.term, Term::TrapExit(_)) {
                self.term(out, index(trap.block), depth + 1)?;
            }
            indent(out, depth)?;
            return writeln!(out, "}}");
        }
        if matches!(guard, Guard::Mxcsr(_)) { write!(out, "; // fp_control_state ({mode})")?; }
        else { write!(out, "; // trap[{reason}] ({mode})")?; }
        self.guard_trace(out, n, trap, resumes, true)?;
        writeln!(out)
    }

    fn guard_trace(
        &self,
        out: &mut impl Write,
        n: usize,
        trap: &Edge,
        resumes: Option<usize>,
        started: bool,
    ) -> io::Result<()> {
        write!(out, "; bb{} trap bb{}", n, trap.block.0)?;
        let mut started = self.trace(out, Site::Term(BlockId(n as u32)), started)?;
        if let Some(i) = resumes {
            started = self.trace_part(out, Site::Inst(trap.block, i), started)?;
        }
        self.trace_part(out, Site::Term(trap.block), started)?;
        Ok(())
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
                let Some((Guard::Alignment { proved: true, .. }, _, go, _)) = self.guards[n] else { break; };
                let k = index(go.block);
                if k == 0 || !go.args.is_empty() || self.cfg.pred[k].as_slice() != [n] { break; }
                n = k;
            }
        }
    }

    fn edge_return(&self, out: &mut impl Write, edge: &Edge, depth: usize, site: Option<Site>) -> io::Result<bool> {
        let Some(&end) = self.return_joins.get(&index(edge.block)) else { return Ok(false); };
        indent(out, depth)?;
        write!(out, "return ")?;
        self.operand(out, &edge.args[0], false)?;
        write!(out, ";")?;
        let ret = Site::Term(BlockId(end as u32));
        if let Some(site) = site {
            let started = self.trace(out, site, false)?;
            self.trace_part(out, ret, started)?;
        } else {
            self.trace(out, ret, false)?;
        }
        writeln!(out)?;
        Ok(true)
    }

    fn edge_args<'b>(&'b self, edge: &'b Edge) -> impl Iterator<Item = &'b Operand> + 'b {
        edge.args.iter().zip(&self.body.blocks[index(edge.block)].params)
            .filter(|(_, param)| self.opts.strict || self.live_params.contains(&param.id)).map(|(arg, _)| arg)
    }

    fn edge_operands(&self, out: &mut impl Write, edge: &Edge) -> io::Result<()> {
        let mut args = self.edge_args(edge).peekable();
        if args.peek().is_none() { return Ok(()); }
        write!(out, "(")?;
        for (i, arg) in args.enumerate() {
            if i != 0 { write!(out, ", ")?; }
            self.operand(out, arg, false)?;
        }
        write!(out, ")")
    }

    fn goto(
        &self,
        out: &mut impl Write,
        edge: &Edge,
        depth: usize,
        site: Option<Site>,
    ) -> io::Result<()> {
        if self.edge_return(out, edge, depth, site)? { return Ok(()); }
        indent(out, depth)?;
        write!(out, "goto bb{}", edge.block.0)?;
        self.edge_operands(out, edge)?;
        write!(out, ";")?;
        if let Some(site) = site {
            self.trace(out, site, false)?;
        }
        writeln!(out)
    }

    /// Structured edges retain parallel SSA parameter bindings, including backedges.
    fn bind(
        &self,
        out: &mut impl Write,
        edge: &Edge,
        depth: usize,
        site: Option<Site>,
    ) -> io::Result<()> {
        if self.edge_return(out, edge, depth, site)? { return Ok(()); }
        let empty = self.edge_args(edge).next().is_none();
        if !self.opts.verbose && empty {
            let Some(site @ Site::Term(b)) = site else { return Ok(()); };
            if matches!(self.body.blocks[index(b)].term, Term::Call { .. }) { return Ok(()); }
            let Some(provenance) = self.provenance else { return Ok(()); };
            if provenance.get(&site).is_none_or(|bundle| {
                self.cfg.pred[index(b)].iter().any(|&p| provenance.get(&Site::Term(BlockId(p as u32))) == Some(bundle))
            }) { return Ok(()); }
        }
        indent(out, depth)?;
        if empty {
            write!(out, "// next bb{}", edge.block.0)?;
        } else {
            write!(out, "bind bb{}", edge.block.0)?;
            self.edge_operands(out, edge)?;
            write!(out, ";")?;
        }
        if let Some(site) = site {
            self.trace(out, site, empty)?;
        }
        writeln!(out)
    }

    fn chain(
        &self,
        out: &mut impl Write,
        nodes: &[usize],
        depth: usize,
        emitted: &mut [bool],
    ) -> io::Result<()> {
        for &n in nodes {
            emitted[n] = true;
            if !self.opts.verbose && self.body.blocks[n].params.is_empty() {
                self.instructions(out, n, depth)?;
            } else {
                self.block(out, n, depth)?;
            }
            let site = Site::Term(BlockId(n as u32));
            let term = &self.body.blocks[n].term;
            if matches!(term, Term::Call { .. }) {
                indent(out, depth + 1)?;
                self.call(out, n, term)?;
                self.trace(out, site, false)?;
                writeln!(out)?;
            }
            self.bind(
                out,
                term.edges().next().expect("a single-successor chain"),
                depth + 1,
                Some(site),
            )?;
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments, reason = "borrowed region and CFG constraints")]
    fn region(
        &self, cfg: &Cfg, mut from: usize, mut n: usize, end: usize, claimed: &mut [bool], nesting: u8,
        natural: Option<&NaturalLoop>,
    ) -> Option<Vec<RegionNode>> {
        let mut nodes = Vec::new();
        let mut merge = false;
        while n != end {
            let root = nodes.is_empty() && n == from;
            let has_external_input = if root {
                false
            } else if merge {
                cfg.pred[n].iter().any(|&p| !claimed[p] || !cfg.dominates(from, p))
            } else {
                cfg.pred[n].as_slice() != [from]
            };
            if n == 0 && !root || claimed[n] || has_external_input {
                return None;
            }
            claimed[n] = true;
            if let Some((_, trap, go, _)) = self.guards[n] {
                if cfg.pred[index(trap.block)].contains(&n) { return None; }
                nodes.push(RegionNode::Guard(n));
                from = n;
                n = index(go.block);
                merge = false;
                continue;
            }
            match &self.body.blocks[n].term {
                Term::Jump(edge) | Term::Call { continuation: edge, .. } => {
                    nodes.push(RegionNode::Linear(n));
                    from = n;
                    n = index(edge.block);
                    merge = false;
                }
                Term::BranchIf { yes, no, .. } if yes.block != no.block && nesting != 0 => {
                    if let Some(lp) = natural {
                        let inside = |edge: &Edge| lp.members.binary_search(&index(edge.block)).is_ok();
                        match (inside(yes), inside(no)) {
                            (true, false) | (false, true) => {
                                // Do not turn a pre-test header into a post-test
                                // loop just to put its extra exit inside.
                                if root && !self.has_visible_instructions(n) { return None; }
                                let escape_on_true = inside(no);
                                nodes.push(RegionNode::Escape(n, escape_on_true));
                                from = n;
                                n = index(if escape_on_true { no.block } else { yes.block });
                                merge = false;
                                continue;
                            }
                            (false, false) => return None,
                            (true, true) => {}
                        }
                    }
                    let join = cfg.join(n)?;
                    if join != end && !cfg.dominates(n, join) { return None; }
                    nodes.push(RegionNode::Branch(BranchShape {
                        block: n,
                        yes: self.region(cfg, n, index(yes.block), join, claimed, nesting - 1, None)?,
                        no: self.region(cfg, n, index(no.block), join, claimed, nesting - 1, None)?,
                    }));
                    from = n;
                    n = join;
                    merge = true;
                }
                Term::BranchIf { .. } | Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => return None,
            }
        }
        Some(nodes)
    }

    fn region_linear_term(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        let term = &self.body.blocks[n].term;
        let site = Site::Term(BlockId(n as u32));
        if matches!(term, Term::Call { .. }) {
            indent(out, depth)?;
            self.call(out, n, term)?;
            self.trace(out, site, false)?;
            writeln!(out)?;
        }
        let edge = term.edges().next().expect("linear region terminator");
        if self.edge_args(edge).next().is_some() || self.has_visible_instructions(n) {
            self.bind(out, edge, depth, Some(site))?;
        }
        Ok(())
    }

    fn has_visible_instructions(&self, n: usize) -> bool {
        self.body.blocks[n].insts.iter().enumerate().any(|(i, inst)| self.visible(n, i, inst))
    }

    fn region_empty(&self, edge: &Edge, nodes: &[RegionNode]) -> bool {
        self.edge_args(edge).next().is_none() && nodes.iter().all(|node| match *node {
            RegionNode::Linear(n) if !self.has_visible_instructions(n) => {
                matches!(&self.body.blocks[n].term, Term::Jump(edge) if self.edge_args(edge).next().is_none())
            }
            RegionNode::Linear(_) | RegionNode::Branch(_) | RegionNode::Guard(_) | RegionNode::Escape(..) => false,
        })
    }

    fn region_branch(&self, out: &mut impl Write, shape: &BranchShape, depth: usize, emitted: &mut [bool]) -> io::Result<()> {
        if self.region_switch(out, shape, depth, emitted)? { return Ok(()); }
        indent(out, depth)?;
        self.region_conditional(out, shape, depth, emitted)
    }

    // An enclosing diamond or natural loop may already own the ladder.
    // Follow only the non-matching arm, and only through empty test blocks.
    fn region_switch(&self, out: &mut impl Write, shape: &BranchShape, depth: usize, emitted: &mut [bool]) -> io::Result<bool> {
        if !matches!(shape.yes.as_slice(), [RegionNode::Branch(_)])
            && !matches!(shape.no.as_slice(), [RegionNode::Branch(_)])
        { return Ok(false); }
        let Some(mut test) = self.case_test(shape.block) else { return Ok(false); };
        let selector = test.selector;
        let mut current = shape;
        let mut keys = BTreeSet::new();
        let mut arms = Vec::new();
        let fallback = loop {
            let Term::BranchIf { yes, .. } = &self.body.blocks[current.block].term else { unreachable!() };
            let (case, rest) = if std::ptr::eq(yes, test.case) {
                (&current.yes, &current.no)
            } else {
                (&current.no, &current.yes)
            };
            keys.insert(test.key);
            arms.push((current.block, test.key, test.case, case));
            let [RegionNode::Branch(next)] = rest.as_slice() else { break rest; };
            if self.edge_args(test.next).next().is_some() || self.has_visible_instructions(next.block) { break rest; }
            let Some(candidate) = self.case_test(next.block) else { break rest; };
            if candidate.selector != selector || keys.contains(&candidate.key) { break rest; }
            current = next;
            test = candidate;
        };
        if arms.len() < 2 { return Ok(false); }
        let returns = self.cfg.join(shape.block).is_some_and(|k| self.return_joins.contains_key(&k));
        self.switch_header(out, selector, depth)?;
        for (block, key, edge, nodes) in arms {
            emitted[block] = true;
            self.case_label(out, block, key, depth + 1)?;
            self.region_arm(out, edge, nodes, depth + 2, emitted)?;
            if !returns {
                indent(out, depth + 2)?;
                writeln!(out, "break;")?;
            }
        }
        indent(out, depth + 1)?;
        writeln!(out, "default:")?;
        self.region_arm(out, test.next, fallback, depth + 2, emitted)?;
        indent(out, depth)?;
        writeln!(out, "}}")?;
        Ok(true)
    }

    fn region_conditional(&self, out: &mut impl Write, shape: &BranchShape, depth: usize, emitted: &mut [bool]) -> io::Result<()> {
        let n = shape.block;
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term else { unreachable!() };
        let y_empty = self.region_empty(yes, &shape.yes);
        let z_empty = self.region_empty(no, &shape.no);
        let (yes, no, y, z) = if y_empty { (no, yes, &shape.no, &shape.yes) }
            else { (yes, no, &shape.yes, &shape.no) };
        write!(out, "if (")?;
        self.condition(out, n, cond, y_empty)?;
        write!(out, ") {{")?;
        self.trace(out, Site::Term(BlockId(n as u32)), false)?;
        writeln!(out)?;
        self.region_arm(out, yes, y, depth + 1, emitted)?;
        if !y_empty && !z_empty {
            indent(out, depth)?;
            if let [RegionNode::Branch(next)] = z.as_slice()
                && self.edge_args(no).next().is_none() && !self.has_visible_instructions(next.block)
            {
                write!(out, "}} else ")?;
                emitted[next.block] = true;
                return self.region_conditional(out, next, depth, emitted);
            }
            writeln!(out, "}} else {{")?;
            self.region_arm(out, no, z, depth + 1, emitted)?;
        } else {
            self.region_arm(out, no, z, depth + 1, emitted)?;
        }
        indent(out, depth)?;
        writeln!(out, "}}")
    }

    fn region_arm(&self, out: &mut impl Write, edge: &Edge, nodes: &[RegionNode], depth: usize, emitted: &mut [bool]) -> io::Result<()> {
        self.bind(out, edge, depth, None)?;
        self.region_nodes(out, nodes, depth, emitted, None)
    }

    fn region_nodes(&self, out: &mut impl Write, nodes: &[RegionNode], depth: usize, emitted: &mut [bool],
        named_header: Option<usize>,
    ) -> io::Result<()> {
        let instructions = |out: &mut _, n| {
            if named_header == Some(n) {
                self.instructions(out, n, depth)?;
                Ok(depth)
            } else {
                self.region_instructions(out, n, depth)
            }
        };
        for node in nodes {
            match node {
                RegionNode::Linear(n) => {
                    emitted[*n] = true;
                    let depth = instructions(out, *n)?;
                    self.region_linear_term(out, *n, depth)?;
                }
                RegionNode::Branch(shape) => {
                    emitted[shape.block] = true;
                    let depth = instructions(out, shape.block)?;
                    self.region_branch(out, shape, depth, emitted)?;
                }
                RegionNode::Guard(n) => {
                    emitted[*n] = true;
                    let depth = instructions(out, *n)?;
                    let guard @ (_, _, go, _) = self.guards[*n].expect("checked guard");
                    self.render_guard(out, *n, depth, guard)?;
                    self.bind(out, go, depth, None)?;
                }
                RegionNode::Escape(n, on_true) => {
                    emitted[*n] = true;
                    let depth = instructions(out, *n)?;
                    let Term::BranchIf { cond, yes, no } = &self.body.blocks[*n].term else { unreachable!() };
                    let (escape, go) = if *on_true { (yes, no) } else { (no, yes) };
                    indent(out, depth)?;
                    write!(out, "if (")?;
                    self.condition(out, *n, cond, !*on_true)?;
                    write!(out, ") {{")?;
                    let site = Site::Term(BlockId(*n as u32));
                    self.trace(out, site, false)?;
                    writeln!(out)?;
                    self.goto(out, escape, depth + 1, None)?;
                    indent(out, depth)?;
                    writeln!(out, "}}")?;
                    self.bind(out, go, depth, None)?;
                }
            }
        }
        Ok(())
    }

    fn region_instructions(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<usize> {
        if self.body.blocks[n].params.iter().any(|p| self.live_params.contains(&p.id)) {
            self.label(out, n, depth)?;
            self.instructions(out, n, depth + 1)?;
            Ok(depth + 1)
        } else {
            self.instructions(out, n, depth)?;
            Ok(depth)
        }
    }

    fn if_at(&self, out: &mut impl Write, n: usize, emitted: &mut [bool], fallthrough: &mut Option<usize>) -> io::Result<bool> {
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term else {
            return Ok(false);
        };
        if self.guards[n].is_some() {
            return Ok(false);
        }
        let Some(join) = self.cfg.join(n) else {
            if !self.opts.verbose && self.cfg.loops[n].is_none() {
                for (early, next, inverted) in [(yes, no, false), (no, yes, true)] {
                    let k = index(early.block);
                    let go = index(next.block);
                    if k == 0 || go == 0 || emitted[k] || emitted[go] || k == go
                        || self.cfg.pred[k].as_slice() != [n] || self.cfg.pred[go].as_slice() != [n]
                        || self.edge_args(next).next().is_some() || self.cfg.loops[go].is_some()
                        || !matches!(self.body.blocks[k].term, Term::Return(_) | Term::TrapExit(_))
                        || matches!(self.body.blocks[go].term, Term::Return(_) | Term::TrapExit(_))
                        || (0..go).any(|p| !emitted[p] && p != k)
                    { continue; }
                    write!(out, "    if (")?;
                    self.condition(out, n, cond, inverted)?;
                    write!(out, ") {{")?;
                    self.trace(out, Site::Term(BlockId(n as u32)), false)?;
                    writeln!(out)?;
                    emitted[k] = true;
                    self.bind(out, early, 3, None)?;
                    let depth = self.region_instructions(out, k, 3)?;
                    self.term(out, k, depth)?;
                    writeln!(out, "    }}")?;
                    *fallthrough = Some(go);
                    return Ok(true);
                }
            }
            return self.terminal_if(out, n, cond, yes, no, emitted);
        };
        if !self.opts.verbose && yes.block != no.block {
            let mut claimed = emitted.to_vec();
            if let Some(y) = self.region(self.cfg, n, index(yes.block), join, &mut claimed, 24, None)
                && let Some(z) = self.region(self.cfg, n, index(no.block), join, &mut claimed, 24, None)
            {
                // No separately emitted edge may enter the join. Keep its label
                // when it is needed by a parallel SSA binding or a loop.
                let can_fall_through = !emitted[join]
                    && claimed[..join].iter().all(|&b| b)
                    && self.cfg.pred[join].iter().all(|&p| p == n || claimed[p] && !emitted[p])
                    && self.cfg.loops[join].is_none()
                    && !self.body.blocks[join].params.iter().any(|p| self.live_params.contains(&p.id));
                self.region_branch(out, &BranchShape { block: n, yes: y, no: z }, 2, emitted)?;
                if can_fall_through {
                    *fallthrough = Some(join);
                } else if !self.return_joins.contains_key(&join) {
                    writeln!(out, "    goto bb{join};")?;
                }
                return Ok(true);
            }
        }
        let Some(y) = self.cfg.chain(self.body, n, index(yes.block), join) else {
            return Ok(false);
        };
        let Some(z) = self.cfg.chain(self.body, n, index(no.block), join) else {
            return Ok(false);
        };
        if y.iter().chain(&z).any(|&i| emitted[i]) || yes.block == no.block {
            return Ok(false);
        }
        let (yes, no, y, z, inverted) = if y.is_empty() && yes.args.is_empty() && !z.is_empty() {
            (no, yes, z, y, true)
        } else {
            (yes, no, y, z, false)
        };
        write!(out, "    if (")?;
        self.condition(out, n, cond, inverted)?;
        write!(out, ") {{")?;
        self.trace(out, Site::Term(BlockId(n as u32)), false)?;
        writeln!(out)?;
        self.bind(out, yes, 3, None)?;
        self.chain(out, &y, 3, emitted)?;
        if !z.is_empty() || !no.args.is_empty() {
            writeln!(out, "    }} else {{")?;
            self.bind(out, no, 3, None)?;
            self.chain(out, &z, 3, emitted)?;
        }
        writeln!(out, "    }}")?;
        if !self.return_joins.contains_key(&join) { writeln!(out, "    goto bb{join};")?; }
        Ok(true)
    }

    fn terminal_if(
        &self,
        out: &mut impl Write,
        n: usize,
        cond: &Operand,
        yes: &Edge,
        no: &Edge,
        emitted: &mut [bool],
    ) -> io::Result<bool> {
        let local = |edge: &Edge| {
            let k = index(edge.block);
            k != 0
                && !emitted[k]
                && self.cfg.pred[k].as_slice() == [n]
                && matches!(
                    self.body.blocks[k].term,
                    Term::Return(_) | Term::TrapExit(_)
                )
        };
        if !local(yes) || !local(no) {
            return Ok(false);
        }
        write!(out, "    if (")?;
        self.condition(out, n, cond, false)?;
        write!(out, ") {{")?;
        self.trace(out, Site::Term(BlockId(n as u32)), false)?;
        writeln!(out)?;
        for (i, edge) in [yes, no].into_iter().enumerate() {
            if i != 0 {
                writeln!(out, "    }} else {{")?;
            }
            let k = index(edge.block);
            emitted[k] = true;
            self.bind(out, edge, 3, None)?;
            let depth = if self.opts.verbose {
                self.block(out, k, 3)?;
                4
            } else {
                self.region_instructions(out, k, 3)?
            };
            self.term(out, k, depth)?;
        }
        writeln!(out, "    }}")?;
        Ok(true)
    }

    fn loop_at(&self, out: &mut impl Write, cfg: &Cfg, n: usize, preheader: Option<(usize, &Edge)>,
        emitted: &mut [bool], fallthrough: &mut Option<usize>,
    ) -> io::Result<bool> {
        let Some(lp) = &cfg.loops[n] else { return Ok(false); };
        let latch = lp.latch;
        if self.guards[latch].is_some() { return Ok(false); }
        let complete = |claimed: &[bool], emitted: &[bool], exit: &Edge| {
            let exit = index(exit.block);
            exit != n && (!claimed[exit] || emitted[exit])
                && lp.members.iter().all(|&i| claimed[i] && !emitted[i])
                && claimed.iter().zip(emitted).filter(|&(now, before)| *now && !*before).count() == lp.members.len()
        };
        let condition = |cond: &Operand| self.values.small(cond).is_none();
        if latch != n && self.guards[n].is_none() && !self.has_visible_instructions(n)
            && let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term
            && condition(cond)
        {
            for (enter, exit, inverted) in [(yes, no, false), (no, yes, true)] {
                if enter.block == exit.block || index(enter.block) == n { continue; }
                let mut claimed = emitted.to_vec();
                claimed[n] = true;
                let Some(nodes) = self.region(cfg, n, index(enter.block), n, &mut claimed, 24, None) else { continue; };
                if !complete(&claimed, emitted, exit) || !claimed[latch] || emitted[latch] { continue; }
                if let Some((p, edge)) = preheader { self.bind(out, edge, 2, Some(Site::Term(BlockId(p as u32))))?; }
                self.loop_header(out, cfg, n, latch)?;
                emitted[n] = true;
                write!(out, "    while (")?;
                self.condition(out, n, cond, inverted)?;
                write!(out, ") {{")?;
                self.trace(out, Site::Term(BlockId(n as u32)), false)?;
                writeln!(out)?;
                self.region_arm(out, enter, &nodes, 3, emitted)?;
                writeln!(out, "    }}")?;
                self.loop_exit(out, n, n, exit, emitted, fallthrough)?;
                return Ok(true);
            }
        }
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[latch].term else { return Ok(false); };
        let (back, exit, inverted) = if index(yes.block) == n {
            (yes, no, false)
        } else if index(no.block) == n {
            (no, yes, true)
        } else {
            return Ok(false);
        };
        if emitted[latch] || !condition(cond) || index(exit.block) == latch { return Ok(false); }
        let mut claimed = emitted.to_vec();
        let Some(nodes) = self.region(cfg, n, n, latch, &mut claimed, 24, Some(lp)) else { return Ok(false); };
        if n != latch && cfg.pred[latch].iter().any(|&p| !claimed[p] || emitted[p]) { return Ok(false); }
        claimed[latch] = true;
        if !complete(&claimed, emitted, exit) { return Ok(false); }
        if let Some((p, edge)) = preheader { self.bind(out, edge, 2, Some(Site::Term(BlockId(p as u32))))?; }
        self.loop_header(out, cfg, n, latch)?;
        writeln!(out, "    do {{")?;
        self.region_nodes(out, &nodes, 3, emitted, Some(n))?;
        emitted[latch] = true;
        if latch == n { self.instructions(out, n, 3)?; }
        else { self.region_instructions(out, latch, 3)?; }
        if self.edge_args(back).next().is_some() {
            // Evaluate the condition with the old parameter values. Parallel
            // backedge bindings are performed only on the continuing edge.
            write!(out, "      loop_more_bb{n}: bv1 = ")?;
            self.condition(out, latch, cond, inverted)?;
            write!(out, ";")?;
            self.trace(out, Site::Term(BlockId(latch as u32)), false)?;
            writeln!(out, "\n      if (loop_more_bb{n}) {{")?;
            self.bind(out, back, 4, None)?;
            writeln!(out, "      }}\n    }} while (loop_more_bb{n});")?;
        } else {
            write!(out, "    }} while (")?;
            self.condition(out, latch, cond, inverted)?;
            write!(out, ");")?;
            self.trace(out, Site::Term(BlockId(latch as u32)), false)?;
            writeln!(out)?;
        }
        self.loop_exit(out, n, latch, exit, emitted, fallthrough)?;
        Ok(true)
    }

    fn loop_header(&self, out: &mut impl Write, cfg: &Cfg, n: usize, latch: usize) -> io::Result<()> {
        if self.opts.verbose || cfg.pred[n].iter().any(|&p| p != latch)
            || self.body.blocks[n].params.iter().any(|p| self.live_params.contains(&p.id))
        { self.label(out, n, 1)?; }
        Ok(())
    }

    fn loop_exit(&self, out: &mut impl Write, header: usize, test: usize, exit: &Edge, emitted: &[bool], fallthrough: &mut Option<usize>) -> io::Result<()> {
        let n = index(exit.block);
        if !self.opts.verbose && self.cfg.pred[n].as_slice() == [test] && self.edge_args(exit).next().is_none()
            && (header + 1..emitted.len()).find(|&i| !emitted[i]) == Some(n)
        {
            *fallthrough = Some(n);
            Ok(())
        } else {
            self.goto(out, exit, 2, None)
        }
    }

    fn switch(&self, out: &mut impl Write, n: usize, emitted: &mut [bool]) -> io::Result<bool> {
        let Some(test) = self.case_test(n) else {
            return Ok(false);
        };
        let selector = test.selector;
        let mut current = n;
        let mut test = test;
        let mut chain = Vec::new();
        let mut keys = BTreeSet::new();
        let fallback = loop {
            keys.insert(test.key);
            chain.push((current, test.key, test.case));
            let next = test.next;
            let k = index(next.block);
            let block = &self.body.blocks[k];
            if k == 0 || self.cfg.pred[k].as_slice() != [current]
                || emitted[k] || self.cfg.join(n) == Some(k)
                || !next.args.is_empty()
                || !block.params.is_empty()
                || block
                    .insts
                    .iter()
                    .enumerate()
                    .any(|(i, inst)| self.visible(k, i, inst))
            {
                break next;
            }
            let Some(candidate) = self.case_test(k) else {
                break next;
            };
            if candidate.selector != selector || keys.contains(&candidate.key) {
                break next;
            }
            current = k;
            test = candidate;
        };
        if chain.len() < 2 {
            return Ok(false);
        }
        let join = self.cfg.join(n).filter(|k| !self.return_joins.contains_key(k));
        self.switch_header(out, selector, 2)?;
        let mut breaks = false;
        for (block, key, edge) in chain {
            emitted[block] = true;
            self.case_label(out, block, key, 3)?;
            breaks |= self.switch_arm(out, block, edge, join, emitted)?;
        }
        writeln!(out, "      default:")?;
        breaks |= self.switch_arm(out, current, fallback, join, emitted)?;
        writeln!(out, "    }}")?;
        if let Some(join) = join.filter(|_| breaks) {
            writeln!(out, "    goto bb{join};")?;
        }
        Ok(true)
    }

    fn switch_header(&self, out: &mut impl Write, (context, target): (Option<&Operand>, &Operand), depth: usize) -> io::Result<()> {
        indent(out, depth)?;
        write!(out, "switch (")?;
        if let Some(context) = context {
            write!(out, "(u{}(", self.values.width(context).bits())?;
            self.operand(out, context, false)?;
            write!(out, "), ")?;
        }
        write!(out, "u{}(", self.values.width(target).bits())?;
        self.operand(out, target, false)?;
        if context.is_some() {
            write!(out, ")")?;
        }
        writeln!(out, ")) {{")
    }

    fn case_label(&self, out: &mut impl Write, block: usize, (context, target): (Option<u64>, u64), depth: usize) -> io::Result<()> {
        indent(out, depth)?;
        if let Some(context) = context {
            write!(out, "case ({context:#x}, {target:#x}): // bb{block}")?;
        } else {
            write!(out, "case {target:#x}: // bb{block}")?;
        }
        self.trace(out, Site::Term(BlockId(block as u32)), true)?;
        writeln!(out)
    }

    // Consume exclusively owned straight-line case bodies, never a shared
    // target. A break transfers to the actual postdominator, not the last key.
    fn switch_arm(&self, out: &mut impl Write, mut from: usize, mut edge: &'a Edge, join: Option<usize>, emitted: &mut [bool]) -> io::Result<bool> {
        let mut site = None;
        loop {
            let n = index(edge.block);
            if Some(n) == join {
                self.bind(out, edge, 4, site)?;
                writeln!(out, "        break;")?;
                return Ok(true);
            }
            let term = &self.body.blocks[n].term;
            if n == 0 || emitted[n] || self.cfg.pred[n].as_slice() != [from] || self.opts.verbose
                || self.cfg.loops[n].is_some() || matches!(term, Term::BranchIf { .. })
            {
                self.goto(out, edge, 4, site)?;
                return Ok(false);
            }
            emitted[n] = true;
            self.bind(out, edge, 4, site)?;
            let depth = self.region_instructions(out, n, 4)?;
            site = Some(Site::Term(edge.block));
            from = n;
            match term {
                Term::Jump(next) => edge = next,
                Term::Call { continuation, .. } => {
                    indent(out, depth)?;
                    self.call(out, n, term)?;
                    self.trace(out, Site::Term(edge.block), false)?;
                    writeln!(out)?;
                    site = None;
                    edge = continuation;
                }
                Term::BranchIf { .. } | Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => {
                    self.term(out, n, depth)?;
                    return Ok(false);
                }
            }
        }
    }

    fn case_test(&self, n: usize) -> Option<CaseTest<'a>> {
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term else {
            return None;
        };
        if self.guards[n].is_some() {
            return None;
        }
        let split = |a, b| {
            self.values
                .small(b)
                .map(|k| (a, k))
                .or_else(|| self.values.small(a).map(|k| (b, k)))
        };
        if let Some(p) = self.comparisons[n]
            && let Some(equal) = p.equality()
        {
            let (selector, key) = split(p.lhs, p.rhs)?;
            let (case, next) = if equal { (yes, no) } else { (no, yes) };
            return Some(CaseTest {
                selector: (None, selector),
                key: (None, key),
                case,
                next,
            });
        }
        // Discovery's recovered computed-jump lanes compare the entire
        // (decode context, machine PC) pair. Do not match them by PC alone.
        let both = self.values.def(cond)?;
        let (Op::Binary(Binary::And), [ctx, dst]) = (&both.inst.op, both.inst.args.as_slice())
        else {
            return None;
        };
        let match_eq = |arg| {
            let inst = self.values.def(arg)?.inst;
            if let (Op::Binary(Binary::Eq), [a, b]) = (&inst.op, inst.args.as_slice()) {
                split(a, b)
            } else {
                None
            }
        };
        let (context, ctx_key) = match_eq(ctx)?;
        let (target, dst_key) = match_eq(dst)?;
        Some(CaseTest {
            selector: (Some(context), target),
            key: (Some(ctx_key), dst_key),
            case: yes,
            next: no,
        })
    }
}

struct CaseTest<'a> {
    selector: (Option<&'a Operand>, &'a Operand),
    key: (Option<u64>, u64),
    case: &'a Edge,
    next: &'a Edge,
}

fn negative_addend(bits: &Bits) -> Option<Bits> {
    let width = bits.width();
    let top = width.bits() - 1;
    if let Some(value) = bits.as_biguint() {
        let sign = Bits::one_hot(width, top)?;
        let sign = sign.as_biguint()?;
        (value > sign).then(|| Bits::from_biguint(width, (sign << 1usize) - value))
    } else {
        (bits.low_u64() > 1u64 << top).then(|| Bits::from_u64(width, bits.low_u64().wrapping_neg()))
    }
}

fn field_name(prefix: &str, offset: i64) -> String {
    format!(
        "{prefix}_{}{:x}",
        if offset < 0 { "m" } else { "" },
        offset.unsigned_abs()
    )
}

fn write_site_notes(out: &mut impl Write, (note, utf16): (Option<&str>, Option<&str>)) -> io::Result<()> {
    if let Some(note) = note { write!(out, " [{}]", note_text(note))?; }
    if let Some(text) = utf16 { write!(out, " [UTF-16LE: {}]", note_text(text))?; }
    Ok(())
}

fn indent(out: &mut impl Write, depth: usize) -> io::Result<()> {
    for _ in 0..depth {
        write!(out, "  ")?;
    }
    Ok(())
}

pub(super) fn note_text(text: &str) -> Cow<'_, str> {
    if !text.contains("*/") && !text.chars().any(char::is_control) { return Cow::Borrowed(text); }
    let mut escaped = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c.is_control() { escaped.extend(c.escape_debug()); }
        else {
            escaped.push(c);
            if c == '*' && chars.peek() == Some(&'/') { escaped.push(' '); }
        }
    }
    Cow::Owned(escaped)
}

pub(super) fn identifier(name: &str) -> Cow<'_, str> {
    if name.split("::").all(|part| {
        part.as_bytes().first().is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
            && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    }) {
        Cow::Borrowed(name)
    } else {
        Cow::Owned(format!("{:?}", note_text(name)))
    }
}
