//! Call-site batch evaluation helpers built directly on `ir-analysis` and `ir-eval`.

use std::collections::{BTreeMap, BTreeSet};

use arch_common::Abi;
use ir_analysis::Pc;
use ir_core::{
    ast::{BlockId, Function, Op, Operand, RegId, Term},
    memory::{MemoryContract, RegisterEffect},
    provenance::{Address, Site as IrSite},
};
use ir_eval::sandbox::{
    self, CalleeResolver, ResolvedFunction, SandboxConfig, ScratchBufferAlias, ScratchBufferSpec,
    Verdict,
};
use ir_image::{AdmittedImage, ImageBytes};
use ir_index::{CallArgValue, CallSiteArg, PublishedSummary};
use ir_workbench::eval_status as status;

use crate::error::{Result, SdkError};

use super::{
    EvalResult, ProjectContext,
    guest::{
        FRAME_BACKING, FRAME_BACKING_NAME, FRAME_BUFFER, Guest, MAX_BUFFER, MAX_FUNCTIONS,
        MAX_PREDECESSOR_LIFTS, MAX_SITES, MAX_STEPS, MAX_TOTAL_STEPS, RESERVED_EXECUTION_LIFTS,
        Resolver, cartridge_elf, concrete_readonly, token_widths,
    },
    project_sandbox_result,
};

/// Provenance flags copied from an indexed function summary.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
pub struct EvidenceProvenance {
    /// True if the function summary comes from a declared signature.
    pub declared: bool,
    /// True if the function has a verified receipt.
    pub proved_receipt: bool,
    /// True if the function came from a linked library.
    pub linked_library: bool,
}

impl From<&PublishedSummary> for EvidenceProvenance {
    fn from(row: &PublishedSummary) -> Self {
        Self {
            declared: row.machine().declared,
            proved_receipt: row.local().proved_receipt,
            linked_library: row.local().linked_library,
        }
    }
}

/// One indexed call site queued for batch evaluation.
#[derive(Clone, Debug)]
pub struct BatchCallSite {
    /// Entry PC of the calling function.
    pub caller: Pc,
    /// Display name of the calling function.
    pub caller_name: String,
    /// PC of the call instruction inside the caller.
    pub call_pc: Pc,
    /// Recovered call-site arguments from the index.
    pub args: Vec<CallSiteArg>,
    /// True when the index truncated recovered arguments for this site.
    pub call_args_truncated: bool,
    /// Provenance metadata for the caller function.
    pub caller_provenance: EvidenceProvenance,
}

/// Options controlling [`evaluate_call_sites`].
#[derive(Clone, Debug)]
pub struct BatchOptions {
    /// Step budget per individual call site.
    pub max_steps: usize,
    /// Combined step budget across the entire batch.
    pub max_total_steps: usize,
    /// Maximum number of call sites executed.
    pub max_sites: usize,
    /// Supply default x86 MXCSR controls (`0x1f80`) unless overridden.
    pub assume_default_mxcsr: bool,
    /// Map initial writable ELF/PE data or read-only N64 boot payload.
    pub include_initial_data: bool,
    /// Retain full initialized memory snapshots on every row (defaults to `false`
    /// to avoid copying megabytes of guest memory per call site).
    pub include_memory_snapshot: bool,
}

impl Default for BatchOptions {
    fn default() -> Self {
        Self {
            max_steps: super::DEFAULT_EVAL_STEPS,
            max_total_steps: MAX_TOTAL_STEPS,
            max_sites: MAX_SITES,
            assume_default_mxcsr: false,
            include_initial_data: false,
            include_memory_snapshot: false,
        }
    }
}

/// Result of evaluating (or skipping) one call site in a batch.
#[derive(Clone, Debug)]
pub enum BatchSiteOutcome {
    /// Call site was skipped before execution with an explicit reason.
    Skipped {
        /// Reason the site was not executed.
        reason: String,
    },
    /// Call site had no resolvable machine body at the target address.
    UnmodeledTarget {
        /// Unresolved target entry.
        target: Address,
        /// Call-site PC.
        call_pc: Pc,
    },
    /// Call site executed in the sandbox and produced an owned [`EvalResult`].
    Evaluated(Box<EvalResult>),
}

/// One row emitted by [`evaluate_call_sites`].
#[derive(Clone, Debug)]
pub struct BatchSiteResult {
    /// Input call site metadata.
    pub site: BatchCallSite,
    /// Execution or skip outcome.
    pub outcome: BatchSiteOutcome,
}

/// Summary report returned by [`evaluate_call_sites`].
#[derive(Clone, Debug)]
pub struct BatchReport {
    /// Per-site outcomes in deterministic `(caller, call_pc)` order.
    pub rows: Vec<BatchSiteResult>,
    /// Number of call sites that returned normally.
    pub returned: usize,
    /// Number of call sites skipped prior to execution.
    pub skipped: usize,
    /// Number of executed call sites that did not return normally.
    pub failed: usize,
    /// Number of sites omitted due to `max_sites`.
    pub omitted: usize,
    /// Total IR steps executed across the batch.
    pub steps: usize,
    /// Total functions lifted across runtime and caller analysis caches.
    pub lifted_functions: usize,
    /// Source used to determine required target input registers.
    pub required_inputs_source: Option<&'static str>,
}

/// Static caller facts used to re-verify constant and frame-offset call arguments.
pub struct CallerFacts {
    entry: Address,
    body: ResolvedFunction,
    sites: BTreeMap<Pc, Option<BlockId>>,
    writes: BTreeMap<Address, Option<BTreeSet<RegId>>>,
    values: ir_analysis::value::ValueAnalysis,
    frame: ir_analysis::frame::Frame,
}

impl CallerFacts {
    /// Analyze one closed native caller body using `resolver`.
    pub fn new(
        resolver: &mut Resolver<'_, '_, '_>,
        entry: Address,
    ) -> std::result::Result<Self, String> {
        Self::analyze(resolver, entry)?.ok_or_else(|| "no closed native caller body".into())
    }

    fn analyze(
        resolver: &mut Resolver<'_, '_, '_>,
        entry: Address,
    ) -> std::result::Result<Option<Self>, String> {
        let Some(body) = resolver.analysis_body(entry)? else {
            return Ok(None);
        };
        let mut sites = BTreeMap::new();
        for (n, block) in body.function.blocks.iter().enumerate() {
            if !matches!(block.term, Term::Call { .. }) {
                continue;
            }
            let id = BlockId(n as u32);
            if let Some(at) = body
                .provenance
                .get(&IrSite::Term(id))
                .and_then(|bundle| bundle.last())
            {
                sites
                    .entry(Pc::from(at.address))
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(id));
            }
        }
        let (values, frame) = caller_values(resolver.guest, entry, &body, |_| None)?;
        Ok(Some(Self {
            entry,
            body,
            sites,
            writes: BTreeMap::new(),
            values,
            frame,
        }))
    }

    /// Return the unique caller block ID for `call_pc`, if unambiguous.
    pub fn site(&self, call_pc: Pc) -> Option<BlockId> {
        self.sites.get(&call_pc).copied().flatten()
    }

    /// Verify that `site.caller` matches this analyzed caller and `site.call_pc`
    /// uniquely identifies a direct call to `target`.
    pub fn verify_call_site(
        &self,
        target: Address,
        site: &BatchCallSite,
    ) -> Option<BlockId> {
        use ir_analysis::extract::destination;
        if Address::from(site.caller) != self.entry {
            return None;
        }
        let block = self.site(site.call_pc)?;
        let term = &self.body.function.blocks.get(block.0 as usize)?.term;
        (destination(term) == Some(target)).then_some(block)
    }

    /// Re-verify arguments passed from `site` to `target`, proving leaf clobbers within `budget`.
    pub fn prove(
        &mut self,
        resolver: &mut Resolver<'_, '_, '_>,
        target: Address,
        site: &BatchCallSite,
        budget: &mut usize,
    ) -> std::result::Result<Option<(&Self, BlockId)>, String> {
        let Some(block) = self.verify_call_site(target, site) else {
            return Ok(None);
        };
        let missing: Vec<_> = site
            .args
            .iter()
            .filter_map(|arg| {
                let reg = RegId(arg.register);
                let verified = match arg.value {
                    CallArgValue::Const { v } => self.constant(block, reg) == Some(v),
                    CallArgValue::Frame { off } => {
                        self.frame_delta(resolver.guest.abi, block, reg, off)
                            .is_some()
                    }
                    CallArgValue::GlobalWord { .. } | CallArgValue::Param { .. } => true,
                };
                (!verified).then_some(reg)
            })
            .collect();
        if !missing.is_empty() {
            // A failed predecessor or rebuild must not mark new proofs as
            // already reflected in the cached values and frame.
            let mut staged = BTreeMap::new();
            for at in preceding_calls(&self.body.function, block, &missing) {
                if at == self.entry || self.writes.contains_key(&at) {
                    continue;
                }
                if !resolver.analysis.contains_key(&at) {
                    if *budget == 0
                        || resolver.lift_count() >= MAX_FUNCTIONS - RESERVED_EXECUTION_LIFTS
                    {
                        continue;
                    }
                    *budget -= 1;
                }
                staged.insert(at, concrete_leaf_writes(resolver, at)?);
            }
            if staged.values().any(Option::is_some) {
                (self.values, self.frame) = caller_values(resolver.guest, self.entry, &self.body, |at| {
                    staged.get(&at).or_else(|| self.writes.get(&at))?.as_ref()
                })?;
            }
            self.writes.extend(staged);
        }
        Ok(Some((self, block)))
    }

    /// Return the proven constant unsigned value of `reg` at `block`, if unique.
    pub fn constant(&self, block: BlockId, reg: RegId) -> Option<u64> {
        let (lo, hi) = self.values.register(block, reg)?.unsigned()?;
        (lo == hi).then_some(lo)
    }

    fn frame_delta(&self, abi: &Abi<'_>, block: BlockId, reg: RegId, off: i64) -> Option<usize> {
        let sp = self.frame.call_stack_pointer(block)?;
        let adjust = i64::from(abi.call_return_stack_adjust);
        if sp.wrapping_add(2 * adjust).rem_euclid(i64::from(abi.stack_alignment)) != 0
            || !self.frame.call_stack_arguments(block).contains(&(reg, off))
        {
            return None;
        }
        usize::try_from(off.checked_sub(sp)?.checked_sub(adjust)?).ok()
    }
}

/// Recover live-in ABI argument register IDs from a lifted function body.
pub fn lifted_input_registers(
    guest: &Guest<'_, '_>,
    entry: Address,
    body: &ResolvedFunction,
) -> std::result::Result<Vec<u16>, String> {
    let widths = token_widths(guest.abi, guest.lifter);
    let observation = status::replay(status::layout(guest.x86(), &widths));
    let analysis = ir_analysis::module::analyze_observed(
        &BTreeMap::from([(entry, (*body.function).clone())]),
        guest.abi,
        100_000,
        &BTreeMap::new(),
        Default::default(),
        &observation,
    )
    .map_err(|error| error.to_string())?;
    let signature = analysis
        .signatures
        .get(&entry)
        .ok_or("no lifted entry signature")?;
    Ok(signature
        .inputs
        .keys()
        .filter(|&&id| guest.abi.is_arg_register(id))
        .map(|id| id.0)
        .collect())
}

/// Evaluate a batch of indexed call sites targeting `target_entry`.
pub fn evaluate_call_sites(
    image: &AdmittedImage,
    target_entry: Address,
    indexed_inputs: Option<&[u16]>,
    mut sites: Vec<BatchCallSite>,
    opts: &BatchOptions,
) -> Result<BatchReport> {
    if !(1..=MAX_STEPS).contains(&opts.max_steps)
        || !(1..=MAX_TOTAL_STEPS).contains(&opts.max_total_steps)
        || !(1..=MAX_SITES).contains(&opts.max_sites)
    {
        return Err(SdkError::invalid_argument(
            "batch step or site limits are out of range",
        ));
    }
    let elf = cartridge_elf(image).map_err(SdkError::analysis)?;
    let guest = Guest::new(image, elf.as_ref()).map_err(SdkError::analysis)?;
    let mut cfg = guest
        .config(
            opts.max_steps,
            crate::eval::GuestMappings {
                assume_default_mxcsr: opts.assume_default_mxcsr,
                include_initial_data: opts.include_initial_data,
            },
        )
        .map_err(SdkError::invalid_argument)?;

    sites.sort_by_key(|s| (s.caller, s.call_pc));
    let omitted = sites.len().saturating_sub(opts.max_sites);

    let mut resolver = Resolver::new(&guest, &[]);
    let mut root: Option<Option<ResolvedFunction>> = None;
    let mut ensure_root = |r: &mut Resolver<'_, '_, '_>| -> Result<Option<ResolvedFunction>> {
        if let Some(cached) = &root {
            return Ok(cached.clone());
        }
        let resolved = r.resolve(target_entry).map_err(SdkError::analysis)?;
        root = Some(resolved.clone());
        Ok(resolved)
    };

    let lifted_inputs = if indexed_inputs.is_none() && !sites.is_empty() {
        ensure_root(&mut resolver)?
            .map(|body| lifted_input_registers(&guest, target_entry, &body))
    } else {
        None
    };
    let required_inputs_source = if indexed_inputs.is_some() {
        Some("indexed-summary")
    } else if lifted_inputs.is_some() {
        Some("lifted-register-live-ins")
    } else {
        None
    };
    let required: Option<std::result::Result<&[u16], &str>> = indexed_inputs
        .map(Ok)
        .or_else(|| lifted_inputs.as_ref().map(|r| r.as_deref().map_err(String::as_str)));

    let mut caller_layout: Option<(Pc, std::result::Result<Option<CallerFacts>, String>)> = None;
    let mut predecessor_budget = MAX_PREDECESSOR_LIFTS;
    let mut steps = 0usize;
    let mut returned = 0usize;
    let mut skipped = 0usize;
    let mut rows = Vec::with_capacity(sites.len().min(opts.max_sites));

    for site in sites.into_iter().take(opts.max_sites) {
        cfg.initial_regs
            .retain(|id, _| guest.lifter.register(*id).is_none());
        cfg.buffers.clear();
        cfg.buffer_aliases.clear();
        cfg.stack_buffer = None;
        cfg.max_steps = opts.max_steps.min(opts.max_total_steps - steps);
        let needs_caller_facts = cfg.max_steps != 0
            && site.args.iter().any(|arg| {
                matches!(arg.value, CallArgValue::Frame { .. } | CallArgValue::Const { .. })
            });
        let eligibility = if cfg.max_steps == 0 {
            Err("total step budget exhausted".to_owned())
        } else {
            if caller_layout.as_ref().is_none_or(|(caller, _)| *caller != site.caller) {
                let _ = ensure_root(&mut resolver)?;
                caller_layout = Some((
                    site.caller,
                    CallerFacts::analyze(&mut resolver, site.caller.into()),
                ));
            }
            let (_, caller) = caller_layout.as_mut().expect("initialized for this caller");
            let unverified = || "caller call site could not be verified against target entry".to_owned();
            let mut check_inputs = |proof| match required {
                Some(Ok(req)) => site_inputs(&guest, &mut cfg, req, &site, proof),
                Some(Err(error)) => Err(format!("cannot establish required arguments: {error}")),
                None => Ok(()),
            };
            match caller {
                Err(error) => Err(error.clone()),
                // No closed body: retain the specific reason a frame/constant cannot be verified.
                Ok(None) if needs_caller_facts => check_inputs(None).and_then(|()| Err(unverified())),
                Ok(None) => Err(unverified()),
                Ok(Some(facts)) => match facts.prove(&mut resolver, target_entry, &site, &mut predecessor_budget) {
                    Err(error) => Err(error),
                    Ok(None) => Err(unverified()),
                    Ok(Some(pair)) => check_inputs(Some(pair)),
                },
            }
        };
        let outcome = if let Err(reason) = eligibility {
            skipped += 1;
            BatchSiteOutcome::Skipped { reason }
        } else if let Some(body) = ensure_root(&mut resolver)? {
            let run = sandbox::evaluate(
                &body.function,
                &body.provenance,
                target_entry,
                &cfg,
                &mut resolver,
            )
            .map_err(SdkError::analysis)?;
            steps += run.steps;
            returned += usize::from(run.verdict == Verdict::Returned);
            let eval_res = project_sandbox_result(
                &run,
                &cfg,
                ProjectContext {
                    image: Some(image),
                    abi: guest.abi.name,
                    entry: Some(target_entry),
                    inspections: &[],
                    include_initial_data: opts.include_initial_data,
                    include_memory: opts.include_memory_snapshot,
                    captured: false,
                    inline_ir: false,
                    smt_concretization: None,
                    supplied_memory: Vec::new(),
                },
            );
            BatchSiteOutcome::Evaluated(Box::new(eval_res))
        } else {
            BatchSiteOutcome::UnmodeledTarget {
                target: target_entry,
                call_pc: site.call_pc,
            }
        };
        rows.push(BatchSiteResult { site, outcome });
    }

    let failed = rows.len() - returned - skipped;
    Ok(BatchReport {
        rows,
        returned,
        skipped,
        failed,
        omitted,
        steps,
        lifted_functions: resolver.lift_count(),
        required_inputs_source,
    })
}

fn caller_values<'a>(
    guest: &Guest<'_, '_>,
    entry: Address,
    body: &ResolvedFunction,
    writes: impl Fn(Address) -> Option<&'a BTreeSet<RegId>>,
) -> std::result::Result<(ir_analysis::value::ValueAnalysis, ir_analysis::frame::Frame), String> {
    let keeps = |term: &Term, reg| {
        ir_analysis::extract::destination(term)
            .and_then(&writes)
            .is_some_and(|writes| !writes.contains(&reg))
    };
    let readonly = concrete_readonly(guest.image);
    let image = ir_passes::ReadOnlyImage::new(&readonly)?;
    let values = ir_analysis::value::analyze_call_registers(&body.function, &image, &|term, reg| {
        reg != guest.abi.stack_pointer && (guest.abi.callee_saved.contains(&reg) || keeps(term, reg))
    })?;
    let frame = ir_analysis::frame::recover_call_frame(&body.function, guest.abi, entry.context, &keeps)?;
    Ok((values, frame))
}

fn preceding_calls(f: &Function, site: BlockId, registers: &[RegId]) -> BTreeSet<Address> {
    let blocks = &f.blocks;
    let mut predecessors = vec![Vec::new(); blocks.len()];
    for (i, body) in blocks.iter().enumerate() {
        for edge in body.term.edges() {
            predecessors[edge.block.0 as usize].push(i);
        }
    }
    let definitions: BTreeMap<_, _> = blocks
        .iter()
        .enumerate()
        .flat_map(|(i, block)| {
            block.insts.iter().enumerate().flat_map(move |(j, inst)| {
                inst.results
                    .iter()
                    .map(move |binding| (binding.id, (i, j, &inst.op, inst.args.as_slice())))
            })
        })
        .collect();
    let before = |mut i: usize, mut reg| {
        let mut end = blocks[i].insts.len();
        loop {
            let Some(write) = blocks[i].insts[..end]
                .iter()
                .rfind(|inst| matches!(inst.op, Op::WriteReg(dst, _) if dst == reg))
            else {
                return Some((i, reg));
            };
            let [source] = write.args.as_slice() else {
                return None;
            };
            let mut source = source;
            loop {
                let Operand::Value(id) = source else {
                    return None;
                };
                let &(block, index, op, args) = definitions.get(id)?;
                match (op, args) {
                    (Op::ReadReg(src, _), _) => {
                        i = block;
                        end = index;
                        reg = *src;
                        break;
                    }
                    (
                        Op::Extract { lo: 0, .. } | Op::ZExt(_) | Op::Trunc(_) | Op::SExt(_),
                        [value],
                    ) => source = value,
                    _ => return None,
                }
            }
        }
    };
    let mut calls = BTreeSet::new();
    let mut pending: Vec<_> = registers.iter().map(|&reg| (site.0 as usize, reg)).collect();
    let mut forward = BTreeMap::<_, Vec<_>>::new();
    let mut visited = BTreeSet::new();
    let mut definitions = Vec::new();
    while let Some(state @ (i, reg)) = pending.pop() {
        if !visited.insert(state) {
            continue;
        }
        if let Some((i, reg)) = before(i, reg) {
            if i == 0 {
                definitions.push(state);
            }
            for &pred in &predecessors[i] {
                let prior = (pred, reg);
                forward.entry(prior).or_default().push(state);
                pending.push(prior);
            }
        } else {
            definitions.push(state);
        }
    }
    while let Some(state @ (i, _)) = definitions.pop() {
        if let Some(next) = forward.remove(&state) {
            calls.extend(ir_analysis::extract::destination(&blocks[i].term));
            definitions.extend(next);
        }
    }
    calls
}

fn concrete_leaf_writes(
    resolver: &mut Resolver<'_, '_, '_>,
    entry: Address,
) -> std::result::Result<Option<BTreeSet<RegId>>, String> {
    let Some(body) = resolver.analysis_body(entry)? else {
        return Ok(None);
    };
    let mut writes = BTreeSet::new();
    for block in &body.function.blocks {
        if matches!(block.term, Term::Call { .. }) {
            return Ok(None);
        }
        for inst in &block.insts {
            if let Op::WriteReg(reg, _) = inst.op {
                writes.insert(reg);
            } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber
                && !(matches!(inst.op, Op::Trap(_)) && matches!(block.term, Term::TrapExit(_)))
            {
                return Ok(None);
            }
        }
    }
    Ok(Some(writes))
}

/// Re-verify and install indexed call-site arguments into `cfg`.
pub fn site_inputs(
    guest: &Guest<'_, '_>,
    cfg: &mut SandboxConfig,
    required: &[u16],
    site: &BatchCallSite,
    proof: Option<(&CallerFacts, BlockId)>,
) -> std::result::Result<(), String> {
    for id in required
        .iter()
        .copied()
        .map(RegId)
        .filter(|&id| guest.abi.is_arg_register(id))
    {
        if !site.args.iter().any(|arg| arg.register == id.0) {
            return Err(format!(
                "missing indexed value for required argument {}",
                guest.reg_name(id)?
            ));
        }
    }
    let mut frames = Vec::new();
    for arg in &site.args {
        let reg = guest
            .lifter
            .register(RegId(arg.register))
            .filter(|reg| guest.abi.is_arg_register(reg.id))
            .ok_or("indexed argument is not an ABI register")?;
        match arg.value {
            CallArgValue::Const { v } => {
                let synthetic = match guest.image.bytes() {
                    ImageBytes::Elf(image) => image.synthetic_import(v),
                    ImageBytes::Pe(image) => image.synthetic_import(v),
                    ImageBytes::Gba { .. } | ImageBytes::N64(_) => false,
                };
                if synthetic {
                    return Err(format!(
                        "indexed argument {} is a synthetic import address",
                        reg.name
                    ));
                }
                if proof.and_then(|(caller, block)| caller.constant(block, reg.id)) != Some(v) {
                    return Err(format!(
                        "indexed constant argument {} is not verified by the concrete caller",
                        reg.name
                    ));
                }
                if v.checked_shr(u32::from(reg.width.bits()))
                    .is_some_and(|high| high != 0)
                {
                    return Err(format!(
                        "value {v:#x} does not fit {} ({})",
                        reg.name, reg.width
                    ));
                }
                cfg.initial_regs
                    .insert(reg.id, ir_core::ast::Bits::from_u64(reg.width, v));
            }
            CallArgValue::Frame { off } if guest.abi.args.contains(&reg.id) => {
                let delta = proof
                    .and_then(|(caller, block)| caller.frame_delta(guest.abi, block, reg.id, off))
                    .ok_or_else(|| {
                        format!(
                            "no exact callee-SP-relative placement for caller-frame argument {}",
                            reg.name
                        )
                    })?;
                frames.push((delta, reg));
            }
            value @ (CallArgValue::Frame { .. }
            | CallArgValue::GlobalWord { .. }
            | CallArgValue::Param { .. }) => {
                if required.contains(&reg.id.0) {
                    return Err(format!("unresolved indexed argument {}: {value:?}", reg.name));
                }
            }
        }
    }
    if let Some(end) = frames.iter().map(|&(delta, _)| delta).max() {
        let size = end
            .checked_add(FRAME_BUFFER)
            .filter(|&size| size <= MAX_BUFFER)
            .ok_or("caller-frame argument span exceeds the shared stack buffer cap")?;
        cfg.stack_buffer = Some(FRAME_BACKING);
        cfg.buffers.push((
            FRAME_BACKING,
            ScratchBufferSpec {
                name: FRAME_BACKING_NAME.into(),
                initial_bytes: Vec::new(),
                size: size.max(usize::from(cfg.stack_home_size)),
                uninitialized: true,
            },
        ));
        for (delta, alias) in frames {
            cfg.buffer_aliases.push((
                alias.id,
                ScratchBufferAlias {
                    name: format!("frame_arg_{}", alias.name.trim_start_matches('$')),
                    buffer_reg: FRAME_BACKING,
                    offset: delta,
                },
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn failed_later_predecessor_does_not_hide_an_earlier_proof_on_retry() -> std::result::Result<(), String> {
        let mut bytes = crate::eval::test_elf::image();
        // mov edi,42; call leaf; call invalid; call target; ret
        bytes[0x1000..0x1015].copy_from_slice(&[
            0xbf, 42, 0, 0, 0, 0xe8, 0x16, 0, 0, 0, 0xe8, 0x21, 0, 0, 0,
            0xe8, 0x2c, 0, 0, 0, 0xc3,
        ]);
        bytes[0x1020] = 0xc3;
        bytes[0x1030] = 0x06; // push es: invalid in long mode
        let image = ir_image::admit(ir_image::ImageSource::Elf(&bytes), Default::default(),
            ir_image::AdmissionPolicy::AllowRawCartridge).map_err(|e| e.to_string())?;
        let guest = Guest::new(&image, None)?;
        let mut resolver = Resolver::new(&guest, &[]);
        let at = |offset: u64| Address { context: arch_common::registers::x86::LONG, pc: 0x401000 + offset };
        let mut caller = CallerFacts::new(&mut resolver, at(0))?;
        let site = |offset| BatchCallSite {
            caller: at(0).into(),
            caller_name: String::new(),
            call_pc: at(offset).into(),
            args: vec![CallSiteArg { register: 7, value: CallArgValue::Const { v: 42 } }],
            call_args_truncated: false,
            caller_provenance: EvidenceProvenance {
                declared: false, proved_receipt: false, linked_library: false,
            },
        };
        let mut budget = 2;
        assert!(matches!(caller.prove(&mut resolver, at(0x40), &site(15), &mut budget),
            Err(why) if why.contains("DecodeFailed")));
        assert_eq!(budget, 0);
        // Reuse the resolver's cached leaf with no fresh lifts. Only the
        // earlier call site is queried, so the failing callee is not needed.
        let (facts, block) = caller.prove(&mut resolver, at(0x30), &site(10), &mut budget)?
            .expect("second call");
        assert_eq!(facts.constant(block, RegId(7)), Some(42));
        Ok(())
    }

    #[test]
    fn invalid_gba_coordinates_are_errors_not_cached_misses_or_generic_skips() {
        let image = ir_image::admit(
            ir_image::ImageSource::Gba { rom: &[0; 4], symbols: None },
            Default::default(),
            ir_image::AdmissionPolicy::AllowRawCartridge,
        ).expect("admit GBA");
        let guest = Guest::new(&image, None).expect("guest");
        let mut resolver = Resolver::new(&guest, &[]);
        let absent = Address { context: arch_common::registers::gba::ARM, pc: gba_image::ROM + 8 };
        assert!(guest.decode_machine(absent, absent).expect("unmapped").is_none());
        assert!(resolver.analysis_body(absent).expect("unmapped").is_none());
        let invalid = Address { context: ir_core::ast::ContextId(7), ..absent };
        for at in [invalid, Address { pc: absent.pc + 2, ..absent }] {
            let error = image.target().pc(at.context, at.pc).expect_err("invalid PC").to_string();
            assert!(matches!(guest.decode_machine(at, at), Err(why) if why == error));
            for _ in 0..2 {
                assert!(matches!(resolver.analysis_body(at), Err(why) if why.contains(&error)));
            }
        }
        let site = BatchCallSite {
            caller: invalid.into(),
            caller_name: "invalid".into(),
            call_pc: invalid.into(),
            args: Vec::new(),
            call_args_truncated: false,
            caller_provenance: EvidenceProvenance {
                declared: false, proved_receipt: false, linked_library: false,
            },
        };
        let report = evaluate_call_sites(&image, absent, Some(&[]), vec![site], &BatchOptions::default())
            .expect("batch");
        assert!(matches!(
            &report.rows[0].outcome,
            BatchSiteOutcome::Skipped { reason } if reason.contains("context 7")
        ));
    }

    #[test]
    fn verify_call_site_rejects_mismatched_caller_entry() {
        let mut rom = vec![0u8; (gba_image::FOLDABLE_START - gba_image::ROM) as usize + 0x20];
        let base = (gba_image::FOLDABLE_START - gba_image::ROM) as usize;
        // push {r4, lr}; ldr r0, [pc, #12]; bl +6; pop {r1, r2}; bx r2; nop; bx lr
        let code: &[u16] = &[0xb510, 0x4803, 0xf000, 0xf803, 0xbc06, 0x4710, 0x46c0, 0x4770];
        for (i, word) in code.iter().enumerate() {
            rom[base + i * 2..base + i * 2 + 2].copy_from_slice(&word.to_le_bytes());
        }
        let image = ir_image::admit(
            ir_image::ImageSource::Gba {
                rom: &rom,
                symbols: None,
            },
            ir_image::PlacementRequest::default(),
            ir_image::AdmissionPolicy::AllowRawCartridge,
        )
        .expect("admit gba");
        let guest = Guest::new(&image, None).expect("guest");
        let mut resolver = Resolver::new(&guest, &[]);
        let entry = Address {
            context: arch_common::registers::gba::THUMB,
            pc: gba_image::FOLDABLE_START,
        };
        let target = Address {
            context: arch_common::registers::gba::THUMB,
            pc: gba_image::FOLDABLE_START + 14,
        };
        let facts = CallerFacts::new(&mut resolver, entry).expect("caller facts");
        let call_pc = Pc::from(Address {
            pc: entry.pc + 6,
            ..entry
        });
        let valid_site = BatchCallSite {
            caller: Pc::from(entry),
            caller_name: "caller".to_owned(),
            call_pc,
            args: Vec::new(),
            call_args_truncated: false,
            caller_provenance: EvidenceProvenance {
                declared: false,
                proved_receipt: false,
                linked_library: false,
            },
        };
        assert!(facts.verify_call_site(target, &valid_site).is_some());

        let mut wrong_caller = valid_site;
        wrong_caller.caller = Pc::from(Address {
            pc: entry.pc + 0x100,
            ..entry
        });
        assert_eq!(facts.verify_call_site(target, &wrong_caller), None);
    }
}
