use super::*;

/// Inlined callees have at most this many blocks and no cycle.
const INLINE_MAX_BLOCKS: usize = 64;
/// Inlining stops growing the function past these totals.
const INLINE_MAX_TOTAL_BLOCKS: usize = 512;
const INLINE_MAX_TOTAL_INSTS: usize = 8192;

/// The block and instruction counts of `caller` after `inline_call` (with a jump
/// return) inlines `callee` at one call, at most: each callee machine return also adds
/// a fallback block and three guard instructions.
pub(super) fn inlined_size(caller: &Function, callee: &Function) -> (usize, usize) {
    let insts = |f: &Function| f.blocks.iter().map(|b| b.insts.len()).sum::<usize>();
    let returns = callee.blocks.iter().filter(|b| matches!(b.term, Term::IndirectJump { .. })).count();
    (caller.blocks.len() + callee.blocks.len() + returns, insts(caller) + insts(callee) + 3 * returns)
}

pub(super) fn discovery_limits(bounded: bool) -> discover::Limits {
    let mut limits = discover::Limits { max_functions: 1, ..discover::Limits::default() };
    if bounded {
        limits.max_blocks_per_function = INLINE_MAX_TOTAL_BLOCKS;
        limits.max_indirect_targets = 32;
    }
    limits
}

struct DiscoveryBudget<'a> {
    lifts_left: usize,
    projections_left: usize,
    resolver: PathSatResolver<'a>,
}

impl<'a> DiscoveryBudget<'a> {
    fn new((limits, budget): (Limits, &'a SolverBudget), bounded: bool) -> Self {
        let projections_left = 8;
        // Keep the per-site discovery cap, but let small budgets spend at least
        // one call on discovery. The request-wide allowance still takes priority.
        let resolver = PathSatResolver::new(Limits {
            max_calls: limits.max_calls.div_ceil(projections_left),
            max_ticks: limits.max_ticks.div_ceil(projections_left as u64),
            ..limits
        })
        .with_solver_budget(budget);
        Self { lifts_left: if bounded { 16 } else { usize::MAX }, projections_left, resolver }
    }
}

impl discover::IndirectResolver for DiscoveryBudget<'_> {
    fn resolve(&mut self, request: discover::IndirectRequest<'_>) -> Result<discover::IndirectTargets, String> {
        if self.projections_left == 0 {
            return Ok(discover::IndirectTargets {
                stopped: Some(discover::ResolverStop::BudgetExhausted),
                ..Default::default()
            });
        }
        self.projections_left -= 1;
        discover::IndirectResolver::resolve(&mut self.resolver, request)
    }

    fn proof_kind(&self) -> discover::ResolverProofKind {
        discover::IndirectResolver::proof_kind(&self.resolver)
    }
}

/// Discover the function at `entry` alone, with its provenance. Receipt checks
/// also keep the caller's register writes visible at intermediate terminators.
fn discover_one<'m, 'a, 'i>(
    code: &'m ExecutableMap<'i>,
    entry: Address,
    readonly: &'a ReadOnlyImage<'i>,
    (observe_terminators, phase): (bool, bool),
    budget: Option<&mut DiscoveryBudget<'_>>,
    bounded: bool,
) -> Result<(CheckDiscovery<'m, 'a, 'i>, Function, Provenance), String> {
    let limits = discovery_limits(bounded);
    let mut default = PathSatResolver::default();
    let resolver: &mut dyn discover::IndirectResolver = if let Some(budget) = budget {
        if budget.lifts_left == 0 {
            return Err("callees kept: discovery budget".into());
        }
        budget.lifts_left -= 1;
        budget
    } else {
        &mut default
    };
    let discovered = if phase {
        CheckDiscovery::new_phase(entry, &AAPCS, readonly, code, limits, &Gba, Some(resolver))?
    } else {
        CheckDiscovery::new(entry, &AAPCS, readonly, code, limits, &Gba, Some(resolver), observe_terminators)?
    };
    let function = discovered.discovery().functions.get(&entry).ok_or("discovery did not lift the function")?.clone();
    let provenance = discovered.discovery().provenance.get(&entry).cloned().unwrap_or_default();
    Ok((discovered, function, provenance))
}

/// For each direct call: block, callee, return PC and first instruction PC.
fn direct_calls(f: &Function, provenance: &Provenance) -> Vec<(BlockId, Address, Address, Address)> {
    let mut calls = Vec::new();
    for (index, block) in f.blocks.iter().enumerate() {
        let Term::Call { context: Operand::Imm(context), target: Operand::Imm(target), .. } = &block.term else {
            continue;
        };
        let Ok(context) = u32::try_from(context.low_u64()) else { continue };
        let at = BlockId(index as u32);
        let Some(bundle) = provenance.get(&Site::Term(at)) else { continue };
        let (Some(first), Some(call)) = (bundle.first(), bundle.last()) else { continue };
        let Some(pc) = call.address.pc.checked_add(call.bytes.len() as u64) else { continue };
        let callee = Address { context: ContextId(context), pc: target.low_u64() };
        calls.push((at, callee, Address { context: call.address.context, pc }, first.address));
    }
    calls
}

/// The canonical discovery L1 of `symbol`, with direct calls to small acyclic callees
/// (and theirs) inlined `inline_depth` levels deep, or with `summaries` substituted at
/// direct calls.
pub(crate) fn lift<'a, 'i>(
    cartridge: &ExecutableRom<'_, 'i>,
    selector: ElfRoot<'_>,
    memory: Memory<'a, 'i>,
    inline_depth: usize,
    summaries: Option<&BoundSummaries>,
    trampolines: bool,
) -> Result<Subject<'a, 'i>, String> {
    let validated =
        summaries.map(|bound| ValidatedSummaries::new(bound, memory.readonly, cartridge.image_bytes())).transpose()?;
    lift_with_receipts(
        cartridge,
        selector,
        memory,
        inline_depth,
        validated.as_ref(),
        trampolines,
        LiftMode { receipts: ReceiptUse::AbiComposition, solver: None, bounded: false, phase: false },
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ReceiptUse {
    AbiComposition,
    Check,
    Project,
}

pub(super) struct LiftMode<'a> {
    pub(super) receipts: ReceiptUse,
    pub(super) solver: Option<(Limits, &'a SolverBudget)>,
    pub(super) bounded: bool,
    pub(super) phase: bool,
}

pub(super) fn lift_with_receipts<'a, 'i>(
    cartridge: &ExecutableRom<'_, 'i>,
    selector: ElfRoot<'_>,
    memory: Memory<'a, 'i>,
    inline_depth: usize,
    validated: Option<&ValidatedSummaries<'_, 'i>>,
    trampolines: bool,
    mode: LiftMode<'_>,
) -> Result<Subject<'a, 'i>, String> {
    let Memory { readonly, private_stack, ordinary_ram } = memory;
    let summaries = validated.map(ValidatedSummaries::bound);
    let receipt_use = mode.receipts;
    let mut budget = mode.solver.map(|solver| DiscoveryBudget::new(solver, mode.bounded));
    let catalog = cartridge.function_catalog();
    let code = crate::inspect::cartridge_map(cartridge, &catalog, true)?;
    let mut discover =
        |at, observe| discover_one(&code, at, readonly, (observe, mode.phase), budget.as_mut(), mode.bounded);
    let selection = match selector {
        ElfRoot::Symbol(name) => cartridge.select(&[name.to_owned()], &[], None)?,
        ElfRoot::Entry(site) => {
            let selector = site.selector();
            cartridge.select(&[], &[selector.pc], selector.context.map(ContextId))?
        }
    };
    let &[root] = selection.roots.as_slice() else {
        return Err("select one executable entry".into());
    };
    let symbol = selection.names.get(&root).map_or("entry", String::as_str);
    let observe_terminators = summaries.is_some() && receipt_use != ReceiptUse::AbiComposition;
    let (discovered, mut function, mut provenance) = discover(root, observe_terminators)?;
    let expanded = expand_calls(&mut function, &mut provenance, &selection.names, inline_depth, |callee| {
        discover(callee, false).ok().map(|(_, f, p)| (f, p))
    })?;
    let InlineExpansion { callees, names: inlined, retained: over_budget } = expanded;
    let mode = if root.context == THUMB { "thumb" } else { "arm" };
    let label = if let Some(bound) = summaries {
        format!(
            "{symbol} @ {:#010x} ({mode}; from canonical discovery L1, {} bound callee summaries)",
            root.pc,
            bound.len()
        )
    } else if inline_depth == 0 {
        format!("{symbol} @ {:#010x} ({mode}; canonical discovery L1, callees not inlined)", root.pc)
    } else {
        let names = if inlined.is_empty() { "none".to_owned() } else { inlined.join(", ") };
        format!(
            "{symbol} @ {:#010x} ({mode}; canonical discovery L1, inline depth {inline_depth}; inlined: {names})",
            root.pc
        )
    };
    let projection = if let Some(validated) = validated {
        project_receipts(&discovered, root, &provenance, memory, validated, receipt_use, &catalog)?
    } else {
        let (prepared, source) = if private_stack && inlined.is_empty() {
            let contract = CheckContract { frame: FrameContract::AbiPrivateLocals, ordinary_ram, registers: &[] };
            let (proof, source, _) = discovered.proof_function(root, 100_000, None, contract)?;
            (proof, source)
        } else {
            let prepared =
                PreparedFunction::new(Cow::Owned(function), readonly, private_stack.then_some(&AAPCS), ordinary_ram)?;
            (prepared, provenance)
        };
        ReceiptProjection {
            prepared,
            source,
            summarized: Vec::new(),
            retained: over_budget,
            windows: Vec::new(),
            guarded_calls: None,
        }
    };
    let ReceiptProjection { prepared, source, summarized, retained, windows, guarded_calls } = projection;
    let recognized = if trampolines {
        recognize_trampolines(prepared.function(), &selection.names, &callees, |callee| {
            discover(callee, false).ok().map(|(_, body, _)| body)
        })
    } else {
        BTreeMap::new()
    };
    let receipts = receipt_identities(summaries, &summarized, guarded_calls.as_ref(), prepared.function());
    Ok(Subject {
        entry: Some(root),
        image_sha1: None,
        admission: None,
        placement: ir_index::ImagePlacement::Cartridge { load_base: gba_image::ROM },
        boot_mapping: None,
        label,
        prepared,
        names: None,
        provenance: source,
        inlined,
        summarized,
        retained,
        windows,
        reentry_call: discovered.discovery().reentry_call(root),
        redirected_calls: Vec::new(),
        trampolines: recognized,
        guarded_calls,
        receipts,
    })
}

type Callees = BTreeMap<Address, Option<(Function, Provenance)>>;

struct InlineExpansion {
    callees: Callees,
    names: Vec<String>,
    retained: Vec<KeptCall>,
}

fn expand_calls(
    function: &mut Function,
    provenance: &mut Provenance,
    names: &BTreeMap<Address, String>,
    inline_depth: usize,
    mut discover: impl FnMut(Address) -> Option<(Function, Provenance)>,
) -> Result<InlineExpansion, String> {
    let mut pending = VecDeque::new();
    if inline_depth != 0 {
        pending.extend(
            direct_calls(function, provenance).into_iter().map(|(at, callee, back, pc)| (at, callee, back, pc, 1)),
        );
    }
    let mut callees: BTreeMap<Address, Option<(Function, Provenance)>> = BTreeMap::new();
    let mut inlined = Vec::new();
    let mut over_budget = Vec::new();
    while let Some((at, callee, back, pc, level)) = pending.pop_front() {
        if level > inline_depth {
            continue;
        }
        let body = callees.entry(callee).or_insert_with(|| {
            discover(callee).filter(|(f, _)| {
                f.blocks.len() <= INLINE_MAX_BLOCKS
                    && is_acyclic(f)
                    && !f.blocks.iter().any(|b| matches!(b.term, Term::Return(_)))
            })
        });
        let Some((body, body_provenance)) = body else { continue };
        let name = names.get(&callee).cloned().unwrap_or_else(|| format!("{:#010x}", callee.pc));
        // The expansion budget is checked before `inline_call` copies the caller.
        let (blocks, ops) = inlined_size(function, body);
        if blocks > INLINE_MAX_TOTAL_BLOCKS || ops > INLINE_MAX_TOTAL_INSTS {
            over_budget.push(KeptCall {
                name,
                entry: Some(callee.into()),
                pc: Some(pc.into()),
                reason: format!("expansion budget (inlining would reach {blocks} blocks, {ops} instructions)"),
            });
            continue;
        }
        let next = inline_call(function, at, body, CalleeReturn::Jump(back))?;
        fn move_site(site: Site, remap: impl FnOnce(BlockId) -> Option<BlockId>) -> Option<Site> {
            Some(match site {
                Site::Inst(at, i) => Site::Inst(remap(at)?, i),
                Site::Term(at) => Site::Term(remap(at)?),
            })
        }
        *provenance = std::mem::take(provenance)
            .into_iter()
            .filter_map(|(site, bundle)| Some((move_site(site, |at| next.caller[at.0 as usize])?, bundle)))
            .chain(body_provenance.iter().filter_map(|(&site, bundle)| {
                Some((move_site(site, |at| Some(next.callee[at.0 as usize]))?, bundle.clone()))
            }))
            .collect();
        *function = next.function;
        inlined.push(name);
        // Earlier call sites move with their blocks (or vanish when only this callee's
        // return reached them).
        pending = pending
            .into_iter()
            .filter_map(|(site, inner, back, pc, depth)| Some((next.caller[site.0 as usize]?, inner, back, pc, depth)))
            .collect();
        for (site, inner, back, pc) in direct_calls(body, body_provenance) {
            pending.push_back((next.callee[site.0 as usize], inner, back, pc, level + 1));
        }
    }
    Ok(InlineExpansion { callees, names: inlined, retained: over_budget })
}

struct ReceiptProjection<'a, 'i> {
    prepared: PreparedFunction<'a, 'i>,
    source: Provenance,
    summarized: Vec<SummaryCall>,
    retained: Vec<KeptCall>,
    windows: Vec<Range<i64>>,
    guarded_calls: Option<GuardedCalls>,
}

fn project_receipts<'a, 'i>(
    discovered: &CheckDiscovery<'_, 'a, 'i>,
    root: Address,
    provenance: &Provenance,
    memory: Memory<'a, 'i>,
    validated: &ValidatedSummaries<'_, 'i>,
    receipt_use: ReceiptUse,
    catalog: &BTreeMap<Address, (String, u64)>,
) -> Result<ReceiptProjection<'a, 'i>, String> {
    let Memory { private_stack, ordinary_ram, .. } = memory;
    let bound = validated.bound();
    let frame = if private_stack { FrameContract::AbiPrivateLocals } else { FrameContract::StrictFlatMemory };
    // GBA's physical register identifiers are dense. Verify composition
    // separately enforces an ABI-only observation contract.
    let registers: Vec<_> = if receipt_use == ReceiptUse::AbiComposition {
        Vec::new()
    } else {
        (0..).map_while(|id| Gba.register(RegId(id))).collect()
    };
    let contract = CheckContract { frame, ordinary_ram, registers: &registers };
    let (proof, source, log) = discovered.proof_function(root, 100_000, Some(validated), contract)?;
    let log = log.ok_or("summary projection kept no log")?;
    let applied: Vec<Application> = log.applied.into_iter().map(|(_, application)| application).collect();
    let kept = log.retained.into_iter().map(|(_, call)| call);
    let windows = if private_stack {
        // An erased call may write its private window below the caller's SP at the
        // call: no slot there may become private once the call is gone.
        let before = discovered.discovery().functions.get(&root).ok_or("the canonical function is missing")?;
        let erased = erased_windows(before, provenance, &applied, bound)?;
        let hidden = hidden_slots(proof.frame().ok_or("no private stack frame was proved for the function")?, &erased);
        if !hidden.is_empty() {
            return Err(format!(
                "callee summaries would make stack bytes at entry-SP offsets {hidden:?} private although an erased call may \
                 write them (they lie in its window below SP at the call); rerun without --callee-summary"
            ));
        }
        erased
    } else {
        Vec::new()
    };
    let name = |at: Address| catalog.get(&at).map_or_else(|| format!("{:#010x}", at.pc), |(name, _)| name.clone());
    for application in &applied {
        // The receipt's proof returns through a same-mode BL link from outside the
        // callee body (see verify's parametricity check); nothing else is covered.
        let summary = bound.get(&application.callee).ok_or("an applied summary is not bound")?;
        let body = application.callee.pc..application.callee.pc.saturating_add(summary.record.body_len);
        if !application.pc.is_some_and(|pc| pc.context == application.callee.context && !body.contains(&pc.pc)) {
            return Err(format!(
                "the summary of {} would apply at a call that is not a same-mode call from outside its body, which an exact receipt does not cover",
                name(application.callee)
            ));
        }
    }
    let summarized = applied.iter().map(|a| summary_call(a, proof.function(), &source, &name(a.callee))).collect();
    let retained = kept
        .map(|call: RetainedCall| KeptCall {
            entry: call.callee.map(Into::into),
            pc: call.pc.map(Into::into),
            reason: call.reason,
            name: call.callee.map_or_else(|| "an indirect target".to_owned(), name),
        })
        .collect();
    let (prepared, guarded_calls) =
        if receipt_use == ReceiptUse::Project { GuardedCalls::from_receipts(proof, validated)? } else { (proof, None) };
    Ok(ReceiptProjection { prepared, source, summarized, retained, windows, guarded_calls })
}

// The final body may have new block IDs after inlining or receipt substitution.
// Recognize against canonical callee bodies, not against projected effects.
fn recognize_trampolines(
    function: &Function,
    names: &BTreeMap<Address, String>,
    callees: &Callees,
    mut discover: impl FnMut(Address) -> Option<Function>,
) -> BTreeMap<BlockId, (RegId, String)> {
    let mut trampoline_registers = BTreeMap::new();
    let mut recognized = BTreeMap::new();
    for (index, block) in function.blocks.iter().enumerate() {
        let Some(callee) = destination(&block.term) else { continue };
        let register = trampoline_registers.entry(callee).or_insert_with(|| {
            let recognize = |body: &Function| Trampoline::recognize(body, &AAPCS).map(|trampoline| trampoline.register);
            if let Some(Some((body, _))) = callees.get(&callee) {
                recognize(body)
            } else {
                discover(callee).and_then(|body| recognize(&body))
            }
        });
        if let Some(reg) = *register {
            let name = names.get(&callee).cloned().unwrap_or_else(|| format!("{:#010x}", callee.pc));
            recognized.insert(BlockId(index as u32), (reg, name));
        }
    }
    recognized
}

fn receipt_identities(
    summaries: Option<&BoundSummaries>,
    summarized: &[SummaryCall],
    guarded_calls: Option<&GuardedCalls>,
    function: &Function,
) -> Vec<ReceiptIdentity> {
    let Some(bound) = summaries else { return Vec::new() };
    let used: std::collections::BTreeSet<_> = summarized
        .iter()
        .map(|call| call.entry)
        .chain(
            guarded_calls
                .iter()
                .flat_map(|calls| calls.calls().keys())
                .filter_map(|site| destination(&function.blocks[site.0 as usize].term)),
        )
        .collect();
    used.into_iter()
        .filter_map(|entry| {
            let record = &bound.get(&entry)?.record;
            Some(ReceiptIdentity {
                entry: entry.into(),
                image_sha1: record.image_sha1.clone(),
                body_sha1: record.body_sha1.clone(),
                spec_sha1: record.spec_sha1.clone(),
                receipt_sha1: record.receipt_sha1.clone(),
                verification: record.verification.clone(),
            })
        })
        .collect()
}
