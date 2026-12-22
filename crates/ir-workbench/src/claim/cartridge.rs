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
    let returns = callee
        .blocks
        .iter()
        .filter(|b| matches!(b.term, Term::IndirectJump { .. }))
        .count();
    (
        caller.blocks.len() + callee.blocks.len() + returns,
        insts(caller) + insts(callee) + 3 * returns,
    )
}

pub(super) fn discovery_limits(bounded: bool) -> discover::Limits {
    let mut limits = discover::Limits {
        max_functions: 1,
        ..discover::Limits::default()
    };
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
        Self {
            lifts_left: if bounded { 16 } else { usize::MAX },
            projections_left,
            resolver,
        }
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
fn discover_one<'a, 'i>(
    code: &ExecutableMap<'i>,
    entry: Address,
    readonly: &'a ReadOnlyImage<'i>,
    observation: &ir_core::observation::ObservationContract,
    budget: Option<&mut DiscoveryBudget<'_>>,
    bounded: bool,
) -> Result<(CheckDiscovery<'a, 'i>, std::sync::Arc<ir_analysis::CanonicalBody>), String> {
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
    let discovered = CheckDiscovery::new(entry, &AAPCS, readonly, code, limits, &Gba, Some(resolver), observation)?;
    let body = discovered.discovery().bodies.get(&entry)
        .filter(|body| body.origin() == ir_analysis::BodyOrigin::Decoded)
        .ok_or("discovery did not lift the function")?.clone();
    Ok((discovered, body))
}

/// For each direct call: block, callee, return PC and first instruction PC.
fn direct_calls(f: &Function, provenance: &Provenance) -> Vec<(BlockId, Address, Address, Address)> {
    let mut calls = Vec::new();
    for (index, block) in f.blocks.iter().enumerate() {
        let Term::Call {
            context: Operand::Imm(context),
            target: Operand::Imm(target),
            ..
        } = &block.term
        else {
            continue;
        };
        let Ok(context) = u32::try_from(context.low_u64()) else {
            continue;
        };
        let at = BlockId(index as u32);
        let Some(bundle) = provenance.get(&Site::Term(at)) else {
            continue;
        };
        let (Some(first), Some(call)) = (bundle.first(), bundle.last()) else {
            continue;
        };
        let Some(pc) = call.address.pc.checked_add(call.bytes.len() as u64) else {
            continue;
        };
        let callee = Address {
            context: ContextId(context),
            pc: target.low_u64(),
        };
        calls.push((
            at,
            callee,
            Address {
                context: call.address.context,
                pc,
            },
            first.address,
        ));
    }
    calls
}

pub(super) fn lift_original<'i>(
    code: &ExecutableMap<'i>,
    names: &BTreeMap<Address, String>,
    request: &MachinePreparation<'i, '_>,
) -> Result<(SubjectData<'i>, ControlInventory), String> {
    let root = request.entry;
    let readonly = &request.memory.readonly;
    let (ordinary_ram, private_stack, inline_depth, trampolines) = (
        request.ordinary_ram,
        request.private_stack,
        request.inline_depth,
        request.trampolines,
    );
    let mut budget = request.solver.map(|solver| DiscoveryBudget::new(solver, true));
    let observation = request.observation();
    let mut discover = |at| discover_one(code, at, readonly, observation, budget.as_mut(), true);
    let symbol = names.get(&root).map_or("entry", String::as_str);
    let (discovered, canonical) = discover(root)?;
    let mut windows = discovered.discovery().admitted_windows(root).to_vec();
    let mut reentry = discovered.discovery().reentry_call(root);
    let mut expansion = (inline_depth != 0).then(|| (canonical.function().clone(), canonical.provenance().clone()));
    let expanded = if let Some((function, provenance)) = &mut expansion { expand_calls(
        function,
        provenance,
        names,
        inline_depth,
        |callee| {
            let (body, callee_body) = discover(callee).ok()?;
            Some((
                callee_body.function().clone(),
                callee_body.provenance().clone(),
                body.discovery().admitted_windows(callee).to_vec(),
                body.discovery().reentry_call(callee),
            ))
        },
        &mut windows,
        &mut reentry,
    )? } else { InlineExpansion { callees: Default::default(), names: Vec::new(), retained: Vec::new() } };
    let InlineExpansion {
        callees,
        names: inlined,
        retained: over_budget,
    } = expanded;
    let mode = if root.context == THUMB { "thumb" } else { "arm" };
    let label = if inline_depth == 0 {
        format!(
            "{symbol} @ {:#010x} ({mode}; canonical discovery L1, callees not inlined)",
            root.pc
        )
    } else {
        let names = if inlined.is_empty() {
            "none".to_owned()
        } else {
            inlined.join(", ")
        };
        format!(
            "{symbol} @ {:#010x} ({mode}; canonical discovery L1, inline depth {inline_depth}; inlined: {names})",
            root.pc
        )
    };
    let (prepared, source) = if private_stack && inlined.is_empty() {
        let contract = CheckContract {
            frame: FrameContract::AbiPrivateLocals,
            ordinary_ram,
            registers: request.observe != CommitPoint::Exit,
        };
        (discovered.proof_function(root, 100_000, contract)?, canonical.shared_provenance())
    } else if let Some((mut function, mut provenance)) = expansion && !inlined.is_empty() {
        // Safe with `private_stack` alone: `discharge_return_guards` only forwards
        // constant writes strictly inside the proved non-wrapping private frame
        // below SP (`[entry_sp - frame_bytes, entry_sp)`), clearing on traps/calls.
        if private_stack
            && let Ok(frame) = ir_analysis::frame::recover_with_contract(
                &function,
                &AAPCS,
                FrameContract::AbiPrivateLocals,
            )
        {
            let frame_bytes = frame
                .slots
                .keys()
                .filter(|&&(off, _)| off < 0)
                .map(|&(off, _)| off.unsigned_abs())
                .max()
                .unwrap_or(0)
                .min(4096);
            if frame_bytes > 0 {
                let (discharged, remap) =
                    ir_passes::inline::discharge_return_guards(&mut function, Some((AAPCS.stack_pointer, frame_bytes)))?;
                if discharged > 0 {
                    provenance = provenance.remap(|site| match site {
                        Site::Inst(at, i) => Some(Site::Inst(remap.get(at.0 as usize).copied().flatten()?, i)),
                        Site::Term(at) => Some(Site::Term(remap.get(at.0 as usize).copied().flatten()?)),
                    });
                }
            }
        }
        let prepared = PreparedFunction::new(
            Cow::Owned(function),
            readonly,
            private_stack.then_some(&AAPCS),
            ordinary_ram,
        )?;
        (prepared, std::sync::Arc::new(provenance))
    } else {
        let source = canonical.shared_provenance();
        (PreparedFunction::from_body(canonical, readonly, None, ordinary_ram)?, source)
    };
    let recognized = if trampolines {
        recognize_trampolines(prepared.function(), names, &callees, |callee| {
            discover(callee).ok().map(|(_, body)| body.function().clone())
        })
    } else {
        BTreeMap::new()
    };
    Ok((
        SubjectData {
            entry: Some(root),
            admission: None,
            placement: ir_index::ImagePlacement::Cartridge {
                load_base: gba_image::ROM,
            },
            boot_mapping: None,
            label,
            prepared,
            names: None,
            provenance: source,
            inlined,
            retained: over_budget,
            trampolines: recognized,
            calls: None,
        },
        ControlInventory::new(reentry, vec![], windows),
    ))
}

type InlineBody = (
    Function,
    Provenance,
    Vec<(Address, u64)>,
    Option<discover::DirectCallSite>,
);
type Callees = BTreeMap<Address, Option<InlineBody>>;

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
    mut discover: impl FnMut(Address) -> Option<InlineBody>,
    windows: &mut Vec<(Address, u64)>,
    reentry: &mut Option<discover::DirectCallSite>,
) -> Result<InlineExpansion, String> {
    let mut pending = VecDeque::new();
    if inline_depth != 0 {
        pending.extend(
            direct_calls(function, provenance)
                .into_iter()
                .map(|(at, callee, back, pc)| (at, callee, back, pc, 1)),
        );
    }
    let mut callees: Callees = BTreeMap::new();
    let mut inlined = Vec::new();
    let mut over_budget = Vec::new();
    while let Some((at, callee, back, pc, level)) = pending.pop_front() {
        if level > inline_depth {
            continue;
        }
        let body = callees.entry(callee).or_insert_with(|| {
            discover(callee).filter(|(f, ..)| {
                f.blocks.len() <= INLINE_MAX_BLOCKS
                    && is_acyclic(f)
                    && !f.blocks.iter().any(|b| matches!(b.term, Term::Return(_)))
            })
        });
        let Some((body, body_provenance, admitted, local_reentry)) = body else {
            continue;
        };
        let name = names
            .get(&callee)
            .cloned()
            .unwrap_or_else(|| format!("{:#010x}", callee.pc));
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
        *provenance = provenance.remap(|site| move_site(site, |at| next.caller[at.0 as usize]));
        provenance.merge(body_provenance.remap(|site| move_site(site, |at| Some(next.callee[at.0 as usize]))));
        windows.append(admitted);
        *reentry = reentry.or(*local_reentry);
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
    Ok(InlineExpansion {
        callees,
        names: inlined,
        retained: over_budget,
    })
}

// Inlining can change the caller block IDs.
fn recognize_trampolines(
    function: &Function,
    names: &BTreeMap<Address, String>,
    callees: &Callees,
    mut discover: impl FnMut(Address) -> Option<Function>,
) -> BTreeMap<BlockId, (RegId, String)> {
    let mut trampoline_registers = BTreeMap::new();
    let mut recognized = BTreeMap::new();
    for (index, block) in function.blocks.iter().enumerate() {
        let Some(callee) = destination(&block.term) else {
            continue;
        };
        let register = trampoline_registers.entry(callee).or_insert_with(|| {
            let recognize = |body: &Function| Trampoline::recognize(body, &AAPCS).map(|trampoline| trampoline.register);
            if let Some(Some((body, ..))) = callees.get(&callee) {
                recognize(body)
            } else {
                discover(callee).and_then(|body| recognize(&body))
            }
        });
        if let Some(reg) = *register {
            let name = names
                .get(&callee)
                .cloned()
                .unwrap_or_else(|| format!("{:#010x}", callee.pc));
            recognized.insert(BlockId(index as u32), (reg, name));
        }
    }
    recognized
}
