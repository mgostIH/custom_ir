use ir_image::ImageBytes;
use super::*;

pub(super) struct CallerFacts {
    entry: Address,
    body: ResolvedFunction,
    pub(super) sites: BTreeMap<Pc, Option<BlockId>>,
    // Unknown or non-leaf bodies also occupy a cache entry.
    writes: BTreeMap<Address, Option<BTreeSet<RegId>>>,
    values: ir_analysis::value::ValueAnalysis,
    frame: ir_analysis::frame::Frame,
}

impl CallerFacts {
    pub(super) fn new(resolver: &mut Resolver<'_, '_, '_>, entry: Address) -> Result<Self, String> {
        let body = resolver.analysis_body(entry).ok_or("no closed native caller body")?;
        let mut sites = BTreeMap::new();
        for (n, block) in body.function.blocks.iter().enumerate() {
            if !matches!(block.term, Term::Call { .. }) {
                continue;
            }
            let id = BlockId(n as u32);
            if let Some(at) = body.provenance.get(&IrSite::Term(id)).and_then(|bundle| bundle.last()) {
                sites.entry(Pc::from(at.address)).and_modify(|slot| *slot = None).or_insert(Some(id));
            }
        }
        let writes = BTreeMap::new();
        let (values, frame) = caller_values(resolver.guest, entry, &body, &writes)?;
        Ok(Self { entry, body, sites, writes, values, frame })
    }

    pub(super) fn prove(
        &mut self,
        resolver: &mut Resolver<'_, '_, '_>,
        target: Address,
        site: &Site,
        budget: &mut usize,
    ) -> Option<(&Self, BlockId)> {
        use ir_analysis::extract::destination;
        let block = self.sites.get(&site.call_pc).copied().flatten()?;
        if destination(&self.body.function.blocks[block.0 as usize].term) != Some(target) {
            return None;
        }
        let missing: Vec<_> = site
            .args
            .iter()
            .filter_map(|arg| {
                let reg = RegId(arg.register);
                let verified = match arg.value {
                    CallArgValue::Const { v } => self.constant(block, reg) == Some(v),
                    CallArgValue::Frame { off } => self.frame_delta(resolver.guest.abi, block, reg, off).is_some(),
                    CallArgValue::GlobalWord { .. } | CallArgValue::Param { .. } => true,
                };
                (!verified).then_some(reg)
            })
            .collect();
        if !missing.is_empty() {
            let mut added = false;
            for at in preceding_calls(&self.body.function, block, &missing) {
                if at == self.entry || self.writes.contains_key(&at) {
                    continue;
                }
                if !resolver.analysis.contains_key(&at) {
                    // Across the entire batch, leave room for runtime bodies.
                    if *budget == 0 || resolver.lift_count() >= MAX_FUNCTIONS - RESERVED_EXECUTION_LIFTS {
                        continue;
                    }
                    *budget -= 1;
                }
                let proof = concrete_leaf_writes(resolver, at);
                added |= proof.is_some();
                self.writes.insert(at, proof);
            }
            if added {
                (self.values, self.frame) = caller_values(resolver.guest, self.entry, &self.body, &self.writes).ok()?;
            }
        }
        Some((self, block))
    }

    pub(super) fn constant(&self, block: BlockId, reg: RegId) -> Option<u64> {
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

fn caller_values(
    guest: &Guest<'_, '_>,
    entry: Address,
    body: &ResolvedFunction,
    writes: &BTreeMap<Address, Option<BTreeSet<RegId>>>,
) -> Result<(ir_analysis::value::ValueAnalysis, ir_analysis::frame::Frame), String> {
    let keeps = |term: &Term, reg| {
        ir_analysis::extract::destination(term)
            .and_then(|at| writes.get(&at)?.as_ref())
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

/// At a direct write, an older value of that register is no longer a
/// preservation candidate. Do not speculate about dependencies of the new
/// value: if the local analyses cannot recover it, the site is declined.
fn preceding_calls(f: &ir_core::ast::Function, site: BlockId, registers: &[RegId]) -> BTreeSet<Address> {
    use ir_core::ast::{Op, Operand};
    let blocks = &f.blocks;
    let mut predecessors = vec![Vec::new(); blocks.len()];
    for (i, body) in blocks.iter().enumerate() {
        for edge in body.term.edges() {
            predecessors[edge.block.0 as usize].push(i);
        }
    }
    // Trace an in-block write through scalar copies to the source register,
    // then continue before its read. Other expressions terminate this slice.
    let definitions: BTreeMap<_, _> = blocks
        .iter()
        .enumerate()
        .flat_map(|(i, block)| {
            block.insts.iter().enumerate().flat_map(move |(j, inst)| {
                inst.results.iter().map(move |binding| (binding.id, (i, j, &inst.op, inst.args.as_slice())))
            })
        })
        .collect();
    let before = |mut i: usize, mut reg| {
        let mut end = blocks[i].insts.len();
        loop {
            let Some(write) =
                blocks[i].insts[..end].iter().rfind(|inst| matches!(inst.op, Op::WriteReg(dst, _) if dst == reg))
            else {
                return Some((i, reg));
            };
            let [source] = write.args.as_slice() else { return None };
            let mut source = source;
            loop {
                let Operand::Value(id) = source else { return None };
                let &(block, index, op, args) = definitions.get(id)?;
                match (op, args) {
                    (Op::ReadReg(src, _), _) => {
                        i = block;
                        end = index;
                        reg = *src;
                        break;
                    }
                    (Op::Extract { lo: 0, .. } | Op::ZExt(_) | Op::Trunc(_) | Op::SExt(_), [value]) => source = value,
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
            // An incoming register value can be refined by a branch even
            // when its copied source is never assigned in this function.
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

fn concrete_leaf_writes(resolver: &mut Resolver<'_, '_, '_>, entry: Address) -> Option<BTreeSet<RegId>> {
    use ir_core::{
        ast::Op,
        memory::{MemoryContract, RegisterEffect},
    };
    let body = resolver.analysis_body(entry)?;
    let mut writes = BTreeSet::new();
    for block in &body.function.blocks {
        if matches!(block.term, Term::Call { .. }) {
            return None;
        }
        for inst in &block.insts {
            if let Op::WriteReg(reg, _) = inst.op {
                writes.insert(reg);
            } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber
                && !(matches!(inst.op, Op::Trap(_)) && matches!(block.term, Term::TrapExit(_)))
            {
                return None;
            }
        }
    }
    Some(writes)
}

pub(super) fn site_inputs(
    guest: &Guest<'_, '_>,
    cfg: &mut SandboxConfig,
    required: &[u16],
    site: &Site,
    proof: Option<(&CallerFacts, BlockId)>,
) -> Result<(), String> {
    for id in required.iter().copied().map(RegId).filter(|&id| guest.abi.is_arg_register(id)) {
        if !site.args.iter().any(|arg| arg.register == id.0) {
            return Err(format!("missing indexed value for required argument {}", guest.reg_name(id)?));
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
                    return Err(format!("indexed argument {} is a synthetic import address", reg.name));
                }
                if proof.and_then(|(caller, block)| caller.constant(block, reg.id)) != Some(v) {
                    return Err(format!(
                        "indexed constant argument {} is not verified by the concrete caller",
                        reg.name
                    ));
                }
                cfg.initial_regs.insert(reg.id, number(reg, v)?);
            }
            CallArgValue::Frame { off } if guest.abi.args.contains(&reg.id) => {
                let delta =
                    proof.and_then(|(caller, block)| caller.frame_delta(guest.abi, block, reg.id, off)).ok_or_else(
                        || format!("no exact callee-SP-relative placement for caller-frame argument {}", reg.name),
                    )?;
                frames.push((delta, reg));
            }
            value @ (CallArgValue::Frame { .. } | CallArgValue::GlobalWord { .. } | CallArgValue::Param { .. }) => {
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
