use super::*;

/// The exact callee summaries of project `dir` bound to this cartridge image; a
/// differential (fuzz) receipt is refused: it is a sample, not a proof.
pub(crate) fn exact_summaries<'a>(
    dir: &Path,
    cartridge: &'a ExecutableRom<'_, 'a>,
    rom: &'a [u8],
) -> Result<ir_analysis::project::ReadonlySummaries<'a>, String> {
    load_summaries(dir, cartridge, rom, true)
}

pub(super) fn load_summaries<'a>(
    dir: &Path,
    cartridge: &'a ExecutableRom<'_, 'a>,
    rom: &'a [u8],
    required: bool,
) -> Result<ir_analysis::project::ReadonlySummaries<'a>, String> {
    let mut project = Project::load(dir)?;
    if !required {
        crate::inspect::keep_unshadowed_summaries(&mut project);
    }
    let bound = bind_summaries(&project, cartridge, rom)?;
    if required && bound.bound.is_empty() {
        return Err(format!("{}: the project has no callee summary", dir.display()));
    }
    Ok(bound)
}

pub(crate) fn bind_summaries<'a>(
    project: &Project,
    cartridge: &'a ExecutableRom<'_, 'a>,
    rom: &'a [u8],
) -> Result<ir_analysis::project::ReadonlySummaries<'a>, String> {
    let catalog = cartridge.function_catalog();
    let bound =
        project.bind_summaries_with_readonly(rom, "gba", "aapcs", &AAPCS, cartridge.readonly(), |entry, len| {
            if catalog.get(&entry).is_none_or(|(_, size)| *size != len || len == 0) {
                return Err(format!("summary extent does not match executable ELF function {entry:?}"));
            }
            rom_bytes(rom, entry.pc, usize::try_from(len).map_err(|error| error.to_string())?)
        })?;
    if let Some((address, summary)) = bound.bound.iter().find(|(_, summary)| !summary.record.verification.is_exact()) {
        let name = catalog.get(address).map_or_else(|| format!("{:#010x}", address.pc), |(name, _)| name.clone());
        return Err(format!(
            "callee summary {name} is differential evidence ({:?}), not a proof; --callee-summary accepts only exact receipts",
            summary.record.verification
        ));
    }
    Ok(bound)
}

/// Entry-SP offsets of the non-escaping slots of a summary-substituted `frame` that lie
/// in an erased call's private `windows`: the call may have written them.
pub(super) fn hidden_slots(frame: &Frame, windows: &[Range<i64>]) -> Vec<i64> {
    frame
        .slots
        .iter()
        .filter(|&(&(offset, width), slot)| {
            let end = offset + i64::from(width.bits() / 8);
            slot.lifetime == SlotLifetime::NonEscaping && windows.iter().any(|w| offset < w.end && end > w.start)
        })
        .map(|(&(offset, _), _)| offset)
        .collect()
}

/// The caller entry-SP offset ranges the erased calls of `applied` may write: the
/// receipt's `below_sp` bytes below SP at each call of the unsubstituted `f`. A
/// stack-free receipt writes no window.
pub(super) fn erased_windows(
    f: &Function,
    source: &Provenance,
    applied: &[Application],
    bound: &BoundSummaries,
) -> Result<Vec<Range<i64>>, String> {
    let offsets = call_stack_offsets(f);
    let mut windows = Vec::new();
    for application in applied {
        let summary = bound.get(&application.callee).ok_or("an applied summary is not bound")?;
        let below = match summary.record.contract.stack {
            SummaryStack::AbiPrivate { below_sp } => {
                i64::try_from(below_sp).map_err(|_| "summary stack window too large")?
            }
            SummaryStack::None => continue,
        };
        let call = (0..f.blocks.len()).map(|n| BlockId(n as u32)).find(|&at| {
            matches!(f.blocks[at.0 as usize].term, Term::Call { .. })
                && source.get(&Site::Term(at)).and_then(|bundle| bundle.first()).map(|inst| inst.address)
                    == application.pc
        });
        let sp = call.and_then(|at| offsets.get(&at).copied().flatten()).ok_or_else(|| {
            format!("SP at the summarized call {:?} is not a known offset of the entry SP", application.pc)
        })?;
        if sp.rem_euclid(i64::from(AAPCS.pointer_width.bits() / 8)) != 0 {
            return Err(format!("SP at the summarized call {:?} is not word-aligned", application.pc));
        }
        windows.push(sp - below..sp);
    }
    Ok(windows)
}

/// The entry-SP offset of SP at each call terminator of `f`, where SP is the entry SP
/// plus one constant on every path (AAPCS calls preserve SP). Offsets wrap at the
/// 32-bit pointer width. Every fact only weakens (a known offset to unknown), and
/// sweeps repeat until none changes, so a call reading a dominator's value directly
/// sees its final fact.
pub(super) fn call_stack_offsets(f: &Function) -> BTreeMap<BlockId, Option<i64>> {
    type Entry = (Option<i64>, Vec<Option<i64>>);
    let join = |a: Option<i64>, b: Option<i64>| if a == b { a } else { None };
    let wrap = |x: i64| i64::from(x as i32);
    let sp = AAPCS.stack_pointer;
    let mut values: HashMap<ValueId, Option<i64>> = HashMap::new();
    let mut entries: Vec<Option<Entry>> = vec![None; f.blocks.len()];
    let mut calls: BTreeMap<BlockId, Option<i64>> = BTreeMap::new();
    entries[0] = Some((Some(0), vec![None; f.params.len()]));
    let mut changed = true;
    while changed {
        changed = false;
        for (n, block) in f.blocks.iter().enumerate() {
            let Some((mut at, params)) = entries[n].clone() else { continue };
            let mut set = |values: &mut HashMap<ValueId, Option<i64>>, id: ValueId, new: Option<i64>| {
                let joined = values.get(&id).map_or(new, |old| join(*old, new));
                if values.insert(id, joined) != Some(joined) {
                    changed = true;
                }
            };
            for (binding, offset) in block.params.iter().zip(params) {
                set(&mut values, binding.id, offset);
            }
            for inst in &block.insts {
                let offset = |operand: &Operand| match operand {
                    Operand::Value(id) => values.get(id).copied().flatten(),
                    Operand::Imm(_) => None,
                };
                let constant = |operand: &Operand| match operand {
                    Operand::Imm(bits) => Some(i64::from(bits.low_u64() as u32 as i32)),
                    Operand::Value(_) => None,
                };
                let result = match (&inst.op, inst.args.as_slice()) {
                    (Op::ReadReg(reg, _), []) if *reg == sp => at,
                    (Op::WriteReg(reg, _), [value]) if *reg == sp => {
                        at = offset(value);
                        None
                    }
                    (Op::Binary(Binary::Add), [a, b]) => offset(a)
                        .zip(constant(b))
                        .or_else(|| offset(b).zip(constant(a)))
                        .map(|(base, k)| wrap(base + k)),
                    (Op::Binary(Binary::Sub), [a, b]) => offset(a).zip(constant(b)).map(|(base, k)| wrap(base - k)),
                    _ => None,
                };
                for binding in &inst.results {
                    set(&mut values, binding.id, result);
                }
            }
            if matches!(block.term, Term::Call { .. }) {
                let id = BlockId(n as u32);
                let joined = calls.get(&id).map_or(at, |old| join(*old, at));
                if calls.insert(id, joined) != Some(joined) {
                    changed = true;
                }
            }
            for edge in block.term.edges() {
                let args = edge.args.iter().map(|arg| match arg {
                    Operand::Value(id) => values.get(id).copied().flatten(),
                    Operand::Imm(_) => None,
                });
                let next: Entry = (at, args.collect());
                let slot = &mut entries[edge.block.0 as usize];
                let joined = match slot {
                    Some((old_sp, old_params)) => {
                        (join(*old_sp, next.0), old_params.iter().zip(&next.1).map(|(a, b)| join(*a, *b)).collect())
                    }
                    None => next,
                };
                if slot.as_ref() != Some(&joined) {
                    *slot = Some(joined);
                    changed = true;
                }
            }
        }
    }
    calls
}

/// The report line of an applied summary and, when its precondition is guarded, the
/// blocks of `f` that still make the original call (same callee and call address).
pub(super) fn summary_call(application: &Application, f: &Function, source: &Provenance, callee: &str) -> SummaryCall {
    let at = application.pc.map_or_else(String::new, |pc| format!(" at {:#010x}", pc.pc));
    let guard = if application.guarded { "; guarded: its false edge keeps the original call" } else { "" };
    let line = format!("summary of {callee}{at} applied ({}){guard}; {}", application.mode, application.reason);
    let fallbacks = if application.guarded {
        f.blocks
            .iter()
            .enumerate()
            .filter_map(|(n, block)| {
                let at = BlockId(n as u32);
                let Term::Call { context: Operand::Imm(context), target: Operand::Imm(target), .. } = &block.term
                else {
                    return None;
                };
                let callee =
                    Address { context: ContextId(u32::try_from(context.low_u64()).ok()?), pc: target.low_u64() };
                let pc = source.get(&Site::Term(at)).and_then(|bundle| bundle.first()).map(|inst| inst.address);
                (callee == application.callee && pc == application.pc).then_some(at)
            })
            .collect()
    } else {
        Vec::new()
    };
    SummaryCall {
        line,
        entry: application.callee,
        callee: callee.to_owned(),
        pc: application.pc.map(Into::into),
        guarded: application.guarded,
        fallbacks,
    }
}
