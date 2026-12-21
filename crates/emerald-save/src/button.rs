//! Solve an observed GBA branch by changing only one held KEYINPUT mask.
mod window;

use arch_common::Lifted;
use arch_gba::trace::Trace;
use ir_core::{ast::{Access, Bits, Endian, Term, Width}, provenance::{Address, Site}};
use ir_cranelift::Native;
use ir_eval::{Executable, Exit};
use ir_passes::{ReadOnlyImage, cfg::{link_with_sources, window_exits}};
use ir_sat::concolic::{Branch, Concolic, Config, Coverage, Goal, Inputs};
use std::collections::BTreeMap;

use gba_replay::{lift_step, verify};
use window::{Host, KEY_BITS, KEYINPUT, Outcome, Window, check_context, same_access};

// The GBA lifter presents the effective address and accepts unaligned CPU accesses.
// This solver's host admits only naturally aligned transactions, so the exact
// ordered read below names the physical halfword too.
const KEY_ACCESS: Access = Access { width: Width::B16, endian: Endian::Little, align: 1 };

#[derive(Debug)]
pub struct Solution<'a> {
    /// Active-high bits as accepted by mGBA's `--override-keys`.
    pub override_keys: u16,
    pub branch: Address,
    pub baseline_destination: Address,
    pub solved_destination: Address,
    original: &'a Trace,
    prefix_len: usize,
    predicted: Outcome,
}

fn last_conditional(trace: &Trace) -> Result<(usize, Lifted, Address), String> {
    for (index, step) in trace.steps.iter().enumerate().rev() {
        let unit = lift_step(step)?;
        if !unit.function.blocks.iter().any(|block| matches!(block.term, Term::BranchIf { .. })) {
            continue;
        }
        let (_, exits) = window_exits(step.address, &unit)?;
        let mut destinations = exits.iter().map(|&(_, destination)| destination);
        let Some(first) = destinations.next() else { continue };
        let Some(second) = destinations.find(|&destination| destination != first) else { continue };
        if destinations.any(|destination| destination != first && destination != second) {
            continue;
        }
        let observed = step.state.address();
        let opposite = if observed == first {
            second
        } else if observed == second {
            first
        } else {
            return Err(format!("observed continuation is not an exit of {:?}", step.address));
        };
        return Ok((index, unit, opposite));
    }
    Err("no observed conditional branch with two direct exits".into())
}

/// Flip the last observed direct conditional branch, retaining the observed prefix.
/// The result covers execution through the branch, not the unobserved destination.
/// The prefix must have a fixed bus shape and no external DMA or IRQ boundaries.
pub fn solve(trace: &Trace) -> Result<Solution<'_>, String> {
    check_context(trace)?;
    let (index, branch, opposite) = last_conditional(trace)?;

    let steps = &trace.steps[..=index];
    let last = &steps[index];
    let baseline_destination = last.state.address();
    let mut units = BTreeMap::from([(last.address, branch)]);
    for (step, next) in steps.iter().zip(&steps[1..]) {
        let unit = lift_step(step)?;
        let (_, exits) = window_exits(step.address, &unit)?;
        if step.state.address() != next.address || !exits.iter().any(|&(_, destination)| destination == next.address) {
            return Err(format!("unmodeled transfer from {:?} to {:?}", step.address, next.address));
        }
        if units.insert(step.address, unit).is_some() {
            return Err(format!("repeated instruction {:?} in button prefix", step.address));
        }
    }
    if units.contains_key(&baseline_destination) || units.contains_key(&opposite) {
        return Err("conditional destination loops back into the observed prefix".into());
    }
    if steps.iter().any(|step| step.indirect.is_some()) {
        return Err("unmodeled indirect transfer in button prefix".into());
    }
    let window = Window::new(trace, steps)?;
    verify(trace).map_err(|error| format!("M4 original: {error}"))?;

    // Both destinations of the last conditional remain real machine exits.
    let (l0, source, _) = link_with_sources(trace.initial.address(), &units, |_, _| true)?;
    let canonical = ir_passes::canonicalize(ir_passes::VerifiedBody::canonical(l0.clone(), source)?, &ReadOnlyImage::new(&[])?)?;
    let (l1, sources) = canonical.transformed.body.into_parts();
    let fuel = 1024 * steps.len();
    let concolic = Concolic::new(&l1, Config { ram: window.ram_ranges(), ..Config::default() })?
        .with_ordered_read(KEYINPUT.into(), KEY_ACCESS, Bits::from_u64(Width::B16, KEY_BITS.into()))?;
    let mut host = Host::new(&window, window.key_seed)?;
    let baseline = concolic.run(&Inputs::default(), &mut host, fuel)
        .map_err(|error| format!("concolic original: {error}"))?;
    let observed = host.finish(baseline.execution().exit.clone())?;
    observed.expect_capture(window.bus.iter().copied(), &last.state, baseline_destination)
        .map_err(|error| format!("concolic original: {error}"))?;
    if window.held_word(&baseline.execution().inputs)? != window.key_seed {
        return Err("concolic original did not observe the recorded KEYINPUT word".into());
    }

    let (decision, earlier) = baseline.execution().branches().split_last()
        .ok_or("missing final conditional decision")?;
    if !matches!(decision.site, Site::Term(_))
        || !sources.get(&decision.site)
            .is_some_and(|bundle| bundle.iter().any(|origin| origin.address == last.address))
    {
        return Err("canonical path has no decision for the last observed conditional".into());
    }
    let mut covered = Coverage::default();
    covered.branches.extend(earlier.iter().map(|branch| Branch { taken: !branch.taken, ..*branch }));
    let alternatives = baseline.alternatives(&covered, 0)?;
    let candidate = alternatives.branches.iter().find(|candidate| {
        matches!(candidate.goal, Goal::Branch(branch) if branch.site == decision.site && branch.taken != decision.taken)
    }).ok_or("KEYINPUT has no concolic alternative at the last observed conditional")?;
    let key_word = window.held_word(&candidate.inputs)?;
    let override_keys = !key_word & KEY_BITS;
    if override_keys == trace.keys {
        return Err("concolic candidate did not change the held keys".into());
    }

    let mut host = Host::new(&window, key_word)?;
    let changed = concolic.run(&candidate.inputs, &mut host, fuel)
        .map_err(|error| format!("concolic candidate: {error}"))?;
    if !candidate.reaches(changed.execution()) || changed.execution().exit != Exit::IndirectJump(opposite) {
        return Err("candidate did not take the opposite exit after the same ordered branch prefix".into());
    }
    let predicted = host.finish(changed.execution().exit.clone())?;

    // No baseline replay here: each engine computes stores and subsequent RAM
    // loads from the original snapshot under the candidate's actual hardware word.
    for (name, function) in [("L0", &l0), ("canonical L1", &l1)] {
        let mut host = Host::new(&window, key_word)?;
        let exit = Executable::new(function)?.start(&[])?.run(&mut host, fuel)
            .map_err(|error| format!("solved {name}: {error}"))?;
        host.finish(exit)?.expect(&predicted, name)?;
    }
    let mut host = Host::new(&window, key_word)?;
    let exit = Native::compile(&l1)?.start(&[])?.run(&mut host, fuel as u64)
        .map_err(|error| format!("solved Cranelift: {error}"))?;
    host.finish(exit)?.expect(&predicted, "Cranelift")?;

    Ok(Solution { override_keys, branch: last.address, baseline_destination, solved_destination: opposite,
        original: trace, prefix_len: steps.len(), predicted })
}

/// Verify an independent hardware capture made with the solved mask at the same
/// trigger. Trace metadata by itself is not evidence that KEYINPUT changed.
pub fn verify_counterfactual(original: &Trace, actual: &Trace, solution: &Solution<'_>) -> Result<(), String> {
    if solution.original != original {
        return Err("solution was produced for a different original trace".into());
    }
    if actual.version != original.version || actual.rom_sha1 != original.rom_sha1 || actual.frame != original.frame {
        return Err("counterfactual mGBA version, ROM digest, or frame changed".into());
    }
    if actual.initial != original.initial || actual.initial_ram != original.initial_ram {
        return Err("counterfactual initial CPU or RAM snapshot changed".into());
    }
    if actual.keys != solution.override_keys {
        return Err("counterfactual capture did not use the exact solved key mask".into());
    }
    check_context(actual)?;
    let prefix = actual.steps.get(..solution.prefix_len).ok_or("counterfactual did not reach the solved branch")?;
    for (index, (step, baseline)) in prefix.iter().zip(&original.steps).enumerate() {
        if (step.address, step.opcode, step.indirect) != (baseline.address, baseline.opcode, baseline.indirect) {
            return Err(format!("counterfactual instruction context changed at step {index}"));
        }
        if step.bus.len() != baseline.bus.len() || !step.bus.iter().zip(&baseline.bus).all(|(a, b)| same_access(a, b)) {
            return Err(format!("counterfactual bus access order or shape changed at step {index}"));
        }
    }
    let branch = prefix.last().ok_or("counterfactual missing solved branch")?;
    if branch.state.address() != solution.solved_destination || branch.state.address() == solution.baseline_destination {
        return Err("counterfactual did not take the opposite branch in mGBA".into());
    }
    solution.predicted.expect_capture(prefix.iter().flat_map(|step| step.bus.iter().copied()), &branch.state, solution.solved_destination)
        .map_err(|error| format!("counterfactual {error}"))?;
    verify(actual).map_err(|error| format!("M4 counterfactual: {error}"))?;
    Ok(())
}
