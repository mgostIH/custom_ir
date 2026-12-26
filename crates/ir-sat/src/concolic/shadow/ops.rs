//! Lower executed instructions and control-flow edges into shadow updates.
use std::collections::btree_map::Entry;

use ir_core::ast::{Bits, Edge, Function, Inst, Op, Operand, TrapReason};
use ir_core::provenance::{Address, Site};
use ir_eval::Machine;
use sat_smt::Term as SmtTerm;

use super::{Register, Shadow, bound, concrete, symbol};
use crate::concolic::solve::{Dispatch, Flip, Source};
use crate::concolic::{Branch, InputRead, TargetGoal, TrapHit, normalize_addr, ram_access};
use crate::word;

impl Shadow<'_> {
    pub(in crate::concolic) fn has_symbolic_operand(&self, inst: &Inst) -> bool {
        inst.args
            .iter()
            .any(|operand| symbol(self.current_values(), operand).is_some())
    }

    pub(in crate::concolic) fn record_fp_trap_exit(&mut self) {
        self.fp_trap_exit_pruned = self.fp_trap_exit_pruned.saturating_add(1);
    }

    pub(in crate::concolic) fn clear_pending_trap_inst(&mut self) {
        self.pending_trap_inst = None;
    }

    pub(in crate::concolic) fn inst(
        &mut self,
        machine: &Machine<'_>,
        inst: &Inst,
        scope: Option<Address>,
        site: Site,
    ) -> Result<(), String> {
        match &inst.op {
            Op::Const(_)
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
            | Op::Fp(_) => self.pure(machine, inst)?,
            Op::ReadReg(id, _) => {
                let binding = inst.results[0];
                if let Some(register) = self.registers.get(id) {
                    match register {
                        Register::Symbolic { term, concrete } => {
                            if concrete != bound(machine, binding)? {
                                return Err(format!("host changed modeled register {}", id.0));
                            }
                            let term = *term;
                            self.current_values_mut().insert(binding.id, term);
                        }
                        Register::Concrete => {
                            self.current_values_mut().remove(&binding.id);
                        }
                    }
                } else if self.config.registers.contains(id) {
                    let bits = bound(machine, binding)?;
                    let supplied = match self.inputs.registers.entry(*id) {
                        Entry::Occupied(entry) => {
                            if entry.get().width() != bits.width() {
                                return Err(format!(
                                    "incorrect input width for symbolic register {}",
                                    id.0
                                ));
                            }
                            if entry.get() != bits {
                                return Err(format!(
                                    "host did not supply selected register {}",
                                    id.0
                                ));
                            }
                            true
                        }
                        Entry::Vacant(entry) => {
                            entry.insert(bits.clone());
                            false
                        }
                    };
                    let term = self.fresh(Source::Reg { id: *id, supplied }, bits, None)?;
                    self.registers.insert(
                        *id,
                        Register::Symbolic {
                            term,
                            concrete: bits.clone(),
                        },
                    );
                    self.current_values_mut().insert(binding.id, term);
                } else {
                    self.current_values_mut().remove(&binding.id);
                }
            }
            Op::WriteReg(id, _) => {
                let operand = &inst.args[0];
                if let Some(term) = symbol(self.current_values(), operand) {
                    let concrete = concrete(machine, operand)?.clone();
                    self.registers
                        .insert(*id, Register::Symbolic { term, concrete });
                } else {
                    // Mark concretely overwritten so later reads never re-symbolize it as entry state.
                    self.registers.insert(*id, Register::Concrete);
                }
            }
            Op::ReadMem(access) => {
                let binding = inst.results[0];
                if let Some(addr_term) = symbol(self.current_values(), &inst.args[0]) {
                    let concrete_addr =
                        normalize_addr(self.config.sign_extend_addresses, concrete(machine, &inst.args[0])?);
                    if self.try_rom_read(machine, *access, binding, addr_term, concrete_addr)? {
                        return Ok(());
                    }
                }
                let address = self.address(machine, &inst.args[0])?;
                self.current_values_mut().remove(&binding.id);
                if ram_access(&self.config.ram, address, access.width)? {
                    self.load(address, *access, binding, machine)?;
                } else if let Some(mask) = self.ordered_read_masks.get(&(address, *access)) {
                    self.read_ordered(address, *access, mask, binding, machine)?;
                }
            }
            Op::WriteMem(access) => {
                let address = self.address(machine, &inst.args[0])?;
                let value = &inst.args[1];
                if ram_access(&self.config.ram, address, access.width)? {
                    self.store(address, *access, value, machine)?;
                } else {
                    self.concretize(machine, value)?;
                }
            }
            Op::ReadInput(id, _) => {
                let binding = inst.results[0];
                if self.config.read_inputs.contains(id) {
                    let next = self.reads.entry(*id).or_default();
                    let read = InputRead {
                        id: *id,
                        occurrence: *next,
                    };
                    *next += 1;
                    let bits = bound(machine, binding)?;
                    let supplied = match self.inputs.reads.entry(read) {
                        Entry::Occupied(entry) => {
                            if entry.get() != bits {
                                return Err(format!("host did not supply selected input {read:?}"));
                            }
                            true
                        }
                        Entry::Vacant(entry) => {
                            entry.insert(bits.clone());
                            false
                        }
                    };
                    let term = self.fresh(Source::Read { read, supplied }, bits, None)?;
                    self.current_values_mut().insert(binding.id, term);
                } else {
                    self.current_values_mut().remove(&binding.id);
                }
            }
            Op::DeviceRead(..) => {
                self.current_values_mut().remove(&inst.results[0].id);
            }
            Op::DeviceWrite(..) => self.concretize(machine, &inst.args[0])?,
            Op::Barrier(_) => {}
            Op::Trap(reason) => {
                if self.config.record_traps {
                    let hit = TrapHit {
                        function: scope,
                        site,
                        reason: *reason,
                    };
                    self.trap_events.push(hit);
                    self.pending_trap_inst = Some(hit);
                    if *reason == TrapReason::Unimplemented {
                        self.unimplemented_traps = 1;
                    } else if self.target.is_some_and(TargetGoal::matches_trap) {
                        self.target_reached = true;
                    }
                } else {
                    return Err(format!("concolic trap: {reason}"));
                }
            }
            Op::Observe(_) => return Err("SAT execution does not support replay observers".into()),
            Op::Havoc(_) => {
                return Err(
                    "concolic execution cannot run havoc: no execution determines its value".into(),
                );
            }
        }
        Ok(())
    }

    fn pure(&mut self, machine: &Machine<'_>, inst: &Inst) -> Result<(), String> {
        let has_symbolic = inst
            .args
            .iter()
            .any(|operand| symbol(self.current_values(), operand).is_some());
        if !has_symbolic {
            let values = self.current_values_mut();
            for binding in &inst.results {
                values.remove(&binding.id);
            }
            return Ok(());
        }
        let mut arg_terms = Vec::with_capacity(inst.args.len());
        let values = self.current_values();
        let mut to_const = Vec::with_capacity(inst.args.len());
        for operand in &inst.args {
            to_const.push(symbol(values, operand));
        }
        let concrete_args: Vec<&Bits> = inst
            .args
            .iter()
            .map(|operand| concrete(machine, operand))
            .collect::<Result<_, _>>()?;
        let results = self
            .analysis
            .as_mut()
            .ok_or("missing symbolic graph")?
            .with_terms_mut(|t| -> Result<Vec<SmtTerm>, String> {
                for (slot, c) in to_const.into_iter().zip(concrete_args) {
                    arg_terms.push(match slot {
                        Some(term) => term,
                        None => word::constant(t, c),
                    });
                }
                if let Op::Fp(fp_inst) = inst.op {
                    let lowered = word::lower_fp(t, fp_inst, &arg_terms)?;
                    Ok(vec![lowered.rounding_trap, lowered.subnormal_trap]
                        .into_iter()
                        .chain(lowered.results)
                        .collect())
                } else {
                    word::lower(t, &inst.op, &arg_terms)
                }
            })?;
        self.check_term_limit()?;
        let (traps, results) = if matches!(inst.op, Op::Fp(_)) {
            let (traps, rest) = results.split_at(2);
            (Some([traps[0], traps[1]]), rest)
        } else {
            (None, results.as_slice())
        };
        if let Some([rounding_trap, subnormal_trap]) = traps {
            let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
            let oks = analysis.with_terms_mut(|t| {
                [rounding_trap, subnormal_trap]
                    .into_iter()
                    .filter_map(|trap| {
                        let ok = t.not(trap);
                        (t.bool_value(ok) != Some(true)).then_some(ok)
                    })
                    .collect::<Vec<_>>()
            });
            self.fp_non_trapping_pins = self
                .fp_non_trapping_pins
                .saturating_add(oks.len() as u64);
            analysis.path.extend(oks);
        }
        if results.len() != inst.results.len() {
            return Err("incorrect symbolic result count".into());
        }
        for (&binding, &term) in inst.results.iter().zip(results) {
            let folded = self
                .analysis
                .as_ref()
                .expect("analysis present")
                .with_terms(|t| {
                    if t.width(term) != u32::from(binding.width.bits()) {
                        return Err("incorrect symbolic result width".to_string());
                    }
                    Ok(t.bv_value(term).cloned())
                })?;
            if let Some(value) = folded {
                let expected = bound(machine, binding)?;
                let got = word::bits_of(&value)?;
                if &got != expected {
                    return Err("symbolic constant differs from concrete result".into());
                }
                self.current_values_mut().remove(&binding.id);
            } else {
                self.current_values_mut().insert(binding.id, term);
            }
        }
        Ok(())
    }

    pub(in crate::concolic) fn branch(
        &mut self,
        scope: Option<Address>,
        branch: Branch,
        operand: &Operand,
    ) -> Result<(), String> {
        if let Some(cond_term) = symbol(self.current_values(), operand) {
            let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
            let path_term = analysis.with_terms_mut(|t| {
                let is_true = word::is_set(t, cond_term);
                if branch.taken { is_true } else { t.not(is_true) }
            });
            analysis.flips.push(Flip {
                index: self.branches.len(),
                prefix: analysis.path.len(),
                sources: analysis.sources.len(),
                function: scope,
            });
            analysis.path.push(path_term);
            self.check_term_limit()?;
        }
        self.branches.push(branch);
        self.branch_scopes.push(scope);
        Ok(())
    }

    pub(in crate::concolic) fn enter(&mut self, function: &Function, edge: &Edge) {
        let values = self.frames.last().expect("non-empty shadow frame stack");
        self.edge_args
            .extend(edge.args.iter().map(|operand| symbol(values, operand)));
        let dest_params = &function.blocks[edge.block.0 as usize].params;
        let mut updates = Vec::with_capacity(dest_params.len());
        for (binding, term) in dest_params.iter().zip(self.edge_args.drain(..)) {
            updates.push((binding.id, term));
        }
        let values = self.current_values_mut();
        for (id, term) in updates {
            if let Some(term) = term {
                values.insert(id, term);
            } else {
                values.remove(&id);
            }
        }
    }

    pub(in crate::concolic) fn dispatch(&mut self, context: &Operand, target: &Operand) {
        let values = self.current_values();
        let context = symbol(values, context);
        let target = symbol(values, target);
        if let Some(analysis) = &mut self.analysis
            && (context.is_some() || target.is_some())
        {
            analysis.dispatch = Some(Dispatch { context, target });
        }
    }
}
