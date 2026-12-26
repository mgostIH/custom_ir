//! Symbolic execution state (`Shadow`) lowering executed IR into `sat-smt` terms.
use std::collections::HashMap;
use std::sync::Arc;

use ir_core::ast::{Access, Binding, Bits, Function, Operand, RegId, TrapReason, ValueId, Width};
use ir_core::provenance::{Address, Site};
use ir_eval::{Exit, Machine, Step};
use sat_smt::Term as SmtTerm;

use super::solve::{Analysis, Source};
use super::target::TargetGoal;
use super::{
    Branch, Config, Execution, Indirect, Inputs, Run, SolverLimits, TrapHit, block_of, ram_access,
};
use crate::word;

mod eval;
mod memory;
mod ops;

enum Register {
    Symbolic { term: SmtTerm, concrete: Bits },
    Concrete,
}

pub(super) struct Shadow<'a> {
    config: &'a Config,
    solver_limits: SolverLimits,
    ordered_read_masks: &'a HashMap<(u64, Access), Bits>,
    rom_regions: &'a [sat_smt::RomTable],
    inputs: Inputs,
    seeds: Vec<(SmtTerm, SmtTerm)>,
    analysis: Option<Analysis>,
    frames: Vec<HashMap<ValueId, SmtTerm>>,
    bytes: HashMap<u64, SmtTerm>,
    // Both unmaterialized inputs and symbolic stores have expected host bytes.
    expected: HashMap<u64, u8>,
    registers: HashMap<RegId, Register>,
    reads: HashMap<u32, usize>,
    ordered_reads: HashMap<(u64, Access), usize>,
    branches: Vec<Branch>,
    branch_scopes: Vec<Option<Address>>,
    edge_args: Vec<Option<SmtTerm>>,
    target: Option<&'a TargetGoal>,
    target_reached: bool,
    pending_trap_inst: Option<TrapHit>,
    trap_events: Vec<TrapHit>,
    concretizations: u64,
    fp_non_trapping_pins: u64,
    fp_trap_exit_pruned: u64,
    rom_table_restricted: u64,
    rom_address_class_restricted: u64,
    unimplemented_traps: u64,
    consistency_unevaluated: u64,
}

impl<'a> Shadow<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        config: &'a Config,
        solver_limits: SolverLimits,
        ordered_read_masks: &'a HashMap<(u64, Access), Bits>,
        rom_regions: &'a [sat_smt::RomTable],
        function: &Function,
        inputs: &Inputs,
        target: Option<&'a TargetGoal>,
    ) -> Result<Self, String> {
        let sym_ram = config.symbolic_ram.as_deref().unwrap_or(&config.ram);
        let mut expected = HashMap::with_capacity(inputs.memory.len());
        for (&address, &byte) in &inputs.memory {
            if !ram_access(sym_ram, address, Width::B8)? {
                return Err(format!(
                    "symbolic byte {address:#x} is outside declared RAM"
                ));
            }
            expected.insert(address, byte);
        }
        if inputs
            .registers
            .keys()
            .any(|reg| !config.registers.contains(reg))
        {
            return Err("input values specified for an unselected symbolic register".into());
        }
        if inputs
            .reads
            .keys()
            .any(|read| !config.read_inputs.contains(&read.id))
        {
            return Err("input values specified for an unselected ReadInput source".into());
        }
        for (read, reply) in &inputs.ordered_reads {
            if !ordered_read_masks.contains_key(&(read.address, read.access)) {
                return Err(format!(
                    "input value specified for unselected ordered read {read:?}"
                ));
            }
            if reply.width() != read.access.width {
                return Err(format!("incorrect input width for ordered read {read:?}"));
            }
        }
        let mut shadow = Self {
            config,
            solver_limits,
            ordered_read_masks,
            rom_regions,
            inputs: inputs.clone(),
            seeds: Vec::new(),
            analysis: None,
            frames: vec![HashMap::new()],
            bytes: HashMap::new(),
            expected,
            registers: HashMap::new(),
            reads: HashMap::new(),
            ordered_reads: HashMap::new(),
            branches: Vec::new(),
            branch_scopes: Vec::new(),
            edge_args: Vec::new(),
            target,
            target_reached: false,
            pending_trap_inst: None,
            trap_events: Vec::new(),
            concretizations: 0,
            fp_non_trapping_pins: 0,
            fp_trap_exit_pruned: 0,
            rom_table_restricted: 0,
            rom_address_class_restricted: 0,
            unimplemented_traps: 0,
            consistency_unevaluated: 0,
        };
        for &index in &config.parameters {
            let term = shadow.fresh(Source::Param(index), &inputs.params[index], None)?;
            shadow
                .current_values_mut()
                .insert(function.params[index].id, term);
        }
        Ok(shadow)
    }

    fn current_values(&self) -> &HashMap<ValueId, SmtTerm> {
        self.frames.last().expect("non-empty shadow frame stack")
    }

    fn current_values_mut(&mut self) -> &mut HashMap<ValueId, SmtTerm> {
        self.frames
            .last_mut()
            .expect("non-empty shadow frame stack")
    }

    pub(super) fn push_frame(&mut self) {
        self.frames.push(HashMap::new());
    }

    pub(super) fn pop_frame(&mut self) -> Result<(), String> {
        if self.frames.len() <= 1 {
            return Err("cannot pop root concolic shadow frame".into());
        }
        self.frames.pop();
        Ok(())
    }

    pub(super) fn observe_site(&mut self, scope: Option<Address>, site: Site) {
        if let Some(goal) = self.target
            && goal.matches_site(scope, site)
        {
            self.target_reached = true;
        }
    }

    fn ensure_analysis(&mut self) -> &mut Analysis {
        let limits = self.solver_limits;
        self.analysis
            .get_or_insert_with(|| Analysis::new(limits))
    }

    fn check_term_limit(&self) -> Result<(), String> {
        if let Some(analysis) = &self.analysis
            && analysis.over_term_limit()
        {
            return Err("concolic solver term limit exceeded".into());
        }
        Ok(())
    }

    fn fresh(
        &mut self,
        source: Source,
        concrete: &Bits,
        mask: Option<&Bits>,
    ) -> Result<SmtTerm, String> {
        let analysis = self.ensure_analysis();
        let id = analysis.sources.len();
        let width = u32::from(concrete.width().bits());
        let name = format!("sym_{id}");
        let (raw, exposed, concrete_term) = analysis.with_terms_mut(|t| {
            let raw = t.declare_bv(&name, width);
            let concrete_term = word::constant(t, concrete);
            let exposed = if let Some(mask) = mask {
                // Keep unmasked reply bits strictly pinned to the observed concrete value.
                let mask_term = word::constant(t, mask);
                let inv_mask = t.bvnot(mask_term);
                let variable = t.bvand(raw, mask_term);
                let fixed = t.bvand(concrete_term, inv_mask);
                t.bvor(variable, fixed)
            } else {
                raw
            };
            (raw, exposed, concrete_term)
        });
        self.seeds.push((raw, concrete_term));
        self.analysis
            .as_mut()
            .expect("analysis initialized")
            .sources
            .push((source, exposed));
        self.check_term_limit()?;
        Ok(exposed)
    }

    pub(super) fn finish_trap(mut self, trap: TrapHit) -> Result<Run, String> {
        // Only attribute a `Term::TrapExit` to an `Op::Trap` that immediately preceded it
        // in the exact same block, scope, and with the same reason.
        let trap = if let Some(prev) = self.pending_trap_inst.take()
            && prev.function == trap.function
            && matches!(trap.site, Site::Term(_))
            && block_of(prev.site) == block_of(trap.site)
            && prev.reason == trap.reason
        {
            TrapHit {
                site: prev.site,
                ..trap
            }
        } else {
            trap
        };
        if trap.reason == TrapReason::Unimplemented {
            self.unimplemented_traps = 1;
        } else if self.target.is_some_and(TargetGoal::matches_trap) {
            self.target_reached = true;
        }
        self.verify_consistency(None, &[])?;
        let concretizations = self.concretizations;
        let fp_non_trapping_pins = self.fp_non_trapping_pins;
        let fp_trap_exit_pruned = self.fp_trap_exit_pruned;
        let rom_table_restricted = self.rom_table_restricted;
        let rom_address_class_restricted = self.rom_address_class_restricted;
        let unimplemented_traps = self.unimplemented_traps;
        let consistency_unevaluated = self.consistency_unevaluated;
        Ok(Run {
            execution: Execution {
                inputs: Arc::new(self.inputs),
                exit: Exit::Trap(trap.reason),
                indirect: None,
                indirect_function: None,
                trap: Some(trap),
                trap_events: self.trap_events,
                target_reached: self.target_reached,
                branches: Arc::new(self.branches),
                branch_scopes: Arc::new(self.branch_scopes),
            },
            analysis: self.analysis,
            concretizations,
            fp_non_trapping_pins,
            fp_trap_exit_pruned,
            rom_table_restricted,
            rom_address_class_restricted,
            unimplemented_traps,
            consistency_unevaluated,
        })
    }

    pub(super) fn finish(
        mut self,
        step: Step,
        scope: Option<Address>,
        site: Option<Site>,
        returns: &[Operand],
    ) -> Result<Run, String> {
        let exit = match step {
            Step::Advanced(_) => return Err("concolic terminator did not exit".into()),
            Step::Exit(exit) => exit,
        };
        let indirect = if let (Some(site), Exit::IndirectJump(address)) = (site, &exit) {
            Some(Indirect {
                site,
                address: *address,
            })
        } else {
            None
        };
        self.verify_consistency(indirect.map(|i| i.address), &returns_of(&exit, returns))?;
        let concretizations = self.concretizations;
        let fp_non_trapping_pins = self.fp_non_trapping_pins;
        let fp_trap_exit_pruned = self.fp_trap_exit_pruned;
        let rom_table_restricted = self.rom_table_restricted;
        let rom_address_class_restricted = self.rom_address_class_restricted;
        let unimplemented_traps = self.unimplemented_traps;
        let consistency_unevaluated = self.consistency_unevaluated;
        Ok(Run {
            execution: Execution {
                inputs: Arc::new(self.inputs),
                exit,
                indirect,
                indirect_function: indirect.and(Some(scope)).flatten(),
                trap: None,
                trap_events: self.trap_events,
                target_reached: self.target_reached,
                branches: Arc::new(self.branches),
                branch_scopes: Arc::new(self.branch_scopes),
            },
            analysis: self.analysis,
            concretizations,
            fp_non_trapping_pins,
            fp_trap_exit_pruned,
            rom_table_restricted,
            rom_address_class_restricted,
            unimplemented_traps,
            consistency_unevaluated,
        })
    }
}

fn returns_of<'a>(exit: &'a Exit, operands: &'a [Operand]) -> Vec<(&'a Operand, &'a Bits)> {
    match exit {
        Exit::Return(bits) => operands.iter().zip(bits).collect(),
        Exit::IndirectJump(_) | Exit::Call(_) | Exit::Trap(_) => Vec::new(),
    }
}

fn symbol(values: &HashMap<ValueId, SmtTerm>, operand: &Operand) -> Option<SmtTerm> {
    match operand {
        Operand::Value(id) => values.get(id).copied(),
        Operand::Imm(_) => None,
    }
}

fn concrete<'a>(machine: &'a Machine<'_>, operand: &'a Operand) -> Result<&'a Bits, String> {
    match operand {
        Operand::Value(id) => machine
            .value(*id)
            .ok_or_else(|| format!("unbound concrete operand {id:?}")),
        Operand::Imm(bits) => Ok(bits),
    }
}

fn bound<'a>(machine: &'a Machine<'_>, binding: Binding) -> Result<&'a Bits, String> {
    machine
        .value(binding.id)
        .ok_or_else(|| format!("unbound concrete result {:?}", binding.id))
}
