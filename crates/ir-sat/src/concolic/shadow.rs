//! Symbolic execution state (`Shadow`) lowering executed IR into `sat-smt` terms.
use std::collections::{HashMap, btree_map::Entry};
use std::sync::Arc;

use ir_core::ast::{
    Access, Binding, Bits, Edge, Endian, Function, Inst, Op, Operand, RegId, TrapReason, ValueId,
    Width,
};
use ir_core::provenance::{Address, Site};
use ir_eval::{Exit, Machine, Step};
use sat_smt::{BvVal, Term as SmtTerm, Terms};

use super::solve::{Analysis, Dispatch, Flip, Source};
use super::target::TargetGoal;
use super::{
    Branch, Config, Execution, Indirect, InputRead, Inputs, OrderedRead, Run, SolverLimits,
    TrapHit, block_of, last_byte, normalize_addr, ram_access,
};
use crate::word;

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

    pub(super) fn has_symbolic_operand(&self, inst: &Inst) -> bool {
        inst.args
            .iter()
            .any(|operand| symbol(self.current_values(), operand).is_some())
    }

    pub(super) fn record_fp_trap_exit(&mut self) {
        self.fp_trap_exit_pruned = self.fp_trap_exit_pruned.saturating_add(1);
    }

    pub(super) fn clear_pending_trap_inst(&mut self) {
        self.pending_trap_inst = None;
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

    pub(super) fn inst(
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

    fn try_rom_read(
        &mut self,
        machine: &Machine<'_>,
        access: Access,
        binding: Binding,
        addr_term: SmtTerm,
        concrete_addr: u64,
    ) -> Result<bool, String> {
        const MAX_ROM_UNION: usize = 16;
        if self.rom_regions.is_empty() {
            return Ok(false);
        }
        let size = u32::from(access.width.bits() / 8);
        if !(1..=8).contains(&size) {
            return Ok(false);
        }
        let Some((seed_idx, seed_table)) = self
            .rom_regions
            .iter()
            .enumerate()
            .find(|(_, t)| t.contains(concrete_addr, size))
        else {
            return Ok(false);
        };
        if !self.config.ram.is_empty() || !self.ordered_read_masks.is_empty() {
            // Lowering a symbolic-address load solely through ROM tables drops RAM/MMIO
            // address alternatives, so downgrade `not_reached` to `unknown`.
            self.rom_address_class_restricted =
                self.rom_address_class_restricted.saturating_add(1);
        }
        let endian = match access.endian {
            Endian::Little => sat_smt::Endian::Little,
            Endian::Big => sat_smt::Endian::Big,
        };
        let admissible: Vec<(usize, &sat_smt::RomTable)> = self
            .rom_regions
            .iter()
            .enumerate()
            .filter(|(_, t)| t.len() as u64 >= u64::from(size))
            .collect();
        let use_union = admissible.len() <= MAX_ROM_UNION;
        let selected: Vec<(usize, &sat_smt::RomTable)> = if use_union {
            admissible
        } else {
            self.rom_table_restricted = self.rom_table_restricted.saturating_add(1);
            vec![(seed_idx, seed_table)]
        };
        let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
        let mut rom_ids = Vec::with_capacity(selected.len());
        for (idx, table) in selected {
            rom_ids.push(analysis.intern_rom(idx, table));
        }
        let sign_extend = self.config.sign_extend_addresses;
        let (in_bounds, aligned, value) = analysis
            .with_terms_mut(|t| {
                let aw = t.width(addr_term);
                if aw > 64 {
                    return None;
                }
                let addr_term = if sign_extend {
                    if aw < 32 {
                        t.zext(addr_term, 64 - aw)
                    } else {
                        let low = if aw > 32 {
                            t.extract(addr_term, 31, 0)
                        } else {
                            addr_term
                        };
                        t.sext(low, 32)
                    }
                } else {
                    addr_term
                };
                let aligned =
                    (access.align > 1).then(|| t.aligned(addr_term, u64::from(access.align)));
                if rom_ids.len() == 1 {
                    let rom_id = rom_ids[0];
                    let in_bounds = t.rom_in_bounds(rom_id, addr_term, size);
                    let value = t.rom_read(rom_id, addr_term, size, endian);
                    return Some((in_bounds, aligned, value));
                }
                // Build an exact disjunction across all disjoint admissible ROM regions.
                let mut bounds_terms = Vec::with_capacity(rom_ids.len());
                let mut value_opt = None;
                for &rom_id in rom_ids.iter().rev() {
                    let ok = t.rom_in_bounds(rom_id, addr_term, size);
                    let read = t.rom_read(rom_id, addr_term, size, endian);
                    value_opt = Some(match value_opt {
                        None => read,
                        Some(else_val) => t.ite(ok, read, else_val),
                    });
                    bounds_terms.push(ok);
                }
                let any_in_bounds = t.or(&bounds_terms);
                Some((any_in_bounds, aligned, value_opt.expect("nonempty rom_ids")))
            })
            .ok_or("ROM read address width exceeds 64 bits")?;
        analysis.push_path(in_bounds);
        if let Some(aligned) = aligned {
            analysis.push_path(aligned);
        }
        self.check_term_limit()?;
        let folded = self
            .analysis
            .as_ref()
            .expect("analysis present")
            .with_terms(|t| t.bv_value(value).cloned());
        if let Some(val) = folded {
            let expected = bound(machine, binding)?;
            if &word::bits_of(&val)? != expected {
                return Err("symbolic ROM constant differs from concrete result".into());
            }
            self.current_values_mut().remove(&binding.id);
        } else {
            self.current_values_mut().insert(binding.id, value);
        }
        Ok(true)
    }

    fn address(&mut self, machine: &Machine<'_>, operand: &Operand) -> Result<u64, String> {
        self.concretize(machine, operand)?;
        Ok(normalize_addr(
            self.config.sign_extend_addresses,
            concrete(machine, operand)?,
        ))
    }

    fn concretize(&mut self, machine: &Machine<'_>, operand: &Operand) -> Result<(), String> {
        if let Some(term) = symbol(self.current_values(), operand) {
            let concrete = concrete(machine, operand)?;
            let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
            let eq = analysis.with_terms_mut(|t| {
                let val = word::constant(t, concrete);
                t.eq(term, val)
            });
            analysis.push_path(eq);
            self.concretizations = self.concretizations.saturating_add(1);
            self.check_term_limit()?;
        }
        Ok(())
    }

    pub(super) fn concretize_address(
        &mut self,
        context: &Operand,
        target: &Operand,
        address: Address,
    ) -> Result<(), String> {
        let ctx_term = symbol(self.current_values(), context);
        let tgt_term = symbol(self.current_values(), target);
        if ctx_term.is_none() && tgt_term.is_none() {
            return Ok(());
        }
        let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
        let mut eqs = Vec::new();
        analysis.with_terms_mut(|t| {
            if let Some(ctx) = ctx_term {
                let w = t.width(ctx);
                let val = t.bv_u64(u64::from(address.context.0), w);
                eqs.push(t.eq(ctx, val));
            }
            if let Some(pc) = tgt_term {
                let w = t.width(pc);
                let val = t.bv_u64(address.pc, w);
                eqs.push(t.eq(pc, val));
            }
        });
        for eq in eqs {
            analysis.push_path(eq);
            self.concretizations = self.concretizations.saturating_add(1);
        }
        self.check_term_limit()?;
        Ok(())
    }

    fn read_ordered(
        &mut self,
        address: u64,
        access: Access,
        mask: &Bits,
        binding: Binding,
        machine: &Machine<'_>,
    ) -> Result<(), String> {
        let next = self.ordered_reads.entry((address, access)).or_default();
        let read = OrderedRead {
            address,
            access,
            occurrence: *next,
        };
        *next += 1;
        let bits = bound(machine, binding)?;
        let supplied = match self.inputs.ordered_reads.entry(read) {
            Entry::Occupied(entry) => {
                if entry.get() != bits {
                    return Err(format!(
                        "host did not supply selected ordered read {read:?}"
                    ));
                }
                true
            }
            Entry::Vacant(entry) => {
                entry.insert(bits.clone());
                false
            }
        };
        let term = self.fresh(Source::OrderedRead { read, supplied }, bits, Some(mask))?;
        self.current_values_mut().insert(binding.id, term);
        Ok(())
    }

    fn load(
        &mut self,
        address: u64,
        access: Access,
        binding: Binding,
        machine: &Machine<'_>,
    ) -> Result<(), String> {
        if self.expected.is_empty() {
            return Ok(());
        }
        let end = last_byte(address, access.width)?;
        let mut addresses = byte_addresses(address, end, access.endian).enumerate();
        let Some(first) = addresses.find(|(_, addr)| self.expected.contains_key(addr)) else {
            return Ok(());
        };
        let concrete = bound(machine, binding)?.clone();
        let mut byte_terms = Vec::with_capacity(usize::from(access.width.bits() / 8));
        for i in 0..first.0 {
            let obs = byte(&concrete, i);
            let term = self
                .ensure_analysis()
                .with_terms_mut(|t| t.bv_u64(u64::from(obs), 8));
            byte_terms.push(term);
        }
        for (i, addr) in std::iter::once(first).chain(addresses) {
            let observed = byte(&concrete, i);
            let term = if let Some(&expected) = self.expected.get(&addr) {
                if expected != observed {
                    return Err(format!("host RAM differs from shadow at {addr:#x}"));
                }
                if let Some(&existing) = self.bytes.get(&addr) {
                    existing
                } else {
                    let input = Bits::from_u64(Width::B8, u64::from(expected));
                    let sym = self.fresh(Source::Byte(addr), &input, None)?;
                    self.bytes.insert(addr, sym);
                    sym
                }
            } else {
                self.ensure_analysis()
                    .with_terms_mut(|t| t.bv_u64(u64::from(observed), 8))
            };
            byte_terms.push(term);
        }
        let word_term = self
            .ensure_analysis()
            .with_terms_mut(|t| concat_lsb_first(t, &byte_terms));
        self.check_term_limit()?;
        self.current_values_mut().insert(binding.id, word_term);
        Ok(())
    }

    fn store(
        &mut self,
        address: u64,
        access: Access,
        operand: &Operand,
        machine: &Machine<'_>,
    ) -> Result<(), String> {
        let end = last_byte(address, access.width)?;
        if let Some(term) = symbol(self.current_values(), operand) {
            let concrete = concrete(machine, operand)?.clone();
            let count = (end - address) as usize + 1;
            let extracted = self
                .analysis
                .as_mut()
                .ok_or("missing symbolic graph")?
                .with_terms_mut(|t| {
                    (0..count)
                        .map(|i| {
                            let b = t.extract(term, (i * 8 + 7) as u32, (i * 8) as u32);
                            let is_const = t.bv_value(b).is_some();
                            (b, is_const)
                        })
                        .collect::<Vec<_>>()
                });
            for (i, (addr, (b, is_const))) in byte_addresses(address, end, access.endian)
                .zip(extracted)
                .enumerate()
            {
                if is_const {
                    if self.expected.remove(&addr).is_some() {
                        self.bytes.remove(&addr);
                    }
                } else {
                    self.bytes.insert(addr, b);
                    self.expected.insert(addr, byte(&concrete, i));
                }
            }
            self.check_term_limit()?;
        } else if !self.expected.is_empty() {
            for addr in address..=end {
                if self.expected.remove(&addr).is_some() {
                    self.bytes.remove(&addr);
                }
            }
        }
        Ok(())
    }

    pub(super) fn branch(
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

    pub(super) fn enter(&mut self, function: &Function, edge: &Edge) {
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

    pub(super) fn dispatch(&mut self, context: &Operand, target: &Operand) {
        let values = self.current_values();
        let context = symbol(values, context);
        let target = symbol(values, target);
        if let Some(analysis) = &mut self.analysis
            && (context.is_some() || target.is_some())
        {
            analysis.dispatch = Some(Dispatch { context, target });
        }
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

    fn verify_consistency(
        &mut self,
        indirect_addr: Option<Address>,
        returns: &[(&Operand, &Bits)],
    ) -> Result<(), String> {
        let Some(analysis) = &self.analysis else {
            return Ok(());
        };
        if analysis.over_term_limit() {
            return Err("concolic solver term limit exceeded".into());
        }
        let seeds = &self.seeds;
        let path = &analysis.path;
        let dispatch = analysis.dispatch;
        let values = self.current_values();
        let ret_terms: Vec<(SmtTerm, BvVal)> = returns
            .iter()
            .filter_map(|(operand, bits)| symbol(values, operand).map(|term| (term, word::bv_of(bits))))
            .collect();
        let mut check_roots: Vec<SmtTerm> = Vec::with_capacity(path.len() + ret_terms.len() + 2);
        check_roots.extend_from_slice(path);
        if let Some(d) = dispatch {
            if let Some(c) = d.context {
                check_roots.push(c);
            }
            if let Some(p) = d.target {
                check_roots.push(p);
            }
        }
        for &(term, _) in &ret_terms {
            check_roots.push(term);
        }
        if check_roots.is_empty() {
            return Ok(());
        }
        // Evaluate concrete seed assignments without mutating or growing the term store,
        // so consistency checking is strictly bounded by `terms.len()`. Any root containing
        // unevaluated operators (e.g. `Kind::Fp`, arrays, UF) is counted explicitly so it
        // never masquerades as a verified consistency check or a sound `not_reached`.
        let (path_ok, dispatch_ok, ret_ok, unevaluated) = analysis.with_terms(|t| {
            let folded = eval_under_seeds(t, &check_roots, seeds);
            let mut idx = 0;
            let mut path_ok = true;
            let mut unevaluated = 0u64;
            for _ in path {
                match &folded[idx] {
                    Some(EvalVal::Bool(false)) => path_ok = false,
                    Some(_) => {}
                    None => unevaluated = unevaluated.saturating_add(1),
                }
                idx += 1;
            }
            let mut dispatch_ok = true;
            if let (Some(d), Some(observed)) = (dispatch, indirect_addr) {
                if d.context.is_some() {
                    match &folded[idx] {
                        Some(EvalVal::Bv(val)) if val.low_u64() as u32 != observed.context.0 => {
                            dispatch_ok = false;
                        }
                        Some(_) => {}
                        None => unevaluated = unevaluated.saturating_add(1),
                    }
                    idx += 1;
                }
                if d.target.is_some() {
                    match &folded[idx] {
                        Some(EvalVal::Bv(val)) if val.low_u64() != observed.pc => {
                            dispatch_ok = false;
                        }
                        Some(_) => {}
                        None => unevaluated = unevaluated.saturating_add(1),
                    }
                    idx += 1;
                }
            }
            let mut ret_ok = true;
            for (_, expected) in &ret_terms {
                match &folded[idx] {
                    Some(EvalVal::Bv(val)) if val != expected => ret_ok = false,
                    Some(_) => {}
                    None => unevaluated = unevaluated.saturating_add(1),
                }
                idx += 1;
            }
            (path_ok, dispatch_ok, ret_ok, unevaluated)
        });
        self.consistency_unevaluated = self.consistency_unevaluated.saturating_add(unevaluated);
        if !path_ok {
            return Err("symbolic path disagrees with concrete execution".into());
        }
        if !dispatch_ok {
            return Err("symbolic indirect target disagrees with concrete execution".into());
        }
        if !ret_ok {
            return Err("symbolic return disagrees with concrete execution".into());
        }
        Ok(())
    }
}

fn returns_of<'a>(exit: &'a Exit, operands: &'a [Operand]) -> Vec<(&'a Operand, &'a Bits)> {
    match exit {
        Exit::Return(bits) => operands.iter().zip(bits).collect(),
        Exit::IndirectJump(_) | Exit::Call(_) | Exit::Trap(_) => Vec::new(),
    }
}

fn concat_lsb_first(t: &mut Terms, bytes: &[SmtTerm]) -> SmtTerm {
    let mut iter = bytes.iter().rev().copied();
    let mut acc = iter.next().expect("nonempty byte access");
    for byte in iter {
        acc = t.concat(acc, byte);
    }
    acc
}

#[derive(Clone)]
enum EvalVal {
    Bool(bool),
    Bv(BvVal),
}

impl EvalVal {
    fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            Self::Bv(_) => None,
        }
    }

    fn as_bv(&self) -> Option<&BvVal> {
        match self {
            Self::Bv(v) => Some(v),
            Self::Bool(_) => None,
        }
    }
}

fn eval_under_seeds(
    terms: &Terms,
    roots: &[SmtTerm],
    seeds: &[(SmtTerm, SmtTerm)],
) -> Vec<Option<EvalVal>> {
    let mut memo: HashMap<SmtTerm, Option<EvalVal>> =
        HashMap::with_capacity(seeds.len() + roots.len());
    for &(var, val) in seeds {
        if let Some(b) = terms.bool_value(val) {
            memo.insert(var, Some(EvalVal::Bool(b)));
        } else if let Some(bv) = terms.bv_value(val) {
            memo.insert(var, Some(EvalVal::Bv(bv.clone())));
        }
    }
    let mut stack = Vec::new();
    for &root in roots {
        if memo.contains_key(&root) {
            continue;
        }
        stack.push((root, false));
        while let Some((node, ready)) = stack.pop() {
            if memo.contains_key(&node) {
                continue;
            }
            if !ready {
                stack.push((node, true));
                for &arg in terms.args(node).iter().rev() {
                    if !memo.contains_key(&arg) {
                        stack.push((arg, false));
                    }
                }
                continue;
            }
            let val = eval_node(terms, node, &memo);
            memo.insert(node, val);
        }
    }
    roots
        .iter()
        .map(|r| memo.get(r).cloned().flatten())
        .collect()
}

fn eval_node(
    terms: &Terms,
    node: SmtTerm,
    memo: &HashMap<SmtTerm, Option<EvalVal>>,
) -> Option<EvalVal> {
    use sat_smt::Kind;
    let args = terms.args(node);
    let bool_arg = |i: usize| memo.get(&args[i]).and_then(Option::as_ref)?.as_bool();
    let bv_arg = |i: usize| memo.get(&args[i]).and_then(Option::as_ref)?.as_bv();
    match terms.kind(node) {
        Kind::Bool(b) => Some(EvalVal::Bool(b)),
        Kind::Const(_) => terms.bv_value(node).cloned().map(EvalVal::Bv),
        Kind::Var(_) => None,
        Kind::Not => Some(EvalVal::Bool(!bool_arg(0)?)),
        Kind::And => {
            let mut unknown = false;
            for &a in args {
                match memo
                    .get(&a)
                    .and_then(Option::as_ref)
                    .and_then(EvalVal::as_bool)
                {
                    Some(false) => return Some(EvalVal::Bool(false)),
                    Some(true) => {}
                    None => unknown = true,
                }
            }
            (!unknown).then_some(EvalVal::Bool(true))
        }
        Kind::Or => {
            let mut unknown = false;
            for &a in args {
                match memo
                    .get(&a)
                    .and_then(Option::as_ref)
                    .and_then(EvalVal::as_bool)
                {
                    Some(true) => return Some(EvalVal::Bool(true)),
                    Some(false) => {}
                    None => unknown = true,
                }
            }
            (!unknown).then_some(EvalVal::Bool(false))
        }
        Kind::Xor => {
            let mut acc = false;
            for i in 0..args.len() {
                acc ^= bool_arg(i)?;
            }
            Some(EvalVal::Bool(acc))
        }
        Kind::Ite => {
            let cond = bool_arg(0)?;
            let branch = if cond { args[1] } else { args[2] };
            memo.get(&branch)?.clone()
        }
        Kind::Eq => {
            let a = memo.get(&args[0])?.as_ref()?;
            let b = memo.get(&args[1])?.as_ref()?;
            let eq = match (a, b) {
                (EvalVal::Bool(x), EvalVal::Bool(y)) => x == y,
                (EvalVal::Bv(x), EvalVal::Bv(y)) => x == y,
                (EvalVal::Bool(_), EvalVal::Bv(_)) | (EvalVal::Bv(_), EvalVal::Bool(_)) => {
                    return None;
                }
            };
            Some(EvalVal::Bool(eq))
        }
        Kind::BvNot => Some(EvalVal::Bv(bv_arg(0)?.not())),
        Kind::BvNeg => Some(EvalVal::Bv(bv_arg(0)?.neg())),
        Kind::BvAnd => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.and(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvOr => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.or(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvXor => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.xor(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvAdd => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.add(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvSub => Some(EvalVal::Bv(bv_arg(0)?.sub(bv_arg(1)?))),
        Kind::BvMul => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.mul(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::BvUdiv => Some(EvalVal::Bv(bv_arg(0)?.udiv(bv_arg(1)?))),
        Kind::BvUrem => Some(EvalVal::Bv(bv_arg(0)?.urem(bv_arg(1)?))),
        Kind::BvSdiv => Some(EvalVal::Bv(bv_arg(0)?.sdiv(bv_arg(1)?))),
        Kind::BvSrem => Some(EvalVal::Bv(bv_arg(0)?.srem(bv_arg(1)?))),
        Kind::BvSmod => Some(EvalVal::Bv(bv_arg(0)?.smod(bv_arg(1)?))),
        Kind::BvShl => Some(EvalVal::Bv(bv_arg(0)?.shl(bv_arg(1)?))),
        Kind::BvLshr => Some(EvalVal::Bv(bv_arg(0)?.lshr(bv_arg(1)?))),
        Kind::BvAshr => Some(EvalVal::Bv(bv_arg(0)?.ashr(bv_arg(1)?))),
        Kind::BvRol => Some(EvalVal::Bv(bv_arg(0)?.rotate_left(bv_arg(1)?))),
        Kind::BvRor => Some(EvalVal::Bv(bv_arg(0)?.rotate_right(bv_arg(1)?))),
        Kind::BvUlt => Some(EvalVal::Bool(bv_arg(0)?.ult(bv_arg(1)?))),
        Kind::BvSlt => Some(EvalVal::Bool(bv_arg(0)?.slt(bv_arg(1)?))),
        Kind::Extract { hi, lo } => Some(EvalVal::Bv(bv_arg(0)?.extract(hi, lo))),
        Kind::Concat => {
            let mut acc = bv_arg(0)?.clone();
            for i in 1..args.len() {
                acc = acc.concat(bv_arg(i)?);
            }
            Some(EvalVal::Bv(acc))
        }
        Kind::SignExt(extra) => Some(EvalVal::Bv(bv_arg(0)?.sign_extend(extra))),
        Kind::RomRead { rom, bytes, endian } => {
            let addr = bv_arg(0)?;
            let aw = addr.width();
            if aw > 64 {
                return None;
            }
            let mask = if aw == 64 { u64::MAX } else { (1u64 << aw) - 1 };
            let base = addr.low_u64() & mask;
            let table = terms.rom(rom);
            let mut raw = Vec::with_capacity(bytes as usize);
            for k in 0..u64::from(bytes) {
                raw.push(table.byte(base.wrapping_add(k) & mask));
            }
            if endian == sat_smt::Endian::Big {
                raw.reverse();
            }
            Some(EvalVal::Bv(BvVal::from_le_bytes(&raw, bytes * 8)))
        }
        Kind::Select
        | Kind::Store
        | Kind::ConstArray
        | Kind::RomArray { .. }
        | Kind::Apply(_)
        | Kind::Fp(_) => None,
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

fn byte(bits: &Bits, index: usize) -> u8 {
    match bits.as_biguint() {
        None => (bits.low_u64() >> (index * 8)) as u8,
        Some(value) => (0..8).fold(0, |acc, b| {
            acc | (u8::from(value.bit((index * 8 + b) as u64)) << b)
        }),
    }
}

fn byte_addresses(address: u64, end: u64, endian: Endian) -> impl Iterator<Item = u64> {
    let count = end - address;
    (0..=count).map(move |i| match endian {
        Endian::Little => address + i,
        Endian::Big => end - i,
    })
}
