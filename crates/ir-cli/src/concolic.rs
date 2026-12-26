//! Concolic exploration over guest images or standalone L1 IR using `ir-sat::concolic`.
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::PathBuf;
use std::time::Instant;

use ir_core::ast::{Bits, RegId, Width};
use ir_core::provenance::Address;
use ir_eval::memory::Ram;
use ir_sat::concolic::{Concolic, Config, Exploration, Inputs, Limits, TargetGoal};
use serde_json::{Value, json};

use crate::eval::{self, Guest, Literal};
use crate::format::TextFormat;
use crate::image_bytes::{self, Image, Options as ImageOptions};
use crate::standalone;

mod host;
mod seed;

use host::{GuestLayout, LiftedProgram, SymRamSpec, lift_program};

pub(crate) const MAX_SYM_REGS: usize = 16;
pub(crate) const MAX_SYM_RAM_REGIONS: usize = 16;
pub(crate) const MAX_INLINE_DEPTH: usize = 4;
pub(crate) const MAX_RUNS: usize = 1024;
pub(crate) const MAX_STEPS: usize = 100_000;
pub(crate) const MAX_TICKS: u64 = 200_000_000;
pub(crate) const MAX_GATES: usize = 2_000_000;
pub(crate) const MAX_INDIRECT_TARGETS: usize = 64;

pub(crate) const USAGE: &str = "\
Explore paths, indirect targets and traps concretely with sat-smt bitvectors.
Usage: custom-ir concolic IMAGE --symbol NAME|--entry ADDR [OPTIONS]
       custom-ir concolic --ir FILE.ir [OPTIONS]

Inputs (choose one):
  --ir FILE                  Standalone L1 IR function (symbolizes SSA parameters).
  --elf FILE | --pe FILE     x86-64 ELF64 or PE32+ image.
  --real [PATH]              GBA ROM or matched cartridge directory.
  --n64 PATH --entry 0xPC    N64 O32 ROM and boot code address.
  --base HEX                 Load base for PIE ELF or PE.
  --symbol NAME | --entry PC Entry function symbol or hexadecimal address.

Symbolic and concrete inputs:
  --sym-reg REG              Symbolize an entry architectural register (repeatable).
  --sym-ram ADDR:LEN         Symbolize writable byte RAM (repeatable, hex ADDR, decimal LEN).
  --reg REG=VAL              Fix an initial register (or seed a symbolic register).
  --mem ADDR=HEX             Map writable bytes (initializes --sym-ram if inside one).
  --include-initial-data     Map writable ELF/PE initial data as private RAM.
  --assume-default-mxcsr     Set default x86 MXCSR controls unless overridden.

Targets and budgets:
  --reach 0xPC|bbN           Steer toward a PC or block and stop on verified hit.
  --sink trap                Steer toward any trap (e.g. ud2 / TrapExit).
  --inline-depth N           Bounded interprocedural callee dispatch depth (0..=4, default 0).
  --max-runs N               Total attempted runs (1..=1024, default 64).
  --max-steps N              IR step fuel per run (1..=100000, default 10000).
  --max-ticks N              sat-smt tick budget per path analysis (default 20000000).
  --max-gates N              sat-smt gate budget per analyzed run (default 500000).
  --indirect-targets N       Max uncovered indirect targets per path (0..=64, default 16).

Output:
  --emit-seed FILE           Atomically save a verified witness compatible with eval --seed.
  --format text|json         Output format (default: text).";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Sink {
    Trap,
}

pub(crate) struct Request {
    pub(crate) entry: Option<Literal>,
    pub(crate) sym_regs: Vec<String>,
    pub(crate) sym_ram: Vec<String>,
    pub(crate) regs: Vec<(String, Literal)>,
    pub(crate) mem: Vec<String>,
    pub(crate) reach: Option<String>,
    pub(crate) sink: Option<Sink>,
    pub(crate) inline_depth: usize,
    pub(crate) max_runs: usize,
    pub(crate) max_steps: usize,
    pub(crate) max_ticks: u64,
    pub(crate) max_gates: usize,
    pub(crate) indirect_targets: usize,
    pub(crate) assume_default_mxcsr: bool,
    pub(crate) include_initial_data: bool,
    pub(crate) emit_seed: Option<PathBuf>,
    pub(crate) format: TextFormat,
}

impl Default for Request {
    fn default() -> Self {
        Self {
            entry: None,
            sym_regs: Vec::new(),
            sym_ram: Vec::new(),
            regs: Vec::new(),
            mem: Vec::new(),
            reach: None,
            sink: None,
            inline_depth: 0,
            max_runs: 64,
            max_steps: 10_000,
            max_ticks: 20_000_000,
            max_gates: 500_000,
            indirect_targets: 16,
            assume_default_mxcsr: false,
            include_initial_data: false,
            emit_seed: None,
            format: TextFormat::Text,
        }
    }
}

impl Request {
    pub(crate) fn validate(&self) -> Result<(), String> {
        if self.sym_regs.len() > MAX_SYM_REGS {
            return Err(format!("at most {MAX_SYM_REGS} --sym-reg flags allowed"));
        }
        if self.sym_ram.len() > MAX_SYM_RAM_REGIONS {
            return Err(format!("at most {MAX_SYM_RAM_REGIONS} --sym-ram flags allowed"));
        }
        if self.inline_depth > MAX_INLINE_DEPTH {
            return Err(format!("--inline-depth must be 0..={MAX_INLINE_DEPTH}"));
        }
        if !(1..=MAX_RUNS).contains(&self.max_runs) {
            return Err(format!("--max-runs must be 1..={MAX_RUNS}"));
        }
        if !(1..=MAX_STEPS).contains(&self.max_steps) {
            return Err(format!("--max-steps must be 1..={MAX_STEPS}"));
        }
        if !(1..=MAX_TICKS).contains(&self.max_ticks) {
            return Err(format!("--max-ticks must be 1..={MAX_TICKS}"));
        }
        if !(1..=MAX_GATES).contains(&self.max_gates) {
            return Err(format!("--max-gates must be 1..={MAX_GATES}"));
        }
        if self.indirect_targets > MAX_INDIRECT_TARGETS {
            return Err(format!("--indirect-targets must be 0..={MAX_INDIRECT_TARGETS}"));
        }
        if self.reach.is_some() && self.sink.is_some() {
            return Err("use either --reach or --sink, not both".into());
        }
        Ok(())
    }
}

pub(crate) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let (image_opts, ir_path, req) = parse_args(args)?;
    req.validate()?;
    let report = match (ir_path, image_opts.is_set()) {
        (Some(path), false) => {
            if req.entry.is_some() || req.emit_seed.is_some() {
                return Err("--entry and --emit-seed require a guest image".into());
            }
            let text = ir_core::io::read_file(path.as_ref(), standalone::MAX_INLINE_IR_BYTES)
                .map_err(|e| format!("{path}: {e}"))?;
            let text = String::from_utf8(text).map_err(|e| format!("{path}: {e}"))?;
            explore_ir(&text, &req)?
        }
        (None, true) => {
            let image = image_opts
                .load_bound(false, None)?
                .ok_or("missing guest image")?;
            explore_image(&image, &req)?
        }
        (Some(_), true) => return Err("--ir cannot be combined with a guest image".into()),
        (None, false) => return Err("supply --ir FILE or a guest image (--elf/--pe/--real/--n64)".into()),
    };
    match req.format {
        TextFormat::Json => {
            writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())
        }
        TextFormat::Text => write_text(out, &report),
    }
}

pub(crate) fn explore_ir(source: &str, req: &Request) -> Result<Value, String> {
    req.validate()?;
    if req.emit_seed.is_some() {
        return Err("--emit-seed requires a guest image".into());
    }
    let (function, _names) = standalone::inline(source)?;
    let mut params = BTreeSet::new();
    for i in 0..function.params.len() {
        params.insert(i);
    }
    let mut seed_params: Vec<Bits> = function
        .params
        .iter()
        .map(|p| Bits::from_u64(p.width, 0))
        .collect();
    let mut reg_widths: BTreeMap<RegId, Width> = BTreeMap::new();
    for block in &function.blocks {
        for inst in &block.insts {
            if let ir_core::ast::Op::ReadReg(id, width) | ir_core::ast::Op::WriteReg(id, width) =
                inst.op
            {
                if let Some(&prev) = reg_widths.get(&id)
                    && prev != width
                {
                    return Err(format!(
                        "standalone IR register r{} has conflicting widths {prev} and {width}",
                        id.0
                    ));
                }
                reg_widths.insert(id, width);
            }
        }
    }
    let mut registers = BTreeSet::new();
    for name in &req.sym_regs {
        registers.insert(parse_ir_reg_id(name)?);
    }
    let mut initial_regs: BTreeMap<RegId, Bits> = BTreeMap::new();
    let mut seed_regs: BTreeMap<RegId, Bits> = BTreeMap::new();
    for (name, lit) in &req.regs {
        if let Some(raw_idx) = name.strip_prefix('p')
            && !raw_idx.is_empty()
            && raw_idx.bytes().all(|b| b.is_ascii_digit())
        {
            let idx: usize = raw_idx
                .parse()
                .map_err(|_| format!("invalid parameter seed {name:?}"))?;
            if idx >= seed_params.len() {
                return Err(format!("parameter seed {name} out of range (0..{})", seed_params.len()));
            }
            let width = function.params[idx].width;
            seed_params[idx] = parse_literal_bits(width, lit)?;
            continue;
        }
        let id = parse_ir_reg_id(name)?;
        let width = reg_widths.get(&id).copied().unwrap_or(Width::B64);
        let bits = parse_literal_bits(width, lit)?;
        initial_regs.insert(id, bits.clone());
        if registers.contains(&id) {
            seed_regs.insert(id, bits);
        }
    }
    for &id in &registers {
        seed_regs.entry(id).or_insert_with(|| {
            let width = reg_widths.get(&id).copied().unwrap_or(Width::B64);
            let zero = Bits::from_u64(width, 0);
            initial_regs.entry(id).or_insert_with(|| zero.clone());
            zero
        });
    }
    let sym_ram = parse_sym_ram(&req.sym_ram)?;
    let mut mem_regions = parse_mem_regions(&req.mem)?;
    // Reject overlapping supplied `--mem` regions instead of letting order silently overwrite.
    let mut mem_spans: Vec<(u64, u64)> = mem_regions
        .iter()
        .filter(|(_, bytes)| !bytes.is_empty())
        .map(|(start, bytes)| {
            let end = start
                .checked_add((bytes.len() - 1) as u64)
                .ok_or("--mem range overflows address space")?;
            Ok((*start, end))
        })
        .collect::<Result<_, String>>()?;
    mem_spans.sort_unstable_by_key(|&(start, _)| start);
    for pair in mem_spans.windows(2) {
        if pair[0].1 >= pair[1].0 {
            return Err(format!(
                "overlapping --mem regions {:#x}..={:#x} and {:#x}..={:#x}",
                pair[0].0, pair[0].1, pair[1].0, pair[1].1
            ));
        }
    }
    // Declare both `--sym-ram` and fixed `--mem` in `Config.ram` so multi-byte loads spanning
    // adjacent symbolic and concrete bytes pass RAM bounds, while `Config.symbolic_ram` keeps
    // fixed `--mem` bytes concrete and immutable as inputs.
    let mut ram_ranges = Vec::new();
    let mut memory = BTreeMap::new();
    let mut fixed_mem = Vec::new();
    for spec in &sym_ram {
        let end = spec
            .start
            .checked_add((spec.len - 1) as u64)
            .ok_or("--sym-ram range overflows address space")?;
        ram_ranges.push(spec.start..=end);
        for i in 0..spec.len {
            memory.insert(spec.start + i as u64, 0u8);
        }
    }
    let mut all_ranges = ram_ranges.clone();
    for (start, bytes) in mem_regions.drain(..) {
        if bytes.is_empty() {
            continue;
        }
        let end = start
            .checked_add((bytes.len() - 1) as u64)
            .ok_or("--mem range overflows address space")?;
        let mut inside_sym = false;
        for range in &ram_ranges {
            let overlaps = start <= *range.end() && end >= *range.start();
            if overlaps {
                if *range.start() <= start && end <= *range.end() {
                    for (i, &b) in bytes.iter().enumerate() {
                        memory.insert(start + i as u64, b);
                    }
                    inside_sym = true;
                    break;
                }
                return Err(format!(
                    "--mem {start:#x}..={end:#x} partially overlaps --sym-ram {:#x}..={:#x}",
                    range.start(),
                    range.end()
                ));
            }
        }
        if !inside_sym {
            all_ranges.push(start..=end);
            fixed_mem.push((start, bytes));
        }
    }
    let standalone_ram_len = all_ranges
        .iter()
        .try_fold(0u64, |acc, r| r.end().checked_add(1).map(|end| acc.max(end)))
        .ok_or("standalone RAM range overflows address space")?;
    let standalone_ram_len = usize::try_from(standalone_ram_len)
        .ok()
        .filter(|&n| n <= 64 * 1024)
        .ok_or("standalone RAM exceeds 64 KiB")?;

    let config = Config {
        parameters: params,
        registers,
        ram: all_ranges,
        symbolic_ram: Some(ram_ranges),
        record_traps: true,
        ..Config::default()
    };
    let mut engine = Concolic::new(&function, config)?
        .with_solver_limits(req.max_ticks, req.max_gates);
    let target_label = if let Some(spec) = &req.reach {
        let id: u32 = spec
            .strip_prefix("bb")
            .ok_or("standalone --ir --reach accepts bbN")?
            .parse()
            .map_err(|_| format!("invalid block target {spec:?}"))?;
        if id as usize >= function.blocks.len() {
            return Err(format!("block bb{id} is out of range"));
        }
        engine = engine.with_target(TargetGoal::Block {
            function: None,
            block: ir_core::ast::BlockId(id),
        });
        Some(format!("bb{id}"))
    } else if matches!(req.sink, Some(Sink::Trap)) {
        engine = engine.with_target(TargetGoal::Trap);
        Some("trap".to_owned())
    } else {
        None
    };

    let seed = Inputs {
        params: seed_params,
        registers: seed_regs,
        memory,
        ..Inputs::default()
    };
    let limits = Limits {
        fuel: req.max_steps,
        runs: req.max_runs,
        indirect_targets: req.indirect_targets,
    };
    let start = Instant::now();
    struct StandaloneHost {
        ram: Ram,
        regs: BTreeMap<RegId, Bits>,
    }
    impl ir_eval::MachineEnv for StandaloneHost {
        fn event(&mut self, event: ir_eval::Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                ir_eval::Event::ReadReg(id, width) => match self.regs.get(&id) {
                    Some(val) if val.width() == width => Ok(Some(val.clone())),
                    Some(val) => Err(format!(
                        "register r{} width mismatch: expected {width}, got {}",
                        id.0,
                        val.width()
                    )),
                    None => Err(format!("uninitialized register r{} ({width})", id.0)),
                },
                ir_eval::Event::WriteReg(id, val) => {
                    self.regs.insert(id, val.clone());
                    Ok(None)
                }
                ir_eval::Event::Trap(_) | ir_eval::Event::Barrier(_) => Ok(None),
                other @ (ir_eval::Event::ReadMem(..)
                | ir_eval::Event::WriteMem(..)
                | ir_eval::Event::ReadInput(..)
                | ir_eval::Event::DeviceRead(..)
                | ir_eval::Event::DeviceWrite(..)) => self.ram.event(other),
            }
        }
    }
    let exploration = engine.explore(seed, limits, |inputs| {
        let mut ram = Ram {
            bytes: vec![0; standalone_ram_len],
            ..Ram::default()
        };
        for (start, bytes) in &fixed_mem {
            let idx = usize::try_from(*start).map_err(|_| "memory address overflow")?;
            let end = idx
                .checked_add(bytes.len())
                .filter(|&end| end <= ram.bytes.len())
                .ok_or("standalone fixed --mem exceeds 64 KiB")?;
            ram.bytes[idx..end].copy_from_slice(bytes);
        }
        for (&addr, &b) in &inputs.memory {
            let idx = usize::try_from(addr).map_err(|_| "memory address overflow")?;
            let cell = ram.bytes.get_mut(idx).ok_or("standalone RAM exceeds 64 KiB")?;
            *cell = b;
        }
        let mut regs = initial_regs.clone();
        for (&id, val) in &inputs.registers {
            regs.insert(id, val.clone());
        }
        Ok(StandaloneHost { ram, regs })
    })?;
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let branch_outcomes = function
        .blocks
        .iter()
        .filter(|b| matches!(b.term, ir_core::ast::Term::BranchIf { .. }))
        .count()
        * 2;
    Ok(render_json(
        None,
        None,
        target_label.as_deref(),
        &exploration,
        branch_outcomes,
        0,
        elapsed_ms,
        None,
    ))
}

pub(crate) fn explore_image(image: &Image, req: &Request) -> Result<Value, String> {
    req.validate()?;
    let entry_lit = req
        .entry
        .as_ref()
        .ok_or("guest concolic requires --symbol NAME or --entry ADDR")?;
    let elf = eval::cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let entry = guest.select(entry_lit, None)?;
    let cfg = guest.config(req.max_steps, req.assume_default_mxcsr, req.include_initial_data)?;

    let mut explicit_regs = BTreeMap::new();
    for (name, lit) in &req.regs {
        let reg = guest.register(name)?;
        if reg.id == cfg.sp_reg || Some(reg.id) == cfg.link_reg || Some(reg.id) == cfg.pc_reg {
            return Err(format!("conflicting or reserved input register {}", reg.name));
        }
        let bits = parse_literal_bits(reg.width, lit)?;
        if explicit_regs.insert(reg.id, bits).is_some() {
            return Err(format!("duplicate --reg {}", reg.name));
        }
    }
    let mut sym_regs = BTreeSet::new();
    for name in &req.sym_regs {
        let reg = guest.register(name)?;
        sym_regs.insert(reg.id);
    }
    let sym_ram = parse_sym_ram(&req.sym_ram)?;
    let mem_regions = parse_mem_regions(&req.mem)?;

    let layout = GuestLayout::build(
        &guest,
        entry,
        &cfg,
        explicit_regs,
        sym_regs,
        mem_regions,
        sym_ram,
        true,
    )?;
    let program = lift_program(image, &guest, entry, req.inline_depth)?;
    program.check_writable_code_overlap(&layout)?;
    let config = Config {
        registers: layout.sym_regs.clone(),
        ram: layout.ram_ranges.clone(),
        sign_extend_addresses: layout.sign_extended_pointers,
        record_traps: true,
        ..Config::default()
    };
    let mut engine = Concolic::new(&program.root.function, config)?
        .with_solver_limits(req.max_ticks, req.max_gates)
        .with_call_returns(program.call_returns.clone());
    // Expose immutable image spans (up to 4 MiB total) as `sat-smt` RomTables
    // so symbolically addressed table loads (jump tables / vtables) stay symbolic.
    let mut rom_budget = 4 * 1024 * 1024usize;
    let rom_regions: Vec<(u64, std::sync::Arc<[u8]>)> = layout
        .immutable
        .iter()
        .filter_map(|r| {
            rom_budget = rom_budget.checked_sub(r.bytes.len())?;
            Some((r.start, std::sync::Arc::from(r.bytes.as_slice())))
        })
        .collect();
    if !rom_regions.is_empty() {
        engine = engine.with_rom_regions(rom_regions)?;
    }
    if req.inline_depth > 0 {
        engine = engine.with_callees(&program.callees, req.inline_depth)?;
    }

    let mut target_label = None;
    if let Some(spec) = &req.reach {
        let (goal, label) = program.resolve_reach(&guest, spec)?;
        engine = engine.with_target(goal);
        target_label = Some(label);
    } else if matches!(req.sink, Some(Sink::Trap)) {
        engine = engine.with_target(TargetGoal::Trap);
        target_label = Some("trap".to_owned());
    }

    let seed_inputs = layout.seed_inputs();
    let limits = Limits {
        fuel: req.max_steps,
        runs: req.max_runs,
        indirect_targets: req.indirect_targets,
    };
    let start = Instant::now();
    let exploration = engine.explore(seed_inputs, limits, |inputs| layout.spawn(inputs))?;
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;

    let mut seed_written = None;
    if let Some(path) = &req.emit_seed {
        let win_idx = exploration
            .winning_run
            .ok_or("--emit-seed requires a reached --reach or --sink trap witness")?;
        let win = &exploration.runs[win_idx];
        let seed_target = if matches!(req.sink, Some(Sink::Trap)) {
            let trap = win.trap.ok_or("winning trap run missing trap site")?;
            let pc = program
                .pc_of_site(trap.function, trap.site)
                .ok_or("cannot map trap site back to guest PC for --emit-seed")?;
            if pc.context.0 != 0 {
                format!("{:#x}/ctx{}", pc.pc, pc.context.0)
            } else {
                format!("{:#x}", pc.pc)
            }
        } else {
            target_label
                .clone()
                .ok_or("--emit-seed requires --reach or --sink trap")?
        };
        let payload = seed::build_and_verify_seed(
            image,
            &guest,
            entry,
            &layout,
            &seed_target,
            &win.inputs,
            req.inline_depth,
            false,
            req.include_initial_data,
            req.max_steps,
        )?;
        seed::write_seed(path, &payload)?;
        seed_written = Some(path.display().to_string());
    }

    Ok(render_json(
        Some((&guest, &program)),
        Some(entry),
        target_label.as_deref(),
        &exploration,
        program.site_count_branches(),
        layout.undefined_flags_reads(),
        elapsed_ms,
        seed_written,
    ))
}

#[allow(clippy::too_many_arguments)]
fn render_json(
    machine: Option<(&Guest<'_, '_>, &LiftedProgram)>,
    entry: Option<Address>,
    target: Option<&str>,
    exploration: &Exploration,
    root_branch_outcomes: usize,
    undefined_flags_reads: u64,
    elapsed_ms: f64,
    seed_file: Option<String>,
) -> Value {
    let format_inputs = |inputs: &Inputs| -> Value {
        let regs: BTreeMap<String, String> = inputs
            .registers
            .iter()
            .map(|(&id, bits)| {
                let name = machine
                    .and_then(|(g, _)| g.reg_name(id).ok().map(str::to_owned))
                    .unwrap_or_else(|| format!("r{}", id.0));
                (name, format_bits(bits))
            })
            .collect();
        let params: Vec<String> = inputs.params.iter().map(format_bits).collect();
        let mem: BTreeMap<String, String> = inputs
            .memory
            .iter()
            .map(|(&addr, &byte)| (format!("{addr:#x}"), format!("{byte:02x}")))
            .collect();
        json!({"params": params, "registers": regs, "memory": mem})
    };

    let winner = exploration.winning_run.map(|idx| {
        let run = &exploration.runs[idx];
        let trap_pc = run
            .trap
            .and_then(|t| machine.and_then(|(_, p)| p.pc_of_site(t.function, t.site)))
            .map(|a| format!("{:#x}", a.pc));
        json!({
            "run_index": idx,
            "exit": format!("{:?}", run.exit),
            "trap_pc": trap_pc,
            "inputs": format_inputs(&run.inputs),
        })
    });

    let traps: Vec<Value> = exploration
        .coverage
        .traps
        .iter()
        .map(|trap| {
            let pc = machine
                .and_then(|(_, p)| p.pc_of_site(trap.function, trap.site))
                .map(|a| format!("{:#x}", a.pc));
            json!({"site": format!("{:?}", trap.site), "pc": pc, "reason": trap.reason.to_string()})
        })
        .collect();

    let indirect_targets: Vec<Value> = exploration
        .coverage
        .scoped_indirect
        .iter()
        .map(|(scope, ind)| {
            json!({
                "function": scope.map(|a| format!("{:#x}", a.pc)),
                "site": format!("{:?}", ind.site),
                "target": format!("{:#x}", ind.address.pc),
                "context": ind.address.context.0,
            })
        })
        .collect();

    let failures: Vec<Value> = exploration
        .failures
        .iter()
        .take(16)
        .map(|f| json!({"goal": format!("{:?}", f.candidate.goal), "error": f.error}))
        .collect();

    let s = exploration.solver_stats;
    let mut incomplete_reasons: Vec<&'static str> = Vec::new();
    if exploration.run_limit_reached {
        incomplete_reasons.push("run_limit_reached");
    }
    if !exploration.indirect_complete {
        incomplete_reasons.push("indirect_incomplete");
    }
    if s.clipped_queries > 0 {
        incomplete_reasons.push("solver_budget_clipped");
    }
    if !exploration.failures.is_empty() {
        incomplete_reasons.push("run_failures");
    }
    if exploration.coverage_pruned > 0 {
        incomplete_reasons.push("coverage_pruned");
    }
    if exploration.concretizations > 0 {
        incomplete_reasons.push("address_or_payload_concretized");
    }
    if exploration.fp_non_trapping_pins > 0 {
        incomplete_reasons.push("fp_non_trapping_assumed");
    }
    if exploration.fp_trap_exit_pruned > 0 {
        incomplete_reasons.push("fp_trap_exit_pruned");
    }
    if exploration.rom_table_restricted > 0 {
        incomplete_reasons.push("rom_table_restricted");
    }
    if exploration.rom_address_class_restricted > 0 {
        incomplete_reasons.push("rom_address_class_restricted");
    }
    if exploration.unimplemented_traps > 0 {
        incomplete_reasons.push("unimplemented_instruction_hit");
    }
    if undefined_flags_reads > 0 {
        incomplete_reasons.push("x86_undefined_flags_fixed_zero");
    }
    let verdict = if target.is_some() {
        if exploration.target_reached {
            "reached"
        } else if !incomplete_reasons.is_empty() {
            "unknown"
        } else {
            "not_reached"
        }
    } else {
        "explored"
    };

    json!({
        "verdict": verdict,
        "entry": entry.map(|a| format!("{:#x}", a.pc)),
        "target": target,
        "target_reached": exploration.target_reached,
        "runs": exploration.runs.len(),
        "failures_count": exploration.failures.len(),
        "failures": failures,
        "run_limit_reached": exploration.run_limit_reached,
        "indirect_complete": exploration.indirect_complete,
        "incomplete_reasons": incomplete_reasons,
        "coverage_pruned": exploration.coverage_pruned,
        "fp_trap_exit_pruned": exploration.fp_trap_exit_pruned,
        "rom_table_restricted": exploration.rom_table_restricted,
        "rom_address_class_restricted": exploration.rom_address_class_restricted,
        "unimplemented_traps": exploration.unimplemented_traps,
        "undefined_flags_reads": undefined_flags_reads,
        "concretizations": exploration.concretizations,
        "branches_covered": exploration.coverage.branches.len(),
        "scoped_branches_covered": exploration.coverage.total_branches(),
        "root_branch_outcomes": root_branch_outcomes,
        "indirect_targets": indirect_targets,
        "traps": traps,
        "winner": winner,
        "seed_file": seed_file,
        "elapsed_ms": elapsed_ms,
        "solver": {
            "queries": s.queries,
            "sat": s.sat,
            "unsat": s.unsat,
            "unknown": s.unknown,
            "clipped_queries": s.clipped_queries,
            "ticks": s.ticks,
            "gates": s.gates,
            "conflicts": s.conflicts,
            "decisions": s.decisions,
        },
    })
}

fn write_text(out: &mut impl Write, report: &Value) -> Result<(), String> {
    writeln!(
        out,
        "verdict: {} (runs: {}, failures: {}, branches: {}/{}, scoped: {}, indirect: {}, traps: {})",
        report["verdict"].as_str().unwrap_or("?"),
        report["runs"],
        report["failures_count"],
        report["branches_covered"],
        report["root_branch_outcomes"],
        report["scoped_branches_covered"],
        report["indirect_targets"].as_array().map_or(0, Vec::len),
        report["traps"].as_array().map_or(0, Vec::len),
    )
    .map_err(|e| e.to_string())?;
    if let Some(target) = report["target"].as_str() {
        writeln!(out, "target: {target} (reached: {})", report["target_reached"])
            .map_err(|e| e.to_string())?;
    }
    if let Some(reasons) = report["incomplete_reasons"].as_array()
        && !reasons.is_empty()
    {
        writeln!(out, "incomplete: {}", report["incomplete_reasons"]).map_err(|e| e.to_string())?;
    }
    if let Some(winner) = report["winner"].as_object() {
        writeln!(out, "winner: run #{} exit={}", winner["run_index"], winner["exit"])
            .map_err(|e| e.to_string())?;
        writeln!(out, "  inputs: {}", winner["inputs"]).map_err(|e| e.to_string())?;
    }
    if let Some(path) = report["seed_file"].as_str() {
        writeln!(out, "seed: {path}").map_err(|e| e.to_string())?;
    }
    let s = &report["solver"];
    writeln!(
        out,
        "solver: queries={} sat={} unsat={} unknown={} clipped={} ticks={} gates={} elapsed={:.2}ms",
        s["queries"],
        s["sat"],
        s["unsat"],
        s["unknown"],
        s["clipped_queries"],
        s["ticks"],
        s["gates"],
        report["elapsed_ms"].as_f64().unwrap_or(0.0),
    )
    .map_err(|e| e.to_string())
}

fn format_bits(bits: &Bits) -> String {
    if bits.width().bits() <= 64 {
        format!("{:#x}", bits.low_u64())
    } else {
        let mut s = String::from("0x");
        for b in bits.to_le_bytes().iter().rev() {
            s.push_str(&format!("{b:02x}"));
        }
        s
    }
}

fn parse_ir_reg_id(text: &str) -> Result<RegId, String> {
    let raw = text
        .strip_prefix("reg")
        .or_else(|| text.strip_prefix('r'))
        .unwrap_or(text);
    raw.parse::<u16>()
        .map(RegId)
        .map_err(|_| format!("invalid standalone register ID {text:?}; use N or rN"))
}

fn parse_literal_bits(width: Width, lit: &Literal) -> Result<Bits, String> {
    match lit {
        Literal::Text(s) => Bits::parse(width, s),
        Literal::Number(n) => {
            if width.bits() < 64 && (*n >> width.bits()) != 0 {
                return Err(format!("value {n:#x} does not fit width {width}"));
            }
            Ok(Bits::from_u64(width, *n))
        }
    }
}

fn parse_sym_ram(specs: &[String]) -> Result<Vec<SymRamSpec>, String> {
    let mut out = Vec::with_capacity(specs.len());
    let mut total = 0usize;
    for spec in specs {
        let (addr_s, len_s) = spec
            .split_once(':')
            .ok_or_else(|| format!("invalid --sym-ram {spec:?}; expected ADDR:LEN"))?;
        let start = image_bytes::parse_address(addr_s)
            .ok_or_else(|| format!("invalid --sym-ram address {addr_s:?}"))?;
        let len: usize = len_s
            .parse()
            .map_err(|_| format!("invalid --sym-ram length {len_s:?}"))?;
        if len == 0 || len > host::MAX_SYM_RAM_REGION {
            return Err(format!(
                "--sym-ram length must be 1..={}",
                host::MAX_SYM_RAM_REGION
            ));
        }
        total = total
            .checked_add(len)
            .filter(|&n| n <= host::MAX_SYM_RAM_TOTAL)
            .ok_or_else(|| format!("--sym-ram exceeds {} total bytes", host::MAX_SYM_RAM_TOTAL))?;
        start
            .checked_add((len - 1) as u64)
            .ok_or("--sym-ram range overflows address space")?;
        out.push(SymRamSpec { start, len });
    }
    Ok(out)
}

pub(super) fn parse_mem_regions(specs: &[String]) -> Result<Vec<(u64, Vec<u8>)>, String> {
    if specs.len() > eval::MAX_MEMORY_REGIONS {
        return Err(format!(
            "at most {} --mem regions are allowed",
            eval::MAX_MEMORY_REGIONS
        ));
    }
    let mut remaining = eval::MAX_MEMORY_BYTES;
    let mut out = Vec::with_capacity(specs.len());
    for spec in specs {
        let (addr_s, hex_s) = spec
            .split_once('=')
            .ok_or_else(|| format!("invalid --mem {spec:?}; expected ADDR=HEX"))?;
        let start = image_bytes::parse_address(addr_s)
            .ok_or_else(|| format!("invalid --mem address {addr_s:?}"))?;
        if hex_s.is_empty() || !hex_s.len().is_multiple_of(2) || !hex_s.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("invalid --mem hex bytes in {spec:?}"));
        }
        let byte_len = hex_s.len() / 2;
        remaining = remaining
            .checked_sub(byte_len)
            .ok_or("--mem exceeds the 1 MiB memory cap")?;
        start
            .checked_add((byte_len - 1) as u64)
            .ok_or("--mem range overflows address space")?;
        let bytes = hex_s
            .as_bytes()
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[hi, lo]| {
                let nib = |b: u8| char::from(b).to_digit(16).expect("validated hex") as u8;
                (nib(hi) << 4) | nib(lo)
            })
            .collect();
        out.push((start, bytes));
    }
    Ok(out)
}

fn parse_args(args: Vec<String>) -> Result<(ImageOptions, Option<String>, Request), String> {
    let mut image = ImageOptions::default();
    let mut ir_path = None;
    let mut req = Request::default();
    let mut it = args.into_iter().peekable();
    while let Some(arg) = it.next() {
        let next = |it: &mut std::iter::Peekable<std::vec::IntoIter<String>>, flag: &str| {
            it.next().ok_or_else(|| format!("missing value for {flag}"))
        };
        if image.take(&arg, &mut it)? {
            continue;
        }
        match arg.as_str() {
            "--ir" => {
                if ir_path.replace(next(&mut it, "--ir")?).is_some() {
                    return Err("duplicate --ir".into());
                }
            }
            "--symbol" | "--entry" => {
                let val = next(&mut it, &arg)?;
                if req.entry.replace(Literal::Text(val)).is_some() {
                    return Err("duplicate --symbol/--entry".into());
                }
            }
            "--sym-reg" => req.sym_regs.push(next(&mut it, "--sym-reg")?),
            "--sym-ram" => req.sym_ram.push(next(&mut it, "--sym-ram")?),
            "--reg" => {
                let spec = next(&mut it, "--reg")?;
                let (name, val) = spec
                    .split_once('=')
                    .ok_or_else(|| format!("invalid --reg {spec:?}; expected REG=VAL"))?;
                req.regs.push((name.to_owned(), Literal::Text(val.to_owned())));
            }
            "--mem" => req.mem.push(next(&mut it, "--mem")?),
            "--reach" => {
                if req.reach.replace(next(&mut it, "--reach")?).is_some() {
                    return Err("duplicate --reach".into());
                }
            }
            "--sink" => {
                let val = next(&mut it, "--sink")?;
                match val.as_str() {
                    "trap" => req.sink = Some(Sink::Trap),
                    other => return Err(format!("invalid --sink {other:?}; expected trap")),
                }
            }
            "--inline-depth" => {
                req.inline_depth = next(&mut it, "--inline-depth")?
                    .parse()
                    .map_err(|_| "invalid --inline-depth")?;
            }
            "--max-runs" => {
                req.max_runs = next(&mut it, "--max-runs")?
                    .parse()
                    .map_err(|_| "invalid --max-runs")?;
            }
            "--max-steps" => {
                req.max_steps = next(&mut it, "--max-steps")?
                    .parse()
                    .map_err(|_| "invalid --max-steps")?;
            }
            "--max-ticks" => {
                req.max_ticks = next(&mut it, "--max-ticks")?
                    .parse()
                    .map_err(|_| "invalid --max-ticks")?;
            }
            "--max-gates" => {
                req.max_gates = next(&mut it, "--max-gates")?
                    .parse()
                    .map_err(|_| "invalid --max-gates")?;
            }
            "--indirect-targets" => {
                req.indirect_targets = next(&mut it, "--indirect-targets")?
                    .parse()
                    .map_err(|_| "invalid --indirect-targets")?;
            }
            "--emit-seed" => {
                let val = next(&mut it, "--emit-seed")?;
                if req.emit_seed.replace(PathBuf::from(val)).is_some() {
                    return Err("duplicate --emit-seed".into());
                }
            }
            "--include-initial-data" => req.include_initial_data = true,
            "--assume-default-mxcsr" => req.assume_default_mxcsr = true,
            "--format" => {
                let val = next(&mut it, "--format")?;
                req.format = match val.as_str() {
                    "text" => TextFormat::Text,
                    "json" => TextFormat::Json,
                    other => return Err(format!("invalid --format {other:?}; use text or json")),
                };
            }
            other => return Err(format!("unknown option {other:?}")),
        }
    }
    Ok((image, ir_path, req))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_mem_regions_enforces_byte_region_and_address_caps() {
        let chunk_hex = "aa".repeat(32 * 1024);
        let huge: Vec<String> = (0..33u64)
            .map(|i| format!("{:#x}={chunk_hex}", 0x10_0000 + i * 32 * 1024))
            .collect();
        let err = parse_mem_regions(&huge).expect_err("expected >1 MiB rejection");
        assert!(err.contains("1 MiB"), "unexpected error: {err}");

        let many: Vec<String> = (0..257u64)
            .map(|i| format!("{:#x}=aa", 0x1000 + i))
            .collect();
        let err = parse_mem_regions(&many).expect_err("expected >256 regions rejection");
        assert!(err.contains("256"), "unexpected error: {err}");

        let err = parse_mem_regions(&["0xffffffffffffffff=aabb".to_owned()])
            .expect_err("expected address overflow rejection");
        assert!(err.contains("overflow"), "unexpected error: {err}");

        let err = parse_mem_regions(&["0x1000=".to_owned()])
            .expect_err("expected empty hex rejection");
        assert!(err.contains("hex"), "unexpected error: {err}");
    }
}
