//! Concolic exploration over guest images or standalone L1 IR using `ir-sat::concolic`.
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::time::Instant;

use ir_core::ast::{Bits, RegId, Width};
use ir_eval::memory::Ram;
use ir_sat::concolic::{Concolic, Config, Inputs, Limits, TargetGoal};
use serde_json::Value;

use crate::eval::{self, Guest};
use crate::format::TextFormat;
use crate::image_bytes::{Image, Options as ImageOptions};
use crate::standalone;

mod args;
mod host;
mod lift;
mod render;
mod seed;

pub(crate) use args::{
    MAX_GATES, MAX_INDIRECT_TARGETS, MAX_INLINE_DEPTH, MAX_RUNS, MAX_STEPS, MAX_SYM_RAM_REGIONS,
    MAX_SYM_REGS, MAX_TICKS, Request, Sink, USAGE, parse_mem_regions,
};
use args::{parse_args, parse_ir_reg_id, parse_literal_bits, parse_sym_ram};
use host::GuestLayout;
use lift::lift_program;
use render::{render_json, write_text};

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
    host::validate_memory_inputs(&sym_ram, &mem_regions)?;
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
            if pc.context.0 != 0 || matches!(image.bytes(), ir_image::ImageBytes::Gba { .. }) {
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
