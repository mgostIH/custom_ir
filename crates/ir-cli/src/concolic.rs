//! Concolic exploration over guest images or standalone L1 IR via `ir_sdk::concolic`.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;

use ir_core::ast::{Bits, BlockId, RegId, Width};
use ir_sdk::concolic::{
    ConcolicLimits, ConcolicTarget, GuestConcolicSpec, StandaloneConcolicSpec, execute_concolic,
    execute_concolic_ir,
};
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
        (None, false) => {
            return Err("supply --ir FILE or a guest image (--elf/--pe/--real/--n64)".into());
        }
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
    let mut sym_regs = BTreeSet::new();
    for name in &req.sym_regs {
        sym_regs.insert(parse_ir_reg_id(name)?);
    }
    let mut regs = BTreeMap::new();
    for (name, lit) in &req.regs {
        if let Some(raw_idx) = name.strip_prefix('p')
            && !raw_idx.is_empty()
            && raw_idx.bytes().all(|b| b.is_ascii_digit())
        {
            let idx: usize = raw_idx
                .parse()
                .map_err(|_| format!("invalid parameter seed {name:?}"))?;
            if idx >= seed_params.len() {
                return Err(format!(
                    "parameter seed {name} out of range (0..{})",
                    seed_params.len()
                ));
            }
            let width = function.params[idx].width;
            seed_params[idx] = parse_literal_bits(width, lit)?;
            continue;
        }
        let id = parse_ir_reg_id(name)?;
        let width = reg_widths.get(&id).copied().unwrap_or(Width::B64);
        regs.insert(id, parse_literal_bits(width, lit)?);
    }
    let sym_ram = parse_sym_ram(&req.sym_ram)?;
    let mem = parse_mem_regions(&req.mem)?;
    let target = if let Some(spec) = &req.reach {
        let id: u32 = spec
            .strip_prefix("bb")
            .ok_or("standalone --ir --reach accepts bbN")?
            .parse()
            .map_err(|_| format!("invalid block target {spec:?}"))?;
        if id as usize >= function.blocks.len() {
            return Err(format!("block bb{id} is out of range"));
        }
        Some(ConcolicTarget::Block(BlockId(id)))
    } else if matches!(req.sink, Some(Sink::Trap)) {
        Some(ConcolicTarget::Trap)
    } else {
        None
    };

    let spec = StandaloneConcolicSpec {
        sym_regs,
        sym_ram,
        seed_params,
        regs,
        mem,
        target,
        limits: ConcolicLimits {
            max_runs: req.max_runs,
            max_steps: req.max_steps,
            max_ticks: req.max_ticks,
            max_gates: req.max_gates,
            indirect_targets: req.indirect_targets,
        },
        verify_winner: true,
    };
    let report = execute_concolic_ir(&function, spec).map_err(|e| e.to_string())?;
    Ok(render_json(&report))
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

    let mut regs = BTreeMap::new();
    for (name, lit) in &req.regs {
        let reg = guest.register(name)?;
        if reg.id == cfg.sp_reg || Some(reg.id) == cfg.link_reg || Some(reg.id) == cfg.pc_reg {
            return Err(format!("conflicting or reserved input register {}", reg.name));
        }
        let bits = parse_literal_bits(reg.width, lit)?;
        if regs.insert(reg.id, bits).is_some() {
            return Err(format!("duplicate --reg {}", reg.name));
        }
    }
    let mut sym_regs = BTreeSet::new();
    for name in &req.sym_regs {
        let reg = guest.register(name)?;
        sym_regs.insert(reg.id);
    }
    let sym_ram = parse_sym_ram(&req.sym_ram)?;
    let mem = parse_mem_regions(&req.mem)?;

    let target = if let Some(spec) = &req.reach {
        if let Some(raw) = spec.strip_prefix("bb") {
            let id: u32 = raw
                .parse()
                .map_err(|_| format!("invalid block target {spec:?}"))?;
            Some(ConcolicTarget::Block(BlockId(id)))
        } else {
            let sel = ir_index::overlay::PcSelector::parse(spec)
                .ok_or_else(|| format!("invalid --reach target {spec:?}; use 0xPC or bbN"))?;
            Some(ConcolicTarget::Pc(guest.code_pc(sel.pc, sel.context)?))
        }
    } else if matches!(req.sink, Some(Sink::Trap)) {
        Some(ConcolicTarget::Trap)
    } else {
        None
    };

    // Pass `emit_seed` to the SDK so it builds and replay-verifies the seed before
    // publishing; validate against the CLI's strict `eval --seed` JSON schema if written.
    let spec = GuestConcolicSpec {
        entry,
        sym_regs,
        sym_ram,
        regs,
        mem,
        target,
        inline_depth: req.inline_depth,
        limits: ConcolicLimits {
            max_runs: req.max_runs,
            max_steps: req.max_steps,
            max_ticks: req.max_ticks,
            max_gates: req.max_gates,
            indirect_targets: req.indirect_targets,
        },
        assume_default_mxcsr: req.assume_default_mxcsr,
        include_initial_data: req.include_initial_data,
        emit_seed: req.emit_seed.clone(),
        verify_winner: true,
    };
    let report = execute_concolic(image, spec).map_err(|e| e.to_string())?;
    if let Some(verified_seed) = &report.verified_seed {
        seed::validate_emitted_seed(&verified_seed.to_json_value())?;
    }
    // Preserve explicit `/ctxN` label formatting when CLI callers passed a context suffix.
    let mut rendered = render_json(&report);
    if let Some(spec_str) = &req.reach
        && !spec_str.starts_with("bb")
        && let Some(sel) = ir_index::overlay::PcSelector::parse(spec_str)
        && sel.context.is_some()
        && let Ok(addr) = guest.code_pc(sel.pc, sel.context)
    {
        rendered["target"] = Value::String(format!("{:#x}/ctx{}", addr.pc, addr.context.0));
    }
    Ok(rendered)
}
