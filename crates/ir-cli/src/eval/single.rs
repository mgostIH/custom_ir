//! CLI single-function evaluation delegating execution directly to `ir_sdk::eval`.

use ir_image::ImageBytes;
use ir_sdk::eval::{EvalBufferSpec, GuestEvalSpec, eval_image_ir, execute_eval};

use super::*;

#[derive(Default)]
pub(super) struct RunOptions<'a> {
    pub(super) captured: Option<(&'a ir_index::trace::Snapshot, bool)>,
    pub(super) inline: Option<standalone_eval::ImageIr<'a>>,
}

pub(super) fn inline_memory(pair: &str) -> Result<(u64, &str, usize), String> {
    let (addr, hex) = pair.split_once('=').ok_or("--mem expects ADDR=HEX")?;
    let start = image_bytes::parse_address(addr).ok_or("--mem expects a hexadecimal guest address")?;
    let len = hex_size(hex, "--mem bytes")?;
    if len == 0 {
        return Err("--mem requires nonempty hex bytes".into());
    }
    Ok((start, hex, len))
}

pub(crate) fn inline_memory_size(pair: &str) -> Result<usize, String> {
    inline_memory(pair).map(|(_, _, len)| len)
}

impl ValidatedSingle {
    pub(crate) fn evaluate(self, image: &Image, index: Option<&mut WorkspaceSession>) -> Result<Value, String> {
        single_run(image, index, self, RunOptions::default())
    }
}

pub(super) fn single_run(
    image: &Image,
    mut index: Option<&mut WorkspaceSession>,
    ValidatedSingle { options: opts, memory }: ValidatedSingle,
    options: RunOptions<'_>,
) -> Result<Value, String> {
    let RunOptions { captured, inline } = options;
    if let Some(index) = &index {
        image.check_index(index.header())?;
    }
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let mut cfg = guest.config(opts.max_steps, opts.assume_default_mxcsr, opts.include_initial_data)?;

    let mut registers = BTreeMap::new();
    let mut used = BTreeSet::new();
    apply_registers(&guest, &cfg, &mut registers, &opts, &mut used)?;

    let entry = if let Some((snapshot, explicit)) = captured {
        let raw = if matches!(image.bytes(), ImageBytes::Gba { .. }) {
            let t_bit = registers
                .get(&arch_common::registers::gba::T)
                .map(Bits::low_u64)
                .or_else(|| {
                    snapshot
                        .regs
                        .iter()
                        .find(|(k, _)| k.eq_ignore_ascii_case("t"))
                        .and_then(|(_, v)| Bits::parse(ir_core::ast::Width::B1, v).ok())
                        .map(|b| b.low_u64())
                });
            t_bit.map_or(snapshot.entry, |t| (snapshot.entry & !1) | t)
        } else {
            snapshot.entry
        };
        let entry = guest.captured_pc(raw)?;
        if explicit && guest.select(&opts.entry, index.as_deref_mut())? != entry {
            return Err("--entry does not match the captured snapshot entry".into());
        }
        entry
    } else {
        guest.select(&opts.entry, index.as_deref_mut())?
    };

    if captured.is_none()
        && !memory.is_empty()
        && let ImageBytes::N64(n64) = image.bytes()
        && index.is_some()
    {
        let regions: Vec<MemoryRegion> = memory
            .iter()
            .map(|r| {
                let len = r.bytes.len() as u64;
                let start = ir_index::GuestDataAddr::span(guest.abi, r.start, len)?.get();
                start
                    .checked_add(len)
                    .ok_or("memory region address overflows")?;
                Ok(MemoryRegion {
                    start,
                    bytes: r.bytes.clone(),
                    writable: true,
                    name: ANALYST_MEM.into(),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let mut sorted = regions;
        sorted.sort_unstable_by_key(|r| r.start);
        if sorted
            .windows(2)
            .any(|w| w[0].start.saturating_add(w[0].bytes.len() as u64) > w[1].start)
        {
            return Err("overlapping --mem regions".into());
        }
        check_boot_code(n64, entry, index.as_deref_mut(), &sorted)?;
    }

    let stop_at = resolve_stop_at(&guest, &opts, entry)?;
    let allocator = resolve_allocator(&guest, &opts, index)?;
    let buffers = resolve_buffers(&guest, &cfg, &opts, &mut used)?;
    let inspect_mem = opts
        .inspect_mem
        .iter()
        .map(|text| {
            let (reg, len) = inspect_spec(text)?;
            Ok((guest.register(reg)?.id, len))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let smt_concretize = opts
        .smt_concretize
        .as_deref()
        .map(|reg| guest.register(reg).map(|r| r.id))
        .transpose()?;

    let spec = GuestEvalSpec {
        entry,
        registers,
        memory: memory.into_iter().map(|r| (r.start, r.bytes)).collect(),
        buffers,
        inspect_mem,
        max_steps: opts.max_steps,
        assume_default_mxcsr: opts.assume_default_mxcsr,
        include_initial_data: opts.include_initial_data,
        stop_at,
        allocator,
        smt_concretize,
    };

    let result = if let Some(ir) = inline {
        let input = ir.prepare(&guest, entry, &mut cfg)?;
        eval_image_ir(image, spec, input).map_err(|e| e.to_string())?
    } else {
        execute_eval(image, spec, captured.map(|(snap, _)| snap)).map_err(|e| e.to_string())?
    };

    Ok(render::render_single_result(&guest, &result, captured.is_some()))
}

fn apply_registers(
    guest: &Guest<'_, '_>,
    cfg: &SandboxConfig,
    out: &mut BTreeMap<RegId, Bits>,
    opts: &SingleOptions,
    used: &mut BTreeSet<RegId>,
) -> Result<(), String> {
    let mut rflags_seen = false;
    let mut rflags_entry: Option<&Literal> = None;
    let mut deferred_flags: Vec<(RegDesc, &Literal)> = Vec::new();
    for (name, value) in &opts.regs {
        if guest.x86() && name.eq_ignore_ascii_case("rflags") {
            if rflags_seen {
                return Err("duplicate --reg rflags".into());
            }
            rflags_seen = true;
            rflags_entry = Some(value);
            continue;
        }
        if guest.x86()
            && let Some(idx) = parse_ymm_index(name)
        {
            let lo = guest.register(&format!("xmm{idx}"))?;
            let hi = guest.register(&format!("ymm{idx}h"))?;
            bind(cfg, used, lo)?;
            bind(cfg, used, hi)?;
            let width = ir_core::ast::Width::new(256).expect("256-bit ymm");
            let bits = match value {
                Literal::Text(text) => Bits::parse(width, text)?,
                Literal::Number(word) => Bits::from_u64(width, *word),
            };
            let bytes = bits.to_le_bytes();
            let half = ir_core::ast::Width::new(128).expect("128-bit xmm/ymm half");
            out.insert(lo.id, Bits::from_le_bytes(half, &bytes[..16]));
            out.insert(hi.id, Bits::from_le_bytes(half, &bytes[16..32]));
            continue;
        }
        let reg = guest.register(name)?;
        if guest.x86() && arch_common::registers::x86::FLAGS.iter().any(|&(id, _)| id == reg.id) {
            deferred_flags.push((reg, value));
            continue;
        }
        bind(cfg, used, reg)?;
        let bits = match value {
            Literal::Text(text) => Bits::parse(reg.width, text)?,
            Literal::Number(word) => number(reg, *word)?,
        };
        out.insert(reg.id, bits);
    }
    if let Some(value) = rflags_entry {
        if let Some((flag_reg, _)) = deferred_flags.first() {
            return Err(format!("--reg rflags conflicts with explicit --reg {}", flag_reg.name));
        }
        let flags = match value {
            Literal::Text(text) => Bits::parse(ir_core::ast::Width::B64, text)?.low_u64(),
            Literal::Number(word) => *word,
        };
        if (flags & !0x0cd5) != 0x0202 {
            return Err(format!(
                "unsupported RFLAGS value {flags:#x}: expected (flags & !0x0cd5) == 0x0202 (only CF/PF/AF/ZF/SF/DF/OF may vary; reserved bit 1 and IF=0x200 must match)"
            ));
        }
        for (flag_id, bit) in arch_common::registers::x86::FLAGS {
            if !used.insert(flag_id) {
                let flag_name = guest.reg_name(flag_id)?;
                return Err(format!("--reg rflags conflicts with explicit --reg {flag_name}"));
            }
            out.insert(
                flag_id,
                Bits::from_u64(ir_core::ast::Width::B1, (flags >> bit) & 1),
            );
        }
    } else {
        for (reg, value) in deferred_flags {
            bind(cfg, used, reg)?;
            let bits = match value {
                Literal::Text(text) => Bits::parse(reg.width, text)?,
                Literal::Number(word) => number(reg, *word)?,
            };
            out.insert(reg.id, bits);
        }
    }
    Ok(())
}

fn parse_ymm_index(name: &str) -> Option<u8> {
    let lower = name.to_ascii_lowercase();
    let lower = lower.strip_prefix('$').unwrap_or(&lower);
    let rest = lower.strip_prefix("ymm")?;
    if rest.is_empty() || rest.ends_with('h') || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    if rest.len() > 1 && rest.starts_with('0') {
        return None;
    }
    let idx: u8 = rest.parse().ok()?;
    (idx < 16).then_some(idx)
}

fn resolve_stop_at(
    guest: &Guest<'_, '_>,
    opts: &SingleOptions,
    entry: Address,
) -> Result<Option<Address>, String> {
    let Some(stop) = &opts.stop_at else {
        return Ok(None);
    };
    let (pc, context) = coordinate(stop)?;
    let addr = if matches!(guest.image.bytes(), ImageBytes::Gba { .. })
        && pc & 1 == 0
        && context.is_none()
    {
        let raw = if entry.context == arch_common::registers::gba::THUMB {
            pc | 1
        } else {
            pc
        };
        guest.code_pc(raw, None)?
    } else {
        guest.code_pc(pc, context)?
    };
    Ok(Some(addr))
}

type AllocatorEntries = (Vec<Address>, Vec<Address>);

fn resolve_allocator(
    guest: &Guest<'_, '_>,
    opts: &SingleOptions,
    mut index: Option<&mut WorkspaceSession>,
) -> Result<Option<AllocatorEntries>, String> {
    let Some(alloc) = &opts.alloc else {
        return Ok(None);
    };
    let alloc = guest.select(alloc, index.as_deref_mut())?;
    let free = opts
        .free
        .as_ref()
        .map(|free| guest.select(free, index))
        .transpose()?;
    Ok(Some((vec![alloc], free.into_iter().collect())))
}

fn resolve_buffers(
    guest: &Guest<'_, '_>,
    cfg: &SandboxConfig,
    opts: &SingleOptions,
    used: &mut BTreeSet<RegId>,
) -> Result<Vec<EvalBufferSpec>, String> {
    let mut out = Vec::with_capacity(opts.buffers.len());
    for (name, buffer) in &opts.buffers {
        let reg = guest.register(name)?;
        bind(cfg, used, reg)?;
        if !guest.abi.args.contains(&reg.id) {
            return Err(format!("{} is not an ABI integer argument register", reg.name));
        }
        let spec = buffer.spec(reg.name)?;
        out.push(EvalBufferSpec {
            reg: reg.id,
            name: spec.name,
            initial_bytes: spec.initial_bytes,
            size: spec.size,
            uninitialized: spec.uninitialized,
        });
    }
    out.sort_unstable_by_key(|b| b.reg);
    Ok(out)
}

fn bind(cfg: &SandboxConfig, used: &mut BTreeSet<RegId>, reg: RegDesc) -> Result<(), String> {
    if reg.id == cfg.sp_reg
        || Some(reg.id) == cfg.link_reg
        || Some(reg.id) == cfg.pc_reg
        || !used.insert(reg.id)
    {
        return Err(format!("conflicting or reserved input register {}", reg.name));
    }
    Ok(())
}

pub(super) fn number(reg: RegDesc, word: u64) -> Result<Bits, String> {
    if word
        .checked_shr(u32::from(reg.width.bits()))
        .is_some_and(|high| high != 0)
    {
        return Err(format!("value {word:#x} does not fit {} ({})", reg.name, reg.width));
    }
    Ok(Bits::from_u64(reg.width, word))
}
