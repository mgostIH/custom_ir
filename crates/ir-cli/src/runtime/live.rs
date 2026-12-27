//! Linux x86-64 CLI runtime wrapper delegating execution and `diff-exec` to `ir-sdk::live::linux`.

use std::{path::Path, time::{Duration, Instant}};

use arch_common::Transfer;
use ir_core::{
    ast::{Endian, Operand, RegId, Term, Width},
    provenance::Address,
};
use ir_index::{WorkspaceSession, overlay::parse_address};
use ir_protocol::{
    AccessKind, AddrSpan, Coord, ImageContract, MemSpanQuery, ProbeMode, ProbeSpec, Projection,
    Recording, TransferKind, Trigger,
};
use ir_runtime::engines::{Comparison, find_divergence};
use ir_sdk::{
    live::{
        linux::{
            DiffAddrSpace, DiffMemSpan, ElfPlacementMode, LinuxDiffConfig, StderrPolicy,
            build_elf_contract, collect_linux_recording, linux_diff_exec, validate_linux_arguments,
        },
        session::parse_reg_name,
    },
    program::Program,
    target::Elf64,
};
use object::{Object, ObjectSymbol};

use super::{
    DiffArgs, DiffRun, DivergeRun, LiveImage, MAX_CHASE_DEPTH, MAX_EVENTS, MAX_PROBES, MAX_SPANS,
    MAX_STACK_BYTES, MAX_STEPS, MAX_TIMEOUT_MS, ObserveArgs, ProbePlanOptions, bounded, process,
};
use crate::{image_bytes::validate_selector, inspect::executable::elf_symbol, target::BoundTarget};

fn timeout(value: Option<u64>) -> Result<Duration, String> {
    bounded(value, 5000, MAX_TIMEOUT_MS, "timeout_ms").map(Duration::from_millis)
}

fn validate_arguments(args: &[String]) -> Result<(), String> {
    validate_linux_arguments(args).map_err(|e| e.to_string())
}

fn runtime_error(error: ir_protocol::RuntimeError) -> String {
    error.to_string()
}

fn reg(name: &str) -> Result<RegId, String> {
    parse_reg_name(arch_common::MachineTarget::X86_SYSV, name).map_err(|e| e.to_string())
}

fn magnitude(s: &str) -> Option<u64> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        s.parse().ok()
    }
}

fn displacement(s: &str) -> Option<i64> {
    let (negative, s) = s
        .strip_prefix('-')
        .map_or((false, s.trim_start_matches('+')), |rest| (true, rest));
    let n = magnitude(s)?;
    i64::try_from(if negative { -i128::from(n) } else { i128::from(n) }).ok()
}

fn reg_relative(s: &str) -> Result<(RegId, i64), String> {
    let (name, offset) = s.split_at(s.find(['+', '-']).unwrap_or(s.len()));
    Ok((
        reg(name)?,
        if offset.is_empty() {
            0
        } else {
            displacement(offset).ok_or_else(|| format!("invalid register offset {offset:?}"))?
        },
    ))
}

fn sized(s: &str) -> Result<(&str, u32), String> {
    let (base, len) = s
        .rsplit_once(':')
        .ok_or_else(|| format!("expected ADDRESS:LENGTH: {s:?}"))?;
    let len = magnitude(len)
        .and_then(|n| u32::try_from(n).ok())
        .filter(|&n| n != 0)
        .ok_or_else(|| {
            format!("invalid memory length {len:?}; expected a positive byte count in decimal or 0x hex")
        })?;
    Ok((base, len))
}

struct Image<'a> {
    input: LiveImage<'a>,
    program: Program<Elf64>,
    file: object::File<'a>,
    expected: ImageContract,
}

impl<'a> Image<'a> {
    fn new(input: LiveImage<'a>) -> Result<Self, String> {
        let target = input.target.as_analysis();
        let bytes = target.bytes();
        let file = object::File::parse(bytes).map_err(|e| e.to_string())?;
        let program = Program::<Elf64>::from_elf_bytes(bytes.to_vec()).map_err(|e| e.to_string())?;
        let expected = build_elf_contract(&program).map_err(|e| e.to_string())?;
        Ok(Self {
            input,
            program,
            file,
            expected,
        })
    }

    fn numeric(&self, name: &str) -> Result<Option<u64>, String> {
        if let Some(hex) = name.strip_prefix("static@") {
            let addr = parse_address(hex).ok_or("static@ expects a hexadecimal address")?;
            return addr
                .checked_sub(self.input.elf.base)
                .map(Some)
                .ok_or_else(|| "address precedes the analysis load base".into());
        }
        Ok(parse_address(name).filter(|_| name.as_bytes().first().is_some_and(u8::is_ascii_digit)))
    }

    fn module_addr(
        &self,
        selector: &str,
        index: Option<&mut WorkspaceSession>,
        data: bool,
    ) -> Result<u64, String> {
        validate_selector(selector)?;
        let (name, offset) = selector
            .rsplit_once('+')
            .and_then(|(name, off)| displacement(off).map(|off| (name, off)))
            .unwrap_or((selector, 0));
        let addr = if let Some(addr) = self.numeric(name)? {
            addr
        } else if data {
            let candidates = || {
                self.file
                    .symbols()
                    .chain(self.file.dynamic_symbols())
                    .filter(ObjectSymbol::is_definition)
            };
            let mut exact = candidates()
                .filter(|s| s.name().ok() == Some(name))
                .map(|s| s.address());
            let mut partial = candidates()
                .filter(|s| s.name().is_ok_and(|s| s.contains(name)))
                .map(|s| s.address());
            if let Some(addr) = exact.next() {
                if exact.any(|other| other != addr) {
                    return Err(format!("ambiguous ELF symbol {name:?}"));
                }
                addr
            } else if let Some(addr) = partial.next() {
                if partial.any(|other| other != addr) {
                    return Err(format!("ambiguous ELF symbol {name:?}"));
                }
                addr
            } else {
                let missing = || format!("no defined ELF symbol named or containing {name:?}");
                let session = index.ok_or_else(missing)?;
                Self::index_symbol(name, session)
                    .map_err(|error| format!("{}; {error}", missing()))?
            }
        } else {
            self.symbol(name, index)?
        };
        addr.checked_add_signed(offset)
            .ok_or_else(|| format!("address offset overflows: {selector:?}"))
    }

    fn symbol(&self, name: &str, index: Option<&mut WorkspaceSession>) -> Result<u64, String> {
        match elf_symbol(self.input.elf, name) {
            Ok(at) => at
                .pc
                .checked_sub(self.input.elf.base)
                .ok_or_else(|| "symbol precedes the analysis load base".into()),
            Err(error) => Self::index_symbol(name, index.ok_or(error)?),
        }
    }

    fn index_symbol(name: &str, session: &mut WorkspaceSession) -> Result<u64, String> {
        let base = session.header().semantic_contract.placement.load_base();
        let at = ir_workbench::coord_from_pc(session.select_entry(name, None)?);
        at.addr
            .checked_sub(base)
            .filter(|_| at.context == arch_common::registers::x86::LONG.0)
            .ok_or_else(|| format!("not an ELF coordinate: {}:{:#x}", at.context, at.addr))
    }

    fn machine_transfer(&self, at: Coord) -> Result<Option<TransferKind>, String> {
        let elf = self.input.elf;
        let pc = elf.base.checked_add(at.addr).ok_or("transfer address overflows")?;
        let address = Address { pc, ..at.into() };
        let unit = elf
            .decode(address, None, &arch_x86::X86)?
            .ok_or_else(|| format!("no instruction at transfer site {:#x}", at.addr))?;
        Ok(match unit.exits.transfer {
            Transfer::DirectCall(_) => Some(TransferKind::DirectCall),
            Transfer::ComputedCall(_) => Some(TransferKind::IndirectCall),
            Transfer::Jump
                if unit.function.blocks.iter().any(|b| {
                    matches!(b.term, Term::IndirectJump { target: Operand::Value(_), .. })
                }) =>
            {
                Some(TransferKind::IndirectJump)
            }
            Transfer::Jump | Transfer::Other => None,
        })
    }
}

fn watch(image: &Image<'_>, s: &str, index: Option<&mut WorkspaceSession>) -> Result<ProbeSpec, String> {
    let (s, access) = if let Some(s) = s.strip_suffix(":rw") {
        (s, AccessKind::ReadWrite)
    } else {
        (s.strip_suffix(":w").unwrap_or(s), AccessKind::Write)
    };
    let (addr, len) = sized(s)?;
    let start = image.module_addr(addr, index, true)?;
    let span = AddrSpan::new(start, u64::from(len)).map_err(runtime_error)?;
    Ok(ProbeSpec {
        trigger: Trigger::MemAccess { span, access },
        projections: vec![Projection::WriteDelta],
        mode: ProbeMode::Stream,
    })
}

fn is_known_modifier(token: &str) -> bool {
    matches!(token, "jump" | "direct" | "call")
        || token.starts_with("regs=")
        || token.starts_with("vptr=")
}

fn split_probe_modifiers(s: &str) -> (&str, Vec<&str>) {
    let mut parts = Vec::new();
    let mut end = s.len();
    while let Some(pos) = s[..end].rfind(':') {
        let candidate = &s[pos + 1..end];
        if !is_known_modifier(candidate) {
            break;
        }
        parts.push(candidate);
        end = pos;
    }
    parts.reverse();
    (&s[..end], parts)
}

fn spec(image: &Image<'_>, s: &str, index: Option<&mut WorkspaceSession>) -> Result<ProbeSpec, String> {
    let (kind, rest) = s.split_once(':').ok_or_else(|| {
        format!("invalid probe {s:?}; expected exec:SEL, call:SEL, transfer:SEL or watch:ADDR:LEN")
    })?;
    if kind == "watch" {
        return watch(image, rest, index);
    }
    let (selector, modifiers) = split_probe_modifiers(rest);
    if selector.is_empty() {
        return Err(format!("probe requires a non-empty selector: {s:?}"));
    }
    let mut regs_spec = None;
    let mut vptr_spec = None;
    let mut transfer_kind = None;
    for modifier in modifiers {
        match kind {
            "exec" | "call" => {
                if let Some(regs) = modifier.strip_prefix("regs=") {
                    if regs_spec.replace(regs).is_some() {
                        return Err(format!("duplicate :regs= modifier on probe {s:?}"));
                    }
                } else {
                    return Err(format!(
                        "unsupported modifier ':{modifier}' on {kind}: probe {s:?}"
                    ));
                }
            }
            "transfer" => {
                let parsed_kind = match modifier {
                    "jump" => Some(TransferKind::IndirectJump),
                    "direct" => Some(TransferKind::DirectCall),
                    "call" => Some(TransferKind::IndirectCall),
                    _ => None,
                };
                if let Some(k) = parsed_kind {
                    if transfer_kind.replace(k).is_some() {
                        return Err(format!(
                            "duplicate transfer kind modifier ':{modifier}' on probe {s:?}"
                        ));
                    }
                } else if let Some(vp) = modifier.strip_prefix("vptr=") {
                    if vptr_spec.replace(vp).is_some() {
                        return Err(format!("duplicate :vptr= modifier on probe {s:?}"));
                    }
                } else {
                    return Err(format!(
                        "unsupported modifier ':{modifier}' on transfer: probe {s:?}"
                    ));
                }
            }
            _ => {
                return Err(format!(
                    "unknown probe kind {kind:?}; expected exec, call, transfer or watch"
                ));
            }
        }
    }
    let at = Coord {
        context: 0,
        addr: image.module_addr(selector, index, false)?,
    };
    let mut projections = Vec::new();
    let trigger = match kind {
        "exec" | "call" => {
            if let Some(regs) = regs_spec {
                projections.push(Projection::Regs(
                    regs.split(',').map(reg).collect::<Result<_, _>>()?,
                ));
            }
            if kind == "call" {
                if !matches!(
                    image.machine_transfer(at)?,
                    Some(TransferKind::DirectCall | TransferKind::IndirectCall)
                ) {
                    return Err(format!(
                        "call: requires a call instruction site; {:#x} is not a call. Use exec: for a function entry",
                        at.addr
                    ));
                }
                Trigger::CallBoundary(at)
            } else {
                Trigger::Exec(at)
            }
        }
        "transfer" => {
            let actual = image
                .machine_transfer(at)?
                .ok_or_else(|| format!("expected a call or indirect jump at {:#x}", at.addr))?;
            if transfer_kind.is_some_and(|expected| actual != expected) {
                return Err(format!(
                    "transfer at {:#x} is {actual:?}, not {:?}",
                    at.addr,
                    transfer_kind.expect("requested kind")
                ));
            }
            let mut spec = ProbeSpec::transfer(at, actual);
            if let Some(expr) = vptr_spec {
                let (reg, offset) = reg_relative(expr)?;
                spec.projections.push(Projection::ReceiverVptr {
                    reg,
                    offset,
                    vptr_offset: Some(0),
                });
            }
            return Ok(spec);
        }
        _ => {
            return Err(format!(
                "unknown probe kind {kind:?}; expected exec, call, transfer or watch"
            ));
        }
    };
    Ok(ProbeSpec {
        trigger,
        projections,
        mode: ProbeMode::Stream,
    })
}

fn append_plan(
    image: &Image<'_>,
    session: &mut WorkspaceSession,
    open_only: bool,
    specs: &mut Vec<ProbeSpec>,
) -> Result<(), String> {
    let offset = session.header().semantic_contract.placement.load_base();
    let options = ProbePlanOptions {
        include_corroborated_sites: !open_only,
        ..Default::default()
    };
    let mut sites: Vec<_> = options
        .transfer_sites(session.report_snapshot()?)
        .map(|(_, at, _)| at)
        .collect();
    sites.sort_unstable();
    sites.dedup();
    for mut at in sites {
        at.addr = at
            .addr
            .checked_sub(offset)
            .ok_or("probe plan address precedes index load base")?;
        let Some(kind) = image.machine_transfer(at)? else {
            continue;
        };
        let spec = ProbeSpec::transfer(at, kind);
        if !specs.contains(&spec) {
            specs.push(spec);
            if specs.len() == MAX_PROBES {
                break;
            }
        }
    }
    Ok(())
}

fn observation_specs(
    image: &Image<'_>,
    mut index: Option<&mut WorkspaceSession>,
    options: ObserveArgs,
) -> Result<(Vec<ProbeSpec>, usize, Duration), String> {
    let ObserveArgs {
        plan_open,
        plan_all,
        probes,
        watches,
        max_events,
        timeout_ms,
    } = options;
    let cap = bounded(max_events, MAX_EVENTS, MAX_EVENTS, "max_events")?;
    let duration = timeout(timeout_ms)?;
    if plan_open && plan_all {
        return Err("supply only one plan_open or plan_all".into());
    }
    let count = probes.len().saturating_add(watches.len());
    if count > MAX_PROBES {
        return Err(format!(
            "requested {count} explicit probes and watches; the combined limit is {MAX_PROBES}"
        ));
    }
    if let Some(session) = index.as_ref() {
        let target = image.input.target.as_analysis();
        BoundTarget::check_index(target.profile(), target.digest(), None, session.header())
            .map_err(|_| "runtime index does not match the ELF image or architecture")?;
    }
    let mut specs = Vec::new();
    for input in probes {
        specs.push(spec(image, &input, index.as_deref_mut())?);
    }
    for input in watches {
        specs.push(watch(image, &input, index.as_deref_mut())?);
    }
    if plan_open || plan_all {
        let session = index.ok_or(
            "probe planning requires a matching index; supply --index INDEX or specify probes explicitly",
        )?;
        if specs.len() < MAX_PROBES {
            append_plan(image, session, plan_open, &mut specs)?;
        }
    }
    for p in &specs {
        p.validate_for_arch(image.expected.target).map_err(runtime_error)?;
    }
    Ok((specs, cap, duration))
}

fn collect(
    image: &Image<'_>,
    adapter: &Path,
    specs: &[ProbeSpec],
    args: &[String],
    cap: usize,
    deadline: Instant,
) -> Result<Recording, String> {
    collect_linux_recording(
        image.input.path,
        &image.expected,
        if image.input.elf.pie {
            ElfPlacementMode::Pie
        } else {
            ElfPlacementMode::Fixed
        },
        adapter,
        specs,
        args,
        cap,
        deadline,
        if image.input.forward_stderr {
            StderrPolicy::Forward
        } else {
            StderrPolicy::Suppress
        },
    )
    .map_err(|e| e.to_string())
}

pub(crate) fn probe(
    input: LiveImage<'_>,
    index: Option<&mut WorkspaceSession>,
    options: ObserveArgs,
    args: &[String],
    adapter: Option<&Path>,
) -> Result<Recording, String> {
    let start = Instant::now();
    validate_arguments(args)?;
    let image = Image::new(input)?;
    let (specs, cap, duration) = observation_specs(&image, index, options)?;
    let deadline = start + duration;
    let adapter = process::locate(adapter)?;
    collect(&image, &adapter, &specs, args, cap, deadline)
}

pub(crate) fn diverge(
    input: LiveImage<'_>,
    index: Option<&mut WorkspaceSession>,
    options: ObserveArgs,
    a: &[String],
    b: &[String],
    adapter: Option<&Path>,
) -> Result<DivergeRun, String> {
    let start = Instant::now();
    validate_arguments(a)?;
    validate_arguments(b)?;
    let image = Image::new(input)?;
    let (specs, cap, duration) = observation_specs(&image, index, options)?;
    if specs.is_empty() {
        return Err(
            "Linux diverge requires at least one probe, watch or nonempty index plan; try --probe exec:main on a program with a main symbol".into(),
        );
    }
    let deadline = start + duration;
    let adapter = process::locate(adapter)?;
    let a = collect(&image, &adapter, &specs, a, cap, deadline)
        .map_err(|e| format!("diverge run A failed: {e}"))?;
    let b = collect(&image, &adapter, &specs, b, cap, deadline)
        .map_err(|e| format!("diverge run A finished but run B failed: {e}"))?;
    let divergence = match find_divergence(&a, &b) {
        Comparison::Diverged(d) => Some(d),
        Comparison::Equal => None,
        Comparison::Inconclusive(reason) => {
            return Err(format!(
                "diverge is inconclusive: {reason:?} reached before a difference was established; narrow the probes or increase the event limit"
            ));
        }
    };
    let (events_a, events_b) = (a.events.len(), b.events.len());
    let event_a = divergence
        .and_then(|d| d.raw_index_a)
        .and_then(|i| a.events.into_iter().nth(i));
    let event_b = divergence
        .and_then(|d| d.raw_index_b)
        .and_then(|i| b.events.into_iter().nth(i));
    Ok(DivergeRun {
        arch: a.contract.target,
        divergence,
        events_a,
        events_b,
        event_a,
        event_b,
        stop_a: a.stop,
        stop_b: b.stop,
    })
}

pub(crate) fn diff(
    input: LiveImage<'_>,
    options: DiffArgs,
    adapter: Option<&Path>,
) -> Result<DiffRun, String> {
    let DiffArgs {
        symbol,
        entry,
        mem_span,
        mem_abs,
        stack_bytes,
        max_steps,
        timeout_ms,
        chase_depth,
        args,
    } = options;
    validate_arguments(&args)?;
    let image = Image::new(input)?;
    let addr = match (symbol, entry) {
        (Some(name), None) => {
            validate_selector(&name)?;
            image.symbol(&name, None)?
        }
        (None, Some(hex)) => image.numeric(&hex)?.ok_or(
            "--entry expects a link-time hexadecimal address such as 0x401000 or static@HEX with the analysis base",
        )?,
        _ => return Err("diff-exec requires exactly one --symbol or --entry".into()),
    };
    let duration = timeout(timeout_ms)?;
    let fuel = bounded(max_steps, 100_000, MAX_STEPS, "max_steps")?;
    let stack_bytes = bounded(stack_bytes, 4096, MAX_STACK_BYTES, "stack_bytes")?;
    if mem_span.len() + mem_abs.len() > MAX_SPANS {
        return Err(format!("at most {MAX_SPANS} explicit memory spans"));
    }
    let mut entry_mem_spans = Vec::new();
    for span in mem_span {
        let (s, len) = sized(&span)?;
        let (reg, offset) = reg_relative(s)?;
        entry_mem_spans.push(MemSpanQuery::RegRelative { reg, offset, len });
    }
    if chase_depth.is_some() {
        let depth = bounded(chase_depth, 1, MAX_CHASE_DEPTH, "chase_depth")?;
        entry_mem_spans.push(MemSpanQuery::PointerChase {
            reg: RegId(7),
            offsets: vec![0; depth],
            mode: ir_protocol::ChaseMode::ReadablePrefix,
            node_len: 64,
            width: Width::B64,
            endian: Endian::Little,
            offset: 0,
            len: 64,
        });
    }
    let final_mem_spans = mem_abs
        .iter()
        .map(|s| {
            let (addr, len) = sized(s)?;
            let (addr, addr_space) = match parse_address(addr) {
                Some(addr) => (addr, DiffAddrSpace::Absolute),
                None => (image.module_addr(addr, None, true)?, DiffAddrSpace::ModuleRelative),
            };
            Ok(DiffMemSpan {
                addr,
                len: u64::from(len),
                addr_space,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let cfg = LinuxDiffConfig {
        entry_offset: addr,
        args,
        entry_mem_spans,
        final_mem_spans,
        stack_bytes,
        max_steps: fuel,
        timeout_ms: u64::try_from(duration.as_millis()).unwrap_or(MAX_TIMEOUT_MS),
        adapter: adapter.map(Path::to_path_buf),
        forward_stderr: image.input.forward_stderr,
    };
    let outcome = linux_diff_exec(&image.program, image.input.path, &cfg).map_err(|e| e.to_string())?;
    Ok(DiffRun {
        arch: outcome.arch,
        report: outcome.report,
    })
}

#[cfg(test)]
mod tests {
    use super::split_probe_modifiers;

    #[test]
    fn split_probe_modifiers_preserves_cpp_scopes_and_extracts_suffixes() {
        assert_eq!(split_probe_modifiers("Foo::bar"), ("Foo::bar", vec![]));
        assert_eq!(split_probe_modifiers("foo:bar"), ("foo:bar", vec![]));
        assert_eq!(
            split_probe_modifiers("Foo:::regs=rdi"),
            ("Foo::", vec!["regs=rdi"])
        );
        assert_eq!(
            split_probe_modifiers("Foo::bar:regs=rdi,rsi"),
            ("Foo::bar", vec!["regs=rdi,rsi"])
        );
        assert_eq!(
            split_probe_modifiers("0x401000:jump:vptr=rdi+0"),
            ("0x401000", vec!["jump", "vptr=rdi+0"])
        );
        assert_eq!(split_probe_modifiers("sym:regs=rdi"), ("sym", vec!["regs=rdi"]));
    }
}
