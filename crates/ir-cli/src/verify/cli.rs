use std::{collections::BTreeSet, path::Path};

use arch_common::registers::gba::{ARM, THUMB};
use ir_core::ast::{ContextId, RegId};
use ir_sat::spec::{DifferentialOptions, ExactLimits};

use super::demo::Style;
use super::load::{DEFAULT_LIFT_BUDGET, ElfEntry};

pub(super) const USAGE: &str = "\
Usage: custom-ir verify SOURCE --spec SPEC.ir --contract INTERFACE.json [OPTIONS]\n\
       custom-ir verify --demo NAME [--real [DIR]] [--mutant] [--inductive [--invariant STYLE]] [--houdini] [--entry-range rN=LO:HI] [OPTIONS]\n\
\n\
Choose one source:\n\
  --guest-ir GUEST.ir                      already lifted mnemonic IR\n\
  --elf GAME.elf --rom GAME.gba (--symbol NAME | --entry ADDRESS) [--mode arm|thumb]\n\
                                           independently checked ELF/ROM pair\n\
  --elf FILE (--symbol NAME | --entry ADDR) x86-64 ELF64 target (supports --export-summary, --assume-default-mxcsr)\n\
  --pe FILE (--symbol NAME | --entry ADDR) Win64 PE32+ receipt target\n\
  --n64 FILE --entry ADDRESS               N64 O32 ROM receipt target\n\
  --rom GAME.gba --entry ADDRESS --mode arm|thumb\n\
                                           raw GBA ROM, absolute Game Pak address\n\
  --fixture                                built-in Thumb adds r0,#1; bx lr\n\
  --demo NAME                              GetCameraCoords, SetCameraCoords,\n\
                                           CalculateChecksum, GetBackgroundEventAtPosition,\n\
                                           __divsi3, __udivsi3, __modsi3, SanitizeItemId, GetItemHoldEffect\n\
\n\
Options:\n\
  --format text|json                       versioned machine-readable evidence; text is the default\n\
  --require exact-total|exact-total-conditional\n\
                                           exact-total exits 2 unless unconditional (Closed) total equivalence;\n\
                                           exact-total-conditional also accepts Conditional total proofs\n\
  --scaffold-contract                      print editable AAPCS, SysV, Win64 (--pe), or O32 (--n64) starter JSON (no proof)\n\
                                           --real [DIR] --symbol NAME, --elf/--pe/--n64 entry, or --demo\n\
  --sat (default)                          exact sat-smt proof under the explicit interface\n\
  --force-original                         force original callee bodies (disable elimination; baseline A)\n\
  --assume-default-mxcsr                   ELF/PE only: conditional on masked exceptions, DAZ/FTZ off at each modeled SSE operation\n\
                                           (conservatively stamps proofs Conditional; rejected by --require exact-total)\n\
  --max-blocks N --max-states N --max-gates N --max-ticks N --max-bytes N\n\
                                           (--max-bytes also bounds a contract's region bytes\n\
                                           for every check, default 65536)\n\
  --proof-dir DIR                          publish a checked v5 proof DAG, with bounded DRAT checking\n\
  --inductive                              demo loop proof from built-in invariants at cut points\n\
                                           (division helpers) instead of unrolling\n\
  --invariant quotient|multiplicative      real division helpers' quotient-bit invariant: division-free\n\
                                           q*d + r = n (default for real __udivsi3/__divsi3 without --houdini)\n\
                                           or udiv/urem of the processed bits\n\
  --houdini                                synthesize loop invariant clauses from concrete runs and keep\n\
                                           the inductive ones: at the contract's annotated cut points\n\
                                           (with --demo --inductive: the built-in loops' core relation,\n\
                                           for the real helpers phase 3's in --invariant's style),\n\
                                           otherwise at every loop header\n\
  --trace-obligations                      print the 10 slowest inductive obligation queries\n\
  --entry-range rN=LO:HI                   narrow a demo's entry register rN (0..=12) to LO..HI\n\
  --extra-results                          division helpers: also prove (and export) the further result\n\
                                           register this image's helper defines exactly (real __udivsi3 /\n\
                                           __divsi3: r2, the quotient's magnitude; the fixture's: r1, the\n\
                                           remainder's magnitude)\n\
  --fuzz                                   seeded differential testing (not proof)\n\
  --seed N --cases N                       default seed 0x5eedcafe, 10000 cases\n\
  --callee-summary DIR                     reopen and admit v5 callee proofs against the live image\n\
  --axioms FILE.json                       bind typed Axiom/ConditionalDispatch premises to call sites\n\
                                           (stamps proof strictly Conditional with premise_ids)\n\
  --export-summary DIR                     publish a v5 receipt DAG, or an empirical-only fuzz report\n\
  --guarded-return rOUT:rIN:MIN            export a proved bound: on normal exit, rOUT < entry(rIN)\n\
                                           under entry(rIN) >= MIN. Supply a true (1) spec, matching\n\
                                           unsigned domain and register result observation.\n\
  --counterexample FILE                    save a mismatch as replayable JSON\n\
  --replay FILE                            run that concrete case, not a proof\n\
  --block-budget N                         differential/replay fuel (default 8192)\n\
  --lift-budget N                          maximum decoded windows (default 4096)\n\
  --assume-aligned-loads                   GBA view requiring naturally aligned dynamic loads\n\
  --real [DIR]                             use the matched cartridge ELF and ROM (default: configured checkout)\n\
  --checkout DIR                           alternate spelling of the directory with --real\n\
  --help                                   show usage and interface JSON format\n\
\n\
Real checksum example: --demo CalculateChecksum --real --fuzz";

pub(super) enum StackEntry<'a> { Symbol(&'a str), Pc(u64) }

pub(super) enum Guest<'a> {
    Ir(&'a Path),
    Elf { elf: &'a Path, rom: &'a Path, entry: ElfEntry<'a>, mode: Option<ContextId> },
    StackElf { elf: &'a Path, entry: StackEntry<'a> },
    Pe { pe: &'a Path, entry: StackEntry<'a> },
    N64 { n64: &'a Path, entry: u64 },
    Raw { rom: &'a Path, entry: ir_index::GuestCodePc },
    Fixture,
}

pub(super) enum Input<'a> {
    Files { guest: Guest<'a>, spec: &'a Path, contract: &'a Path },
    /// `real` is `Some` for `--real`, holding the explicit directory if given;
    /// otherwise the checkout comes from the environment.
    Demo {
        name: &'a str, real: Option<Option<&'a Path>>, mutant: bool, inductive: bool, invariant: Option<Style>, entry_range: Option<EntryRange>,
        extra_results: bool,
    },
}

pub(super) enum Check<'a> {
    Exact { limits: ExactLimits, proof_dir: Option<&'a Path> },
    Differential(DifferentialOptions),
    /// `limits` bound the obligations of `--callee-summary` composition (`--max-*`).
    Replay { file: &'a Path, block_budget: u64, limits: ExactLimits },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RequireTotal {
    Closed,
    Conditional,
}

pub(super) struct Options<'a> {
    pub input: Input<'a>,
    pub check: Check<'a>,
    pub json: bool,
    pub require_total: Option<RequireTotal>,
    pub aligned: bool,
    pub mxcsr: bool,
    pub lift_budget: usize,
    pub counterexample: Option<&'a Path>,
    pub export_summary: Option<&'a Path>,
    pub guarded_return: Option<GuardedReturn>,
    /// `--max-bytes`: the contract's region bytes, for every check.
    pub max_bytes: usize,
    pub houdini: bool,
    pub trace_obligations: bool,
    /// Reopen checked callee evidence against the same live image.
    pub callee_summary: Option<&'a Path>,
    /// Bind typed `Axiom` / `ConditionalDispatch` premises to binary call sites.
    pub axioms: Option<&'a Path>,
}

#[derive(Clone, Copy)]
enum Engine { Sat, Fuzz }

pub(super) fn parse<T: AsRef<str>>(args: &[T]) -> Result<Option<Options<'_>>, String> {
    if matches!(args, [only] if matches!(only.as_ref(), "--help" | "-h")) { return Ok(None); }
    let mut args = args.iter().map(AsRef::as_ref).peekable();
    let mut seen = BTreeSet::new();
    let (mut guest_ir, mut spec, mut contract, mut elf, mut rom, mut pe, mut n64) = (None, None, None, None, None, None, None);
    let mut real_dir = None;
    let (mut entry, mut symbol, mut mode, mut demo, mut checkout) = (None, None, None, None, None);
    let (mut proof_dir, mut counterexample, mut replay, mut engine) = (None, None, None, None);
    let (mut export_summary, mut entry_range, mut invariant, mut callee_summary) = (None, None, None, None);
    let mut axioms = None;
    let mut guarded_return = None;
    let mut exact = ExactLimits::default();
    let mut diff = DifferentialOptions::default();
    let mut lift_budget = DEFAULT_LIFT_BUDGET;
    let mut json = false;
    let mut require_total = None;
    while let Some(arg) = args.next() {
        let flag = match arg {
            "--guest" => "--guest-ir",
            "--spec-ir" => "--spec",
            "--address" => "--entry",
            "--exact" => "--sat",
            "--differential" => "--fuzz",
            "--cex" => "--counterexample",
            _ => arg,
        };
        if !seen.insert(flag) { return Err(format!("repeated option {flag}")); }
        let mut value = || args.next().filter(|v| crate::image_bytes::is_value(v))
            .ok_or_else(|| format!("{flag} requires a value"));
        match flag {
            "--format" => json = match value()? { "json" => true, "text" => false, _ => return Err("--format expects text or json".into()) },
            "--require" => require_total = Some(match value()? {
                "exact-total" => RequireTotal::Closed,
                "exact-total-conditional" => RequireTotal::Conditional,
                _ => return Err("--require expects exact-total or exact-total-conditional".into()),
            }),
            "--guest-ir" => guest_ir = Some(Path::new(value()?)),
            "--spec" => spec = Some(Path::new(value()?)),
            "--contract" => contract = Some(Path::new(value()?)),
            "--elf" => elf = Some(Path::new(value()?)),
            "--pe" => pe = Some(Path::new(value()?)),
            "--n64" => n64 = Some(Path::new(value()?)),
            "--rom" => rom = Some(Path::new(value()?)),
            "--entry" => entry = Some(guest_entry(value()?)?),
            "--mode" => mode = Some(gba_mode(value()?)?),
            "--symbol" => symbol = Some(value()?),
            "--demo" => demo = Some(value()?),
            "--checkout" => checkout = Some(Path::new(crate::image_bytes::checkout_path(&mut args)?)),
            "--entry-range" => entry_range = Some(EntryRange::parse(value()?)?),
            "--invariant" => invariant = Some(match value()? {
                "quotient" => Style::Quotient,
                "multiplicative" => Style::Multiplicative,
                other => return Err(format!("--invariant expects quotient or multiplicative, got {other:?}")),
            }),
            "--real" => real_dir = crate::image_bytes::optional_path(&mut args)?.map(Path::new),
            "--mutant" | "--inductive" | "--fixture" | "--assume-aligned-loads" | "--houdini" | "--trace-obligations"
            | "--extra-results" | "--force-original" | "--assume-default-mxcsr" => (),
            "--sat" => engine = Some(Engine::Sat),
            "--fuzz" => engine = Some(Engine::Fuzz),
            "--proof-dir" => proof_dir = Some(Path::new(value()?)),
            "--counterexample" => counterexample = Some(Path::new(value()?)),
            "--export-summary" => export_summary = Some(Path::new(value()?)),
            "--guarded-return" => guarded_return = Some(parse_guarded_return(value()?)?),
            "--callee-summary" => callee_summary = Some(Path::new(value()?)),
            "--axioms" => axioms = Some(Path::new(value()?)),
            "--replay" => replay = Some(Path::new(value()?)),
            "--seed" => diff.seed = integer(value()?, flag)?,
            "--cases" => diff.cases = size(value()?, flag)?,
            "--block-budget" => diff.block_budget = positive(value()?, flag)?,
            "--lift-budget" => lift_budget = size(value()?, flag)?,
            "--max-blocks" => exact.max_blocks = size(value()?, flag)?,
            "--max-states" => exact.max_states = size(value()?, flag)?,
            "--max-gates" => exact.max_gates = size(value()?, flag)?,
            "--max-ticks" => exact.max_ticks = positive(value()?, flag)?,
            "--max-bytes" => exact.max_bytes = size(value()?, flag)?,
            _ => return Err(format!("unknown option {arg:?}; try --help")),
        }
    }
    if seen.contains("--sat") && seen.contains("--fuzz") { return Err("choose --sat or --fuzz, not both".into()); }
    let aligned = seen.contains("--assume-aligned-loads");
    let fixture = seen.contains("--fixture");
    let mutant = seen.contains("--mutant");
    let inductive = seen.contains("--inductive");
    let (houdini, trace_obligations) = (seen.contains("--houdini"), seen.contains("--trace-obligations"));
    if invariant.is_some() && !inductive { return Err("--invariant requires --inductive".into()); }
    if invariant.is_some() && houdini && !seen.contains("--real") {
        return Err("--invariant with --houdini states the real helpers' core relation (--real)".into());
    }
    if houdini && trace_obligations { return Err("--trace-obligations does not apply to --houdini".into()); }
    if checkout.is_some() && !seen.contains("--real") { return Err("--checkout requires --real".into()); }
    let real = seen.contains("--real").then_some(crate::image_bytes::real_dir(real_dir, checkout)?);
    let input = if let Some(name) = demo {
        if guest_ir.is_some() || spec.is_some() || contract.is_some() || elf.is_some() || pe.is_some() || n64.is_some() || rom.is_some()
            || entry.is_some() || symbol.is_some() || mode.is_some() || fixture
        {
            return Err("--demo supplies its own guest, spec, and contract".into());
        }
        Input::Demo { name, real, mutant, inductive, invariant, entry_range, extra_results: seen.contains("--extra-results") }
    } else {
        if real.is_some() || mutant || inductive || entry_range.is_some() || seen.contains("--extra-results") {
            return Err("--real, --mutant, --inductive, --entry-range and --extra-results require --demo".into());
        }
        let (entry, mode) = match (&elf, &pe, &n64, &rom, entry, mode) {
            (Some(_), None, None, None, Some(sel), None)
            | (None, Some(_), None, None, Some(sel), None)
            | (None, None, Some(_), None, Some(sel), None) => (Some(sel), None),
            _ => {
                let (site, resolved_mode) = resolve_entry(entry, mode)?;
                (site.map(|s| s.selector()), resolved_mode)
            }
        };
        let guest = match (guest_ir, elf, pe, n64, rom, entry, symbol, mode, fixture) {
            (Some(path), None, None, None, None, None, None, None, false) => {
                if aligned || seen.contains("--lift-budget") {
                    return Err("lift options cannot change a supplied --guest-ir".into());
                }
                Guest::Ir(path)
            }
            (None, Some(elf), None, None, Some(rom), None, Some(name), mode, false) =>
                Guest::Elf { elf, rom, entry: ElfEntry::Symbol(name), mode },
            (None, Some(elf), None, None, Some(rom), Some(sel), None, mode, false) =>
                Guest::Elf { elf, rom, entry: ElfEntry::Address(ir_index::GuestSite::resolve(&arch_common::abi::AAPCS, sel)?), mode },
            (None, Some(elf), None, None, None, None, Some(symbol), None, false) =>
                Guest::StackElf { elf, entry: StackEntry::Symbol(symbol) },
            (None, Some(elf), None, None, None, Some(sel), None, None, false) => {
                if sel.context.is_some_and(|c| c != arch_common::registers::x86::LONG.0) {
                    return Err("--elf entry context must be omitted or match x86-64 long mode".into());
                }
                Guest::StackElf { elf, entry: StackEntry::Pc(sel.pc) }
            }
            (None, None, Some(pe), None, None, None, Some(symbol), None, false) =>
                Guest::Pe { pe, entry: StackEntry::Symbol(symbol) },
            (None, None, Some(pe), None, None, Some(sel), None, None, false) => {
                if sel.context.is_some_and(|c| c != arch_common::registers::x86::LONG.0) {
                    return Err("--pe entry context must be omitted or match x86-64 long mode".into());
                }
                Guest::Pe { pe, entry: StackEntry::Pc(sel.pc) }
            }
            (None, None, None, Some(n64), None, Some(sel), None, None, false) => {
                if sel.context.is_some_and(|c| c != arch_common::registers::mips::MIPS.0) {
                    return Err("--n64 entry context must be omitted or match MIPS context".into());
                }
                let resolved = ir_index::GuestCodePc::resolve(
                    &arch_common::abi::O32,
                    ir_index::overlay::PcSelector {
                        pc: sel.pc,
                        context: Some(arch_common::registers::mips::MIPS.0),
                    },
                )?;
                Guest::N64 { n64, entry: resolved.address().pc }
            }
            (None, None, None, None, Some(rom), Some(sel), None, Some(_), false) =>
                Guest::Raw { rom, entry: ir_index::GuestSite::resolve(&arch_common::abi::AAPCS, sel)?.code() },
            (None, None, None, None, None, None, None, None, true) => Guest::Fixture,
            _ => return Err("choose --guest-ir, --elf with --rom and one --symbol/--entry, x86-64 --elf with one --symbol/--entry, --pe with one --symbol/--entry, --n64 with --entry, raw --rom with --entry and --mode, or --fixture".into()),
        };
        let spec = spec.ok_or("--spec is required")?;
        let contract = contract.ok_or("--contract is required; input state is never implicit")?;
        Input::Files { guest, spec, contract }
    };
    // `--max-bytes` also bounds the contract's regions, which every check decodes.
    let exact_only = seen.iter().any(|flag| flag.starts_with("--max-") && *flag != "--max-bytes") || proof_dir.is_some();
    let force_original = seen.contains("--force-original");
    let fuzz_only = seen.contains("--seed") || seen.contains("--cases");
    let check = if let Some(file) = replay {
        // A composed replay checks the composition's obligations with the proof's limits.
        let limits_only = callee_summary.is_some() && proof_dir.is_none();
        if engine.is_some() || fuzz_only || (exact_only && !limits_only) || force_original || counterexample.is_some() {
            return Err("--replay cannot be combined with solver/testing options, --force-original, or --counterexample \
                (with --callee-summary it accepts the --max-* limits of its obligations)".into());
        }
        Check::Replay { file, block_budget: diff.block_budget, limits: exact }
    } else {
        match engine.unwrap_or(Engine::Sat) {
            Engine::Sat => {
                if fuzz_only || seen.contains("--block-budget") {
                    return Err("--seed, --cases, and --block-budget require --fuzz (replay also accepts --block-budget)".into());
                }
                // SAT-SMT's internal enumeration can cover only active variables;
                // ExactExhaustive receipts enumerate the entire declared domain.
                if export_summary.is_some() { exact.exhaustive_limit = 0; }
                exact.force_original = force_original;
                Check::Exact { limits: ExactLimits { drat: proof_dir.is_some(), ..exact }, proof_dir }
            }
            Engine::Fuzz => {
                if exact_only || force_original { return Err("--proof-dir, --force-original, and --max-* require --sat".into()); }
                Check::Differential(diff)
            }
        }
    };
    if inductive && !matches!(check, Check::Exact { .. }) { return Err("--inductive requires --sat".into()); }
    if force_original && (axioms.is_some() || houdini) {
        return Err("--force-original cannot be combined with --axioms or --houdini".into());
    }
    if (houdini || trace_obligations) && !matches!(check, Check::Exact { .. }) {
        return Err("--houdini and --trace-obligations require --sat".into());
    }
    let stack_elf = matches!(input, Input::Files { guest: Guest::StackElf { .. } | Guest::Pe { .. } | Guest::N64 { .. }, .. });
    if stack_elf && aligned {
        return Err("ELF/PE/N64 verification does not accept --assume-aligned-loads".into());
    }
    if export_summary.is_some() {
        if aligned { return Err("--export-summary requires the lossless lift".into()); }
        if !matches!(input,Input::Demo { real:Some(_),mutant:false,.. } | Input::Files { guest:Guest::Elf { entry:ElfEntry::Symbol(_),.. } | Guest::StackElf { .. } | Guest::Pe { .. } | Guest::N64 { .. },.. }) || matches!(check, Check::Replay { .. }) {
            return Err("--export-summary requires a real demo, paired GBA ELF symbol, x86-64 ELF entry, PE entry, or N64 entry and a new verification run".into());
        }
    }
    if guarded_return.is_some() && (export_summary.is_none()
        || !matches!(input, Input::Files { guest: Guest::Elf { .. } | Guest::StackElf { .. }, .. })
        || !matches!(check, Check::Exact { .. }))
    {
        return Err("--guarded-return requires an exact ELF proof and --export-summary".into());
    }
    if callee_summary.is_some() {
        let supported = match &input {
            Input::Demo { real, inductive, .. } => real.is_some() && !inductive,
            Input::Files { guest: Guest::Elf { entry, .. }, .. } => matches!(entry, ElfEntry::Symbol(_)),
            Input::Files { guest: Guest::StackElf { .. } | Guest::Pe { .. } | Guest::N64 { .. }, .. } => true,
            Input::Files { guest: Guest::Ir(_) | Guest::Raw { .. } | Guest::Fixture, .. } => false,
        };
        if !supported || houdini || aligned {
            return Err("--callee-summary needs a lossless real ELF symbol or entry".into());
        }
    }
    if axioms.is_some() && !matches!(check, Check::Exact { .. } | Check::Replay { .. }) {
        return Err("--axioms requires --sat or --replay".into());
    }
    if axioms.is_some() && (houdini || export_summary.is_some() || proof_dir.is_some()) {
        return Err("--axioms yields Conditional verification verdicts and cannot export Closed receipts".into());
    }
    let mxcsr = seen.contains("--assume-default-mxcsr");
    if mxcsr && !matches!(input, Input::Files { guest: Guest::StackElf { .. } | Guest::Pe { .. }, .. }) {
        return Err("--assume-default-mxcsr requires an x86-64 ELF or PE".into());
    }
    Ok(Some(Options {
        input, check, aligned, mxcsr, lift_budget, counterexample, export_summary, max_bytes: exact.max_bytes, houdini, trace_obligations,
        callee_summary,
        axioms,
        guarded_return,
        json, require_total,
    }))
}

pub(super) fn guest_entry(text: &str) -> Result<ir_index::overlay::PcSelector, String> {
    if text.contains("/ctx") {
        return ir_index::overlay::PcSelector::parse(text).ok_or_else(|| format!("invalid entry address {text:?}"));
    }
    Ok(ir_index::overlay::PcSelector { pc: integer(text, "--entry")?, context: None })
}

pub(super) fn resolve_entry(entry: Option<ir_index::overlay::PcSelector>, mode: Option<ContextId>)
    -> Result<(Option<ir_index::GuestSite>, Option<ContextId>), String> {
    let Some(mut selector) = entry else { return Ok((None, mode)) };
    if let Some(mode) = mode && selector.context.is_some_and(|c| c != mode.0) {
        return Err("--mode disagrees with --entry context".into());
    }
    if selector.pc & 1 == 0 { selector.context = selector.context.or(mode.map(|m| m.0)); }
    let at = ir_index::GuestSite::resolve(&arch_common::abi::AAPCS, selector)?;
    if mode.is_some_and(|mode| mode != at.code().address().context) { return Err("--mode disagrees with --entry tag".into()); }
    Ok((Some(at), at.selector().context.map(ContextId).or(mode)))
}

#[derive(Clone, Copy)]
pub(super) struct GuardedReturn { pub result:u16, pub divisor:u16, pub min:u64 }

fn parse_guarded_return(text: &str) -> Result<GuardedReturn, String> {
    let bad = || format!("--guarded-return expects rOUT:rIN:MIN, got {text:?}");
    let (result, tail) = text.split_once(':').ok_or_else(bad)?;
    let (divisor, min) = tail.split_once(':').ok_or_else(bad)?;
    let reg = |name: &str| name.strip_prefix('r').and_then(|index| index.parse::<u16>().ok()).ok_or_else(bad);
    Ok(GuardedReturn {
        result: reg(result)?, divisor: reg(divisor)?, min: positive(min, "--guarded-return")?,
    })
}

/// `--entry-range rN=LO:HI`: one demo entry register narrowed to an inclusive range.
#[derive(Clone, Copy)]
pub(super) struct EntryRange { pub register: RegId, pub lo: u64, pub hi: u64 }

impl EntryRange {
    fn parse(text: &str) -> Result<Self, String> {
        let bad = || format!("--entry-range expects rN=LO:HI with N in 0..=12 and LO <= HI <= 0xffffffff, got {text:?}");
        let (register, range) = text.split_once('=').ok_or_else(bad)?;
        let (lo, hi) = range.split_once(':').ok_or_else(bad)?;
        let index: u16 = register.strip_prefix('r').and_then(|n| n.parse().ok()).filter(|&n| n <= 12).ok_or_else(bad)?;
        let (lo, hi) = (integer(lo, "--entry-range")?, integer(hi, "--entry-range")?);
        if lo > hi || hi > u64::from(u32::MAX) {
            return Err(bad());
        }
        Ok(Self { register: RegId(index), lo, hi })
    }
}

pub(super) fn gba_mode(text: &str) -> Result<ContextId, String> {
    match text {
        "arm" => Ok(ARM),
        "thumb" => Ok(THUMB),
        _ => Err(format!("expected ARM7 mode arm or thumb, got {text:?}")),
    }
}

pub(super) fn integer(text: &str, what: &str) -> Result<u64, String> {
    let (radix, digits) = if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        (16, hex)
    } else { (10, text) };
    u64::from_str_radix(digits, radix).map_err(|error| format!("invalid {what} {text:?}: {error}"))
}

fn positive(text: &str, flag: &str) -> Result<u64, String> {
    let value = integer(text, flag)?;
    if value == 0 { return Err(format!("{flag} must be positive")); }
    Ok(value)
}

fn size(text: &str, flag: &str) -> Result<usize, String> {
    usize::try_from(positive(text, flag)?).map_err(|_| format!("{flag} does not fit the host size"))
}
