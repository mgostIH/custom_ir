use std::{collections::BTreeSet, path::Path};

use arch_gba::{ARM, THUMB};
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
  --elf FILE --symbol NAME                 x86-64 ELF leaf receipt; requires --export-summary\n\
  --rom GAME.gba --entry ADDRESS --mode arm|thumb\n\
                                           raw GBA ROM, absolute Game Pak address\n\
  --fixture                                built-in Thumb adds r0,#1; bx lr\n\
  --demo NAME                              GetCameraCoords, SetCameraCoords,\n\
                                           CalculateChecksum, GetBackgroundEventAtPosition,\n\
                                           __divsi3, __udivsi3, __modsi3, SanitizeItemId, GetItemHoldEffect\n\
\n\
Options:\n\
  --format text|json                       versioned machine-readable evidence; text is the default\n\
  --require exact-total                    exit 2 unless exact equivalence with termination was proved\n\
  --scaffold-contract                      print editable AAPCS starter JSON (no proof)\n\
                                           --real [DIR] --symbol NAME, an explicit ELF entry, or --demo\n\
  --sat (default)                          exact sat-smt proof under the explicit interface\n\
  --max-blocks N --max-states N --max-gates N --max-ticks N --max-bytes N\n\
                                           (--max-bytes also bounds a contract's region bytes\n\
                                           for every check, default 65536)\n\
  --proof-dir DIR                          DRAT-certified proof: write miter.cnf and proof.drat; with\n\
                                           --callee-summary, every refutation (obligation-fallback-calls,\n\
                                           obligation-erased-windows, miter) as NAME.cnf/NAME.drat,\n\
                                           each checked by the in-repo DRAT checker, then\n\
                                           proof-manifest.json binding them to the guest, spec, contract\n\
                                           and receipts (written last; a stale one is removed first)\n\
  --inductive                              demo loop proof from built-in invariants at cut points\n\
                                           (division helpers) instead of unrolling\n\
  --invariant quotient|multiplicative      real division helpers' quotient-bit invariant: udiv/urem of\n\
                                           the processed bits (default) or division-free q*d + r = n\n\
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
  --callee-summary DIR                     (--sat or --replay) prove the ELF function's canonical discovery\n\
                                           L1 with the exact callee receipts of project DIR substituted at\n\
                                           its direct calls (no inlining); every other call refuses, and a\n\
                                           receipt precondition guard becomes an obligation: a contract input\n\
                                           reaching its fallback call is reported with a witness (exit 2)\n\
  --export-summary DIR                     save a summary receipt to project DIR: an exact proof (--sat)\n\
                                           of a real --demo helper, or --elf GAME.elf --rom GAME.gba\n\
                                           --symbol NAME (lossless GBA lift; no --proof-dir)\n\
                                           under its contract (each restriction on the entry state becomes a\n\
                                           parameter precondition, is shown irrelevant, or refuses by name;\n\
                                           SP/LR must be fixed and are checked parametric), or a real helper's\n\
                                           passing differential test (>=10000 cases); prints whether\n\
                                           check/verify --callee-summary can substitute it\n\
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

pub(super) enum Guest<'a> {
    Ir(&'a Path),
    Elf { elf: &'a Path, rom: &'a Path, entry: ElfEntry<'a>, mode: Option<ContextId> },
    StackElf { elf: &'a Path, symbol: &'a str },
    Raw { rom: &'a Path, entry: ir_index::GuestCodePc },
    Fixture,
}

pub(super) enum Input<'a> {
    Files { guest: Guest<'a>, spec: &'a Path, contract: &'a Path },
    /// `real` is `Some` for `--real`, holding the explicit directory if given;
    /// otherwise the checkout comes from the environment.
    Demo {
        name: &'a str, real: Option<Option<&'a Path>>, mutant: bool, inductive: bool, invariant: Style, entry_range: Option<EntryRange>,
        extra_results: bool,
    },
}

pub(super) enum Check<'a> {
    Exact { limits: ExactLimits, proof_dir: Option<&'a Path> },
    Differential(DifferentialOptions),
    /// `limits` bound the obligations of `--callee-summary` composition (`--max-*`).
    Replay { file: &'a Path, block_budget: u64, limits: ExactLimits },
}

pub(super) struct Options<'a> {
    pub input: Input<'a>,
    pub check: Check<'a>,
    pub json: bool,
    pub exact_total: bool,
    pub aligned: bool,
    pub lift_budget: usize,
    pub counterexample: Option<&'a Path>,
    pub export_summary: Option<&'a Path>,
    pub guarded_return: Option<ir_analysis::project::GuardedReturnBound>,
    /// `--max-bytes`: the contract's region bytes, for every check.
    pub max_bytes: usize,
    pub houdini: bool,
    pub trace_obligations: bool,
    /// `--callee-summary DIR`: prove the canonical L1 with the project's exact callee
    /// receipts substituted at its direct calls (see `verify::compose`).
    pub callee_summary: Option<&'a Path>,
}

#[derive(Clone, Copy)]
enum Engine { Sat, Fuzz }

pub(super) fn parse<T: AsRef<str>>(args: &[T]) -> Result<Option<Options<'_>>, String> {
    if matches!(args, [only] if matches!(only.as_ref(), "--help" | "-h")) { return Ok(None); }
    let mut args = args.iter().map(AsRef::as_ref).peekable();
    let mut seen = BTreeSet::new();
    let (mut guest_ir, mut spec, mut contract, mut elf, mut rom) = (None, None, None, None, None);
    let mut real_dir = None;
    let (mut entry, mut symbol, mut mode, mut demo, mut checkout) = (None, None, None, None, None);
    let (mut proof_dir, mut counterexample, mut replay, mut engine) = (None, None, None, None);
    let (mut export_summary, mut entry_range, mut invariant, mut callee_summary) = (None, None, None, None);
    let mut guarded_return = None;
    let mut exact = ExactLimits::default();
    let mut diff = DifferentialOptions::default();
    let mut lift_budget = DEFAULT_LIFT_BUDGET;
    let mut json = false;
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
            "--require" => if value()? != "exact-total" { return Err("--require expects exact-total".into()); },
            "--guest-ir" => guest_ir = Some(Path::new(value()?)),
            "--spec" => spec = Some(Path::new(value()?)),
            "--contract" => contract = Some(Path::new(value()?)),
            "--elf" => elf = Some(Path::new(value()?)),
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
            | "--extra-results" => (),
            "--sat" => engine = Some(Engine::Sat),
            "--fuzz" => engine = Some(Engine::Fuzz),
            "--proof-dir" => proof_dir = Some(Path::new(value()?)),
            "--counterexample" => counterexample = Some(Path::new(value()?)),
            "--export-summary" => export_summary = Some(Path::new(value()?)),
            "--guarded-return" => guarded_return = Some(parse_guarded_return(value()?)?),
            "--callee-summary" => callee_summary = Some(Path::new(value()?)),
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
    let invariant = invariant.unwrap_or(Style::Quotient);
    if checkout.is_some() && !seen.contains("--real") { return Err("--checkout requires --real".into()); }
    let real = seen.contains("--real").then_some(crate::image_bytes::real_dir(real_dir, checkout)?);
    let input = if let Some(name) = demo {
        if guest_ir.is_some() || spec.is_some() || contract.is_some() || elf.is_some() || rom.is_some()
            || entry.is_some() || symbol.is_some() || mode.is_some() || fixture
        {
            return Err("--demo supplies its own guest, spec, and contract".into());
        }
        Input::Demo { name, real, mutant, inductive, invariant, entry_range, extra_results: seen.contains("--extra-results") }
    } else {
        if real.is_some() || mutant || inductive || entry_range.is_some() || seen.contains("--extra-results") {
            return Err("--real, --mutant, --inductive, --entry-range and --extra-results require --demo".into());
        }
        let (entry, mode) = resolve_entry(entry, mode)?;
        let guest = match (guest_ir, elf, rom, entry, symbol, mode, fixture) {
            (Some(path), None, None, None, None, None, false) => {
                if aligned || seen.contains("--lift-budget") {
                    return Err("lift options cannot change a supplied --guest-ir".into());
                }
                Guest::Ir(path)
            }
            (None, Some(elf), Some(rom), None, Some(name), mode, false) =>
                Guest::Elf { elf, rom, entry: ElfEntry::Symbol(name), mode },
            (None, Some(elf), Some(rom), Some(addr), None, mode, false) =>
                Guest::Elf { elf, rom, entry: ElfEntry::Address(addr), mode },
            (None, Some(elf), None, None, Some(symbol), None, false) => Guest::StackElf { elf, symbol },
            (None, None, Some(rom), Some(entry), None, Some(_), false) => Guest::Raw { rom, entry: entry.code() },
            (None, None, None, None, None, None, true) => Guest::Fixture,
            _ => return Err("choose --guest-ir, --elf with --rom and exactly one --symbol/--entry, raw --rom with --entry and --mode, or --fixture".into()),
        };
        let spec = spec.ok_or("--spec is required")?;
        let contract = contract.ok_or("--contract is required; input state is never implicit")?;
        Input::Files { guest, spec, contract }
    };
    // `--max-bytes` also bounds the contract's regions, which every check decodes.
    let exact_only = seen.iter().any(|flag| flag.starts_with("--max-") && *flag != "--max-bytes") || proof_dir.is_some();
    let fuzz_only = seen.contains("--seed") || seen.contains("--cases");
    let check = if let Some(file) = replay {
        // A composed replay checks the composition's obligations with the proof's limits.
        let limits_only = callee_summary.is_some() && proof_dir.is_none();
        if engine.is_some() || fuzz_only || (exact_only && !limits_only) || counterexample.is_some() {
            return Err("--replay cannot be combined with solver/testing options or --counterexample \
                (with --callee-summary it accepts the --max-* limits of its obligations)".into());
        }
        Check::Replay { file, block_budget: diff.block_budget, limits: exact }
    } else {
        match engine.unwrap_or(Engine::Sat) {
            Engine::Sat => {
                if fuzz_only || seen.contains("--block-budget") {
                    return Err("--seed, --cases, and --block-budget require --fuzz (replay also accepts --block-budget)".into());
                }
                Check::Exact { limits: ExactLimits { drat: proof_dir.is_some(), ..exact }, proof_dir }
            }
            Engine::Fuzz => {
                if exact_only { return Err("--proof-dir and --max-* require --sat".into()); }
                Check::Differential(diff)
            }
        }
    };
    if inductive && !matches!(check, Check::Exact { .. }) { return Err("--inductive requires --sat".into()); }
    if (houdini || trace_obligations) && !matches!(check, Check::Exact { .. }) {
        return Err("--houdini and --trace-obligations require --sat".into());
    }
    let stack_elf = matches!(input, Input::Files { guest: Guest::StackElf { .. }, .. });
    if stack_elf && (export_summary.is_none() || !matches!(check, Check::Exact { .. })
        || aligned || houdini || trace_obligations || counterexample.is_some()
        || callee_summary.is_some())
    {
        return Err("x86-64 ELF verification needs exact --export-summary without alternate views or replay".into());
    }
    if export_summary.is_some() {
        if aligned { return Err("--export-summary requires the lossless GBA lift".into()); }
        let (demo_name, entry_range) = match &input {
            Input::Demo { name, real: Some(_), mutant: false, entry_range, .. } => (Some(*name), *entry_range),
            Input::Files { guest: Guest::Elf { entry: ElfEntry::Symbol(_), .. }, .. } => (None, None),
            Input::Files { guest: Guest::StackElf { .. }, .. } => (None, None),
            Input::Demo { .. } | Input::Files { .. } => {
                return Err("--export-summary requires a real, non-mutated --demo, or --elf and --rom with --symbol".into());
            }
        };
        match check {
            // An exact receipt records a narrowed entry range as a precondition.
            Check::Exact { proof_dir: None, .. } => {}
            Check::Exact { proof_dir: Some(_), .. } if stack_elf => {}
            Check::Exact { proof_dir: Some(_), .. } => {
                return Err("--export-summary records sat-smt certificates; DRAT proofs (--proof-dir) are not exported".into());
            }
            Check::Differential(test) if test.cases >= 10_000 && entry_range.is_none() && demo_name.is_some() => {}
            Check::Differential(_) | Check::Replay { .. } => {
                return Err("--export-summary requires --sat (or, for a real --demo helper, --fuzz with at least 10000 cases on the full domain)".into());
            }
        }
        if let Some(name) = demo_name { super::demo::check_export(name)?; }
    }
    if guarded_return.is_some() && (export_summary.is_none()
        || !matches!(input, Input::Files { guest: Guest::Elf { .. }, .. })
        || !matches!(check, Check::Exact { .. }))
    {
        return Err("--guarded-return requires an exact ELF proof and --export-summary".into());
    }
    if callee_summary.is_some() {
        let supported = match &input {
            Input::Demo { real, inductive, .. } => real.is_some() && !inductive,
            Input::Files { guest: Guest::Elf { entry, .. }, .. } => matches!(entry, ElfEntry::Symbol(_)),
            Input::Files { guest: Guest::StackElf { .. } | Guest::Ir(_) | Guest::Raw { .. } | Guest::Fixture, .. } => false,
        };
        if seen.contains("--mode") || seen.contains("--lift-budget") {
            return Err("--callee-summary composes the canonical discovery L1 itself; --mode and --lift-budget do not apply".into());
        }
        if !supported || matches!(check, Check::Differential(_)) || houdini || export_summary.is_some() || aligned {
            return Err("--callee-summary proves a real ELF function (a non-inductive --demo with --real, \
                or --elf, --rom and --symbol) with --sat, or replays its counterexample with --replay, \
                without --houdini, --export-summary or --assume-aligned-loads".into());
        }
    }
    Ok(Some(Options {
        input, check, aligned, lift_budget, counterexample, export_summary, max_bytes: exact.max_bytes, houdini, trace_obligations,
        callee_summary,
        guarded_return,
        json, exact_total: seen.contains("--require"),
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
    let at = ir_index::GuestSite::resolve(&arch_gba::AAPCS, selector)?;
    if mode.is_some_and(|mode| mode != at.code().address().context) { return Err("--mode disagrees with --entry tag".into()); }
    Ok((Some(at), at.selector().context.map(ContextId).or(mode)))
}

fn parse_guarded_return(text: &str) -> Result<ir_analysis::project::GuardedReturnBound, String> {
    let bad = || format!("--guarded-return expects rOUT:rIN:MIN, got {text:?}");
    let (result, tail) = text.split_once(':').ok_or_else(bad)?;
    let (divisor, min) = tail.split_once(':').ok_or_else(bad)?;
    let reg = |name: &str| name.strip_prefix('r').and_then(|index| index.parse::<u16>().ok()).ok_or_else(bad);
    Ok(ir_analysis::project::GuardedReturnBound {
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
