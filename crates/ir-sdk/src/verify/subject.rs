//! Prepare a single snapshot of each input for exact checks, synthesis, samples and replay.
use super::{ElfEntry, Style, contract, demo, load};
use crate::MxcsrPolicy;
use ir_core::ast::{ContextId, Function, RegId};
use ir_sat::{
    receipt::{Refusal, Request, Termination},
    spec::{self, Contract, Counterexample, DifferentialOptions, ExactLimits, ProofScope, Verdict},
};
use ir_workbench::claim::{
    publication as export,
    receipts::{gba_program, x86_program},
};
use std::{error::Error, path::Path};
type Result<T> = std::result::Result<T, Box<dyn Error>>;
pub enum StackEntry<'a> {
    Symbol(&'a str),
    Pc(u64),
}

pub enum Guest<'a> {
    Ir(&'a Path),
    Elf {
        elf: &'a Path,
        rom: &'a Path,
        entry: ElfEntry<'a>,
        mode: Option<ContextId>,
    },
    StackElf {
        elf: &'a Path,
        entry: StackEntry<'a>,
    },
    Pe {
        pe: &'a Path,
        entry: StackEntry<'a>,
    },
    N64 {
        n64: &'a Path,
        entry: u64,
    },
    Raw {
        rom: &'a Path,
        entry: ir_index::GuestCodePc,
    },
    Fixture,
}

pub enum Input<'a> {
    Files {
        guest: Guest<'a>,
        spec: &'a Path,
        contract: &'a Path,
    },
    /// Omission selects the embedded offline image, never an ambient checkout.
    Demo {
        name: &'a str,
        real: Option<&'a Path>,
        mutant: bool,
        inductive: bool,
        invariant: Option<Style>,
        entry_range: Option<EntryRange>,
        extra_results: bool,
    },
}
#[derive(Clone, Copy)]
pub struct EntryRange {
    pub register: RegId,
    pub lo: u64,
    pub hi: u64,
}
#[derive(Clone, Copy)]
pub struct LoadOptions<'a> {
    pub aligned: bool,
    pub mxcsr: MxcsrPolicy,
    pub lift_budget: usize,
    pub max_bytes: usize,
    pub guarded_return: Option<export::GuardedReturn>,
    /// Keep a full original-code snapshot for subsequent receipt publication.
    pub original_code: bool,
    pub dependencies: Option<&'a Path>,
    pub axioms: Option<&'a Path>,
    /// Start with core loop relations, rather than the completed invariants.
    pub houdini: bool,
}
impl Default for LoadOptions<'_> {
    fn default() -> Self {
        Self {
            aligned: false,
            mxcsr: MxcsrPolicy::Checked,
            lift_budget: super::DEFAULT_LIFT_BUDGET,
            max_bytes: ExactLimits::default().max_bytes,
            guarded_return: None,
            original_code: false,
            dependencies: None,
            axioms: None,
            houdini: false,
        }
    }
}

pub struct Subject {
    binary: Function,
    specification: Function,
    contract: Contract,
    prepared: Option<export::Prepared>,
    samples: demo::SamplePlan,
    narrowed: Option<(RegId, std::ops::RangeInclusive<u64>)>,
    aligned: bool,
    stack_return: bool,
}
/// An exact query may yield a refutation, a failed obligation, or evidence under a restricted scope.
pub struct Proof {
    pub verdict: Verdict,
    pub scope: Option<ProofScope>,
    pub obligations: Vec<spec::ObligationTrace>,
    pub telemetry: spec::EliminationTelemetry,
}
pub enum Replay {
    Agrees(spec::Observations),
    Differs(Box<Counterexample>),
}
fn needs_live_gba(c: &ir_sat::spec::Contract) -> bool {
    use ir_sat::spec::{Base, BinaryExit, Output, Source};
    c.binary_exit == BinaryExit::MachineReturn
        || c.regions.iter().any(|r| r.span.base == Base::EntrySp)
        || c.binary_args
            .iter()
            .chain(&c.spec_args)
            .any(|s| matches!(s, Source::Memory(w) if w.span.base == Base::EntrySp))
        || c.outputs
            .iter()
            .flat_map(|(a, b)| [a, b])
            .any(|o| matches!(o, Output::Memory(w) if w.span.base == Base::EntrySp))
}
impl Subject {
    pub fn load(input: Input<'_>, options: LoadOptions<'_>) -> Result<Self> {
        let aligned = options.aligned;
        let mxcsr = matches!(options.mxcsr, MxcsrPolicy::DefaultControlsAtOpSites);
        let houdini = options.houdini;
        if matches!(
            &input,
            Input::Demo {
                inductive: false,
                ..
            }
        ) && (options.houdini
            || matches!(
                &input,
                Input::Demo {
                    invariant: Some(_),
                    ..
                }
            ))
        {
            return Err(
                "loop invariant selection and synthesis require an inductive demonstration".into(),
            );
        }
        let mut narrowed = None;
        let package = (options.original_code || options.dependencies.is_some())
            .then_some(options.dependencies);
        if aligned
            && (package.is_some()
                || !matches!(
                    input,
                    Input::Demo { .. }
                        | Input::Files {
                            guest: Guest::Elf { .. } | Guest::Raw { .. } | Guest::Fixture,
                            ..
                        }
                ))
        {
            return Err("aligned loads require a GBA image without receipts".into());
        }
        if mxcsr
            && !matches!(
                input,
                Input::Files {
                    guest: Guest::StackElf { .. } | Guest::Pe { .. },
                    ..
                }
            )
        {
            return Err("MXCSR policy requires an x86 image".into());
        }
        if options.dependencies.is_some()
            && matches!(
                input,
                Input::Files {
                    guest: Guest::Ir(_) | Guest::Raw { .. } | Guest::Fixture,
                    ..
                }
            )
        {
            return Err("receipt dependencies require a paired image".into());
        }
        let (binary, spec, mut contract, samples, summary, axiom_lift_ctx, is_stack_elf_return) =
            match input {
                Input::Files {
                    guest,
                    spec,
                    contract,
                } => {
                    // One snapshot of every input: what is proved is what a receipt seals.
                    let spec_text = load::read_text(spec)?;
                    let spec = ir_core::text::parse(&spec_text)
                        .map_err(|error| format!("{}: {error}", spec.display()))?;
                    let (contract, binary, summary, axiom_ctx, is_stack_elf_return) = match guest {
                        Guest::Elf {
                            elf,
                            rom,
                            entry,
                            mode,
                        } => {
                            let elf_bytes = load::read_elf(elf)?;
                            let image = load::read_rom(rom)?;
                            let elf = gba_image::parse_elf(&elf_bytes)?;
                            let cartridge = gba_image::ExecutableRom::new(&elf, &image)?;
                            // `"from_rom"` regions copy the paired ELF/ROM's immutable matched bytes.
                            let contract = contract::read(
                                contract,
                                Some(cartridge.readonly()),
                                options.max_bytes,
                                Some(&arch_common::abi::AAPCS),
                            )?;
                            let at = load::elf_entry(&cartridge, entry, mode)?;
                            let machine = needs_live_gba(&contract);
                            let prepared = package
                                .or_else(|| machine.then_some(None))
                                .map(|dir| {
                                    export::prepare(at, dir, |entry| {
                                        gba_program(&cartridge, entry, options.lift_budget)
                                    })
                                })
                                .transpose()?;
                            if aligned && (machine || prepared.is_some()) {
                                return Err(
                                    "machine returns and entry_sp require the lossless GBA lift"
                                        .into(),
                                );
                            }
                            let binary = match &prepared {
                                Some(p) => p.program().original().function().clone(),
                                None => load::elf_guest(
                                    &load::executable_map(&cartridge)?,
                                    at,
                                    aligned,
                                    options.lift_budget,
                                )?,
                            };
                            (contract, binary, prepared, None, false)
                        }
                        guest @ (Guest::Raw { .. } | Guest::Fixture) if options.original_code => {
                            let contract = contract::read(
                                contract,
                                None,
                                options.max_bytes,
                                Some(&arch_common::abi::AAPCS),
                            )?;
                            let program = load::raw_program(guest, options.lift_budget)?;
                            let binary = program.original().function().clone();
                            (
                                contract,
                                binary,
                                Some(export::Prepared::original(program)),
                                None,
                                false,
                            )
                        }
                        Guest::StackElf { elf, entry } => {
                            let raw = load::read_elf(elf)?;
                            let image = ir_image::elf::Executable::load(&raw, None)?;
                            let contract = contract::read(
                                contract,
                                None,
                                options.max_bytes,
                                Some(&arch_common::abi::SYSV),
                            )?;
                            let is_stack_elf_return = contract.binary_exit
                                == ir_sat::spec::BinaryExit::Return
                                && contract.regions.is_empty()
                                && contract.binary_args.is_empty();
                            let at = match entry {
                                StackEntry::Symbol(name) => {
                                    crate::inspect::elf_symbol(&image, name)?
                                }
                                StackEntry::Pc(pc) => ir_core::provenance::Address {
                                    context: arch_common::registers::x86::LONG,
                                    pc,
                                },
                            };
                            let prepared = export::prepare(at, options.dependencies, |entry| {
                                x86_program(&image, &raw, entry, mxcsr, options.lift_budget)
                            })?;
                            let binary = prepared.program().original().function().clone();
                            let mut contract = contract;
                            contract.symbolic_undefined_flags = true;
                            let ctx = options.axioms.map(|_| (raw, image));
                            (contract, binary, Some(prepared), ctx, is_stack_elf_return)
                        }
                        Guest::Pe { pe, entry } => {
                            let raw = load::read_elf(pe)?;
                            let image = ir_image::pe::Executable::load(&raw, None)?;
                            let contract = contract::read(
                                contract,
                                None,
                                options.max_bytes,
                                Some(&arch_common::abi::WIN64),
                            )?;

                            let at = match entry {
                                StackEntry::Symbol(name) => {
                                    crate::inspect::pe_symbol(&image, name)?
                                }
                                StackEntry::Pc(pc) => ir_core::provenance::Address {
                                    context: arch_common::registers::x86::LONG,
                                    pc,
                                },
                            };
                            let prepared = export::prepare(at, options.dependencies, |entry| {
                                ir_workbench::claim::receipts::pe_program(
                                    &image,
                                    &raw,
                                    entry,
                                    mxcsr,
                                    options.lift_budget,
                                )
                            })?;
                            let binary = prepared.program().original().function().clone();
                            let mut contract = contract;
                            contract.symbolic_undefined_flags = true;
                            (contract, binary, Some(prepared), None, false)
                        }
                        Guest::N64 { n64, entry } => {
                            let rom = ir_core::io::read_file(n64, ir_image::n64::MAX_ROM_BYTES)
                                .map_err(|e| format!("{}: {e}", n64.display()))?;
                            let image = ir_image::n64::Image::parse(rom)?;
                            let contract = contract::read(
                                contract,
                                None,
                                options.max_bytes,
                                Some(&arch_common::abi::O32),
                            )?;
                            let at = ir_core::provenance::Address {
                                context: arch_common::registers::mips::MIPS,
                                pc: entry,
                            };
                            let range = image.kernel_range();
                            let prepared = export::prepare(at, options.dependencies, |entry| {
                                ir_workbench::claim::receipts::n64_program(
                                    &image,
                                    entry,
                                    |site| {
                                        (site.context == arch_common::registers::mips::MIPS
                                            && site.pc.is_multiple_of(4)
                                            && range.contains(&site.pc))
                                        .then_some(range.end)
                                    },
                                    options.lift_budget,
                                )
                            })?;
                            let binary = prepared.program().original().function().clone();
                            (contract, binary, Some(prepared), None, false)
                        }
                        guest @ (Guest::Ir(_) | Guest::Raw { .. } | Guest::Fixture) => {
                            let abi = match guest {
                                Guest::Ir(_) => None,
                                Guest::Raw { .. } | Guest::Fixture => {
                                    Some(&arch_common::abi::AAPCS)
                                }
                                Guest::Elf { .. }
                                | Guest::StackElf { .. }
                                | Guest::Pe { .. }
                                | Guest::N64 { .. } => {
                                    unreachable!("binary image handled above")
                                }
                            };
                            let contract = contract::read(contract, None, options.max_bytes, abi)?;
                            if abi.is_some() && needs_live_gba(&contract) {
                                if aligned {
                                    return Err("machine returns and entry_sp require the lossless GBA lift".into());
                                }
                                let program = load::raw_program(guest, options.lift_budget)?;
                                let binary = program.original().function().clone();
                                (
                                    contract,
                                    binary,
                                    Some(export::Prepared::original(program)),
                                    None,
                                    false,
                                )
                            } else {
                                (
                                    contract,
                                    load::guest(guest, aligned, options.lift_budget)?,
                                    None,
                                    None,
                                    false,
                                )
                            }
                        }
                    };
                    (
                        binary,
                        spec,
                        contract,
                        demo::SamplePlan::Default,
                        summary,
                        axiom_ctx,
                        is_stack_elf_return,
                    )
                }
                Input::Demo {
                    name,
                    real,
                    mutant,
                    inductive,
                    invariant,
                    entry_range,
                    extra_results,
                } => {
                    let checkout = real;
                    let demo::Loaded {
                        binary,
                        spec,
                        mut contract,
                        samples,
                        export,
                    } = demo::load_lifting(
                        name,
                        checkout,
                        mutant,
                        aligned,
                        options.lift_budget,
                        package,
                        demo::ExtraResults::new(extra_results, entry_range),
                    )?;
                    let bytes = contract
                        .regions
                        .iter()
                        .try_fold(0usize, |total, r| total.checked_add(r.bytes.len()));
                    if bytes.is_none_or(|bytes| bytes > options.max_bytes) {
                        return Err(format!(
                            "the {name} contract's regions exceed the {}-byte budget",
                            options.max_bytes
                        )
                        .into());
                    }
                    if let Some(EntryRange { register, lo, hi }) = entry_range {
                        let init = contract.registers.get(&register).cloned();
                        let (width, was_lo, was_hi) = match init {
                            Some(ir_sat::spec::WordInit::Range { lo: l, hi: h }) => {
                                if l.width().bits() > 64 {
                                    return Err(format!(
                                        "{name} register r{} exceeds 64-bit entry range",
                                        register.0
                                    )
                                    .into());
                                }
                                (l.width(), l.low_u64(), h.low_u64())
                            }
                            Some(ir_sat::spec::WordInit::Full(w)) => {
                                if w.bits() > 64 {
                                    return Err(format!(
                                        "{name} register r{} exceeds 64-bit entry range",
                                        register.0
                                    )
                                    .into());
                                }
                                (w, 0, u64::MAX >> (64 - w.bits()))
                            }
                            _ => {
                                return Err(format!(
                                    "{name} has no ranged entry register r{}",
                                    register.0
                                )
                                .into());
                            }
                        };
                        if lo > hi || lo < was_lo || hi > was_hi {
                            return Err(format!(
                                "entry range must narrow r{}'s domain {was_lo:#x}..={was_hi:#x}",
                                register.0
                            )
                            .into());
                        }
                        contract.registers.insert(
                            register,
                            ir_sat::spec::WordInit::range(
                                ir_core::ast::Bits::from_u64(width, lo),
                                ir_core::ast::Bits::from_u64(width, hi),
                            )?,
                        );
                        narrowed = Some((register, lo..=hi));
                    }
                    if inductive {
                        let binary = &binary;
                        contract.loops =
                            demo::loop_annotations(name, checkout, binary, invariant, houdini)?;
                    }
                    (binary, spec, contract, samples, export, None, false)
                }
            };
        if let Some(claim) = options.guarded_return {
            export::predicate(&mut contract, &spec, claim)?;
        }
        if let Some(prepared) = &summary {
            prepared.bind(&mut contract, options.max_bytes)?;
        }
        if let Some(path) = options.axioms {
            let (Some((raw, image)), Some(prepared)) = (&axiom_lift_ctx, &summary) else {
                return Err("site axioms require an x86 ELF image".into());
            };
            let (plan, _) =
                super::proof::load_site_axioms(path, prepared.program(), image, |at| {
                    x86_program(image, raw, at, mxcsr, options.lift_budget)
                })?;
            contract.site_axioms = Some(plan);
        }
        Ok(Self {
            binary,
            specification: spec,
            contract,
            samples,
            prepared: summary,
            narrowed,
            aligned,
            stack_return: is_stack_elf_return,
        })
    }
    pub fn binary(&self) -> &Function {
        &self.binary
    }
    pub fn specification(&self) -> &Function {
        &self.specification
    }
    pub fn contract(&self) -> &Contract {
        &self.contract
    }
    pub fn prepared(&self) -> Option<&export::Prepared> {
        self.prepared.as_ref()
    }
    fn limits(&self, mut limits: ExactLimits) -> ExactLimits {
        limits.drat |= self.stack_return;
        limits
    }
    fn explain(&self, error: String) -> String {
        if self.stack_return
            && let Err(frame) =
                ir_analysis::frame::check_stack_return(&self.binary, &arch_common::abi::SYSV)
        {
            return format!("{frame}: {error}");
        }
        error
    }
    pub fn exact(&self, limits: ExactLimits) -> std::result::Result<Proof, String> {
        if self.contract.site_axioms.is_some() {
            return Err("use exact_with_axioms for conditional site evidence".into());
        }
        let mut obligations = Vec::new();
        let mut telemetry = Default::default();
        let verdict = spec::exact_with_telemetry(
            &self.binary,
            &self.specification,
            &self.contract,
            self.limits(limits),
            &mut obligations,
            Some(&mut telemetry),
        )
        .map_err(|e| self.explain(e))?;
        let scope = match &verdict {
            Verdict::ProvedEquivalent { certificate } => Some(ProofScope::proved(
                &self.contract,
                certificate,
                Termination::Total,
            )),
            Verdict::ProvedPartial { certificate } => Some(ProofScope::proved(
                &self.contract,
                certificate,
                Termination::Partial,
            )),
            Verdict::Counterexample(_)
            | Verdict::InvariantFailed(_)
            | Verdict::DifferentialPassed { .. } => None,
        };
        Ok(Proof {
            verdict,
            scope,
            obligations,
            telemetry,
        })
    }
    pub fn exact_with_axioms(
        &self,
        limits: ExactLimits,
    ) -> std::result::Result<spec::axioms::AxiomVerdict, String> {
        spec::axioms::exact_with_axioms(
            &self.binary,
            &self.specification,
            &self.contract,
            self.limits(limits),
        )
    }
    pub fn synthesize(
        &mut self,
        limits: ExactLimits,
        options: spec::HoudiniOptions,
    ) -> std::result::Result<spec::Synthesis, String> {
        let found = spec::synthesize(
            &self.binary,
            &self.specification,
            &self.contract,
            self.limits(limits),
            options,
        )
        .map_err(|e| self.explain(e))?;
        self.contract.loops.clone_from(&found.loops);
        Ok(found)
    }
    /// Return requests only; publication and admission always re-check them against the original bodies.
    pub fn requests(
        self,
        certificate: &spec::Certificate,
    ) -> std::result::Result<Vec<Request>, Refusal> {
        if self.aligned {
            return Err(Refusal::Invalid(
                "aligned-load lifts cannot publish machine receipts".into(),
            ));
        }
        export::package(
            self.prepared,
            &self.binary,
            &self.specification,
            &self.contract,
            certificate,
        )
    }
    pub fn sample(&self, options: DifferentialOptions) -> std::result::Result<Verdict, String> {
        let keep = |&(reg, value): &(RegId, u64)| {
            self.narrowed
                .as_ref()
                .is_none_or(|(r, range)| *r != reg || range.contains(&value))
        };
        spec::differential_with_register_cases(
            &self.binary,
            &self.specification,
            &self.contract,
            options,
            |n| self.samples.overrides(n).filter(keep),
        )
    }
    pub fn witness(
        &self,
        mismatch: &Counterexample,
        seed: Option<u64>,
    ) -> std::result::Result<Vec<u8>, String> {
        contract::encode_witness(mismatch, &self.contract, self.aligned, seed)
    }
    pub fn replay(&self, bytes: &[u8], block_budget: u64) -> std::result::Result<Replay, String> {
        let (inputs, undef_flags) = contract::decode_witness(bytes, &self.contract, self.aligned)?;
        let replay = if self.contract.site_axioms.is_some() {
            spec::replay_with_axioms_and_choices
        } else {
            spec::replay_with_choices
        };
        let (binary_outputs, spec_outputs) = replay(
            &self.binary,
            &self.specification,
            &self.contract,
            &inputs,
            block_budget,
            &undef_flags,
        )?;
        if binary_outputs == spec_outputs {
            Ok(Replay::Agrees(binary_outputs))
        } else {
            Ok(Replay::Differs(Box::new(Counterexample {
                inputs,
                binary_outputs,
                spec_outputs,
                case: None,
                undef_flags,
            })))
        }
    }
}
