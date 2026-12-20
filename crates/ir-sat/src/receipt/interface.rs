//! Conversion of explicit verify observations to canonical, replayable proposals.
//! The scalar specification is not a machine state transformer. Its result writes
//! are compiled into a residual transition retaining all unobserved machine effects.
use super::*;
use crate::spec::{self, BinaryExit, Bus, Contract, MemoryWord, Output, Source, WordInit};
use ir_core::ast::{Op, Width};

#[derive(Clone, Debug)]
pub(super) struct Interface {
    pub spec: Arc<OwnedVerifiedFunction>,
    pub contract: Contract,
    pub stack_return: bool,
}

pub(super) fn validate_registers(d: &wire::Domain) -> Result<(), Refusal> {
    for &(_, width, lo, hi) in &d.registers {
        if width.bits() > 64 { return Err(Refusal::UnsupportedObservation); }
        if lo > hi || hi > u64::MAX >> (64 - width.bits()) {
            return Err(Refusal::Invalid("register range outside width".into()));
        }
    }
    Ok(())
}

pub(super) fn domain(c: &Contract) -> Result<wire::Domain, Refusal> {
    let mut registers = Vec::new();
    for (&r, v) in &c.registers {
        let w = v.width();
        if w.bits() > 64 {
            return Err(Refusal::UnsupportedObservation);
        }
        let (lo, hi) = match v {
            WordInit::Fixed(x) => (x.low_u64(), x.low_u64()),
            WordInit::Range { lo, hi, .. } => (*lo, *hi),
        };
        registers.push((r, w, lo, hi));
    }
    let mut regions: Vec<_> = c
        .regions
        .iter()
        .map(|r| wire::Region {
            base: r.base,
            bytes: r.bytes.iter().map(|b| (b.value, b.free)).collect(),
            kind: match r.kind {
                spec::RegionKind::ReadOnly => wire::RegionKind::ReadOnly,
                spec::RegionKind::Ram => wire::RegionKind::Ram,
                spec::RegionKind::ObservedRam => wire::RegionKind::ObservedRam,
                spec::RegionKind::MmioWrite => wire::RegionKind::MmioWrite,
            },
        })
        .collect();
    regions.sort_by_key(|r| r.base);
    Ok(wire::Domain {
        registers,
        regions,
        gba: c.binary_bus == Bus::Gba,
        target: match c.binary_exit {
            BinaryExit::Return => None,
            BinaryExit::Indirect(a) => Some(a.into()),
        },
    })
}

pub(super) fn observation(c: &Contract, d: &wire::Domain, binary: &Function) -> Result<Observation, Refusal> {
    let mut regs: BTreeSet<_> = c.preserved.iter().copied().collect();
    let mut words = BTreeSet::new();
    for (out, _) in &c.outputs {
        match out {
            Output::Register(r) => {
                regs.insert(*r);
            }
            Output::Memory(m) => {
                words.insert(ByteSpan::absolute(m.address, u64::from(m.width.bits() / 8))?);
            }
            Output::Return(_) => (),
        }
    }
    if let Some(predicate) = &c.postcondition {
        for arg in predicate.arguments() {
            if let ValueSource::Register {
                when: Moment::Exit,
                reg,
            } = arg
            {
                regs.insert(*reg);
            }
        }
    }
    Ok(Observation {
        registers: regs.into_iter().collect(),
        words: words.into_iter().collect(),
        returned: binary.returns.clone().into(),
        exits: ExitObservation::ReturnAndTarget,
        host: HostContract {
            address: if d.gba {
                AddressRule::GbaPhysical
            } else {
                AddressRule::Flat64
            },
            immutable_write: ImmutableWrite::RejectContractViolation,
            fault: FaultPolicy::RequireCompletion,
            stack: StackPolicy::Flat,
            events: EventPolicy::OrderedStores,
            memory: MemoryObservation::Selected,
            mapping: d.key(),
            policy_version: VERSION.memory,
        },
    })
}

impl Request {
    pub fn verification(
        program: Program,
        specification: Function,
        mut contract: Contract,
        method: ExactMethod,
    ) -> Result<Self, Refusal> {
        let spec = Arc::new(OwnedVerifiedFunction::verify(specification).map_err(|e| Refusal::Invalid(e.to_string()))?);
        contract.regions.sort_by_key(|r| r.base);
        contract.calls = None;
        let stack_return = program.machine_body().is_some() && contract.binary_exit == BinaryExit::Return;
        if stack_return && !matches!(program.boundary().map(|b| b.storage()), Some(arch_common::call::ReturnStorage::Stack { .. })) {
            return Err(Refusal::AbiMismatch);
        }
        if stack_return {
            let sp = program.machine_body().ok_or(Refusal::AbiMismatch)?.sp;
            contract.registers.entry(sp).or_insert(WordInit::Range {
                width: Width::B64, lo: 0, hi: u64::MAX,
            });
        }
        let domain = domain(&contract)?;
        // The wire domain represents a singleton once. Regenerate the same
        // obligation for either CLI spelling and when reopening the package.
        for init in contract.registers.values_mut() {
            if let WordInit::Range { width, lo, hi } = *init
                && lo == hi
            {
                *init = WordInit::Fixed(Bits::from_u64(width, lo));
            }
        }
        let loops = std::mem::take(&mut contract.loops);
        let model = transition::residual(&program, spec.function(), &contract)?;
        Ok(Self {
            program,
            domain,
            method,
            model,
            loops,
            premises: Vec::new(),
            interface: Some(Interface {
                spec,
                contract,
                stack_return,
            }),
        })
    }
}

/// Parameter bindings are assumptions of a projected relation too. A bare
/// parameter is not an independent input once an interface supplies it.
pub(super) fn argument_guards(f: &Function, c: &Contract) -> Result<Vec<Requirement>, Refusal> {
    if c.binary_args.is_empty() { return Ok(Vec::new()); }
    let widths = c.registers.iter().map(|(&r,v)| (r,v.width())).collect();
    let params: Vec<_> = f.params.iter().map(|p| p.width).collect();
    let mapped = c.regions.iter().filter(|r| r.kind != spec::RegionKind::MmioWrite)
        .map(|r| ByteSpan::absolute(r.base, r.bytes.len() as u64)).collect::<Result<Vec<_>, _>>()?;
    c.binary_args.iter().enumerate().map(|(n, source)| {
        let width = params.get(n).ok_or(Refusal::UnsupportedObservation)?;
        let arg = match source {
            Source::Constant(v) => ValueSource::Constant(v.clone()),
            Source::Register(reg) => ValueSource::Register { when: Moment::Entry, reg: *reg },
            Source::Memory(m) => ValueSource::Bytes { when: Moment::Entry,
                range: ByteSpan::absolute(m.address, u64::from(m.width.bits()/8))?, endian: m.endian },
        };
        let body = ir_core::text::parse(&format!("fn @binding(%x:{width},%y:{width}) -> bv1 {{ entry:\n %same:bv1 = eq %x,%y\n ret %same }}"))?;
        let body = OwnedVerifiedFunction::verify(body).map_err(|e| Refusal::Invalid(e.to_string()))?;
        Ok(Requirement::Predicate(Predicate::check_mapped(Arc::new(body),
            Box::new([ValueSource::Parameter(n as u32), arg]), Moment::Entry, &widths, &params, &mapped)?))
    }).collect()
}

fn input(arg: &Source) -> wire::Input {
    match arg {
        Source::Constant(v) => wire::Input::Constant(v.width(), v.to_le_bytes()),
        Source::Register(r) => wire::Input::Register(*r),
        Source::Memory(m) => wire::Input::Memory(m.address, m.width, m.endian),
    }
}
fn output(place: Output) -> Result<wire::Output, Refusal> {
    Ok(match place {
        Output::Register(r) => wire::Output::Register(r),
        Output::Memory(m) => wire::Output::Memory(m.address, m.width, m.endian),
        Output::Return(n) => wire::Output::Return(n.try_into().map_err(|_| Refusal::UnsupportedObservation)?),
    })
}
impl Interface {
    pub fn record(&self) -> Result<wire::Interface, Refusal> {
        let c = &self.contract;
        let predicate = if let Some(p) = &c.postcondition {
            let args = p
                .arguments()
                .iter()
                .map(|v| match v {
                    ValueSource::Register {
                        when: Moment::Entry,
                        reg,
                    } => Ok(wire::CutValue::Entry(*reg)),
                    ValueSource::Register {
                        when: Moment::Exit,
                        reg,
                    } => Ok(wire::CutValue::Register(*reg)),
                    ValueSource::Bytes { .. } | ValueSource::Parameter(_) | ValueSource::Constant(_) => {
                        Err(Refusal::UnsupportedObservation)
                    }
                })
                .collect::<Result<_, _>>()?;
            Some(wire::Expression {
                body: *ir_key(p.body().function()).bytes(),
                args,
            })
        } else {
            None
        };
        Ok(wire::Interface {
            spec: *ir_key(self.spec.function()).bytes(),
            spec_gba: c.spec_bus == Bus::Gba,
            binary_args: c.binary_args.iter().map(input).collect(),
            spec_args: c.spec_args.iter().map(input).collect(),
            outputs: c
                .outputs
                .iter()
                .map(|&(a, b)| Ok((output(a)?, output(b)?)))
                .collect::<Result<_, Refusal>>()?,
            preserved: c.preserved.clone(),
            predicate,
            stack_return: self.stack_return,
        })
    }
}

fn source(v: &wire::Input) -> Source {
    match v {
        wire::Input::Register(r) => Source::Register(*r),
        wire::Input::Memory(address, width, endian) => Source::Memory(MemoryWord {
            address: *address,
            width: *width,
            endian: *endian,
        }),
        wire::Input::Constant(w, b) => Source::Constant(Bits::from_le_bytes(*w, b)),
    }
}
fn place(v: &wire::Output) -> Output {
    match v {
        wire::Output::Register(r) => Output::Register(*r),
        wire::Output::Memory(address, width, endian) => Output::Memory(MemoryWord {
            address: *address,
            width: *width,
            endian: *endian,
        }),
        wire::Output::Return(n) => Output::Return(*n as usize),
    }
}
fn cut_value(v: &wire::CutValue) -> spec::CutValue {
    use wire::CutValue::*;
    match *v {
        Entry(r) => spec::CutValue::Entry(r),
        Register(r) => spec::CutValue::Register(r),
        Param(n) => spec::CutValue::Param(n as usize),
        Memory(address, width, endian) => spec::CutValue::Memory(MemoryWord { address, width, endian }),
        EntryMemory(address, width, endian) => spec::CutValue::EntryMemory(MemoryWord { address, width, endian }),
    }
}

pub(super) fn decode(
    program: Program,
    claim: &wire::ClaimRecord,
    proof: &wire::ProofRecord,
    mut read: impl FnMut(&wire::Digest) -> Result<Function, Refusal>,
) -> Result<Request, Refusal> {
    use wire::ExactRecord::*;
    let EvidenceRecord::Exact(exact) = &proof.evidence else {
        return Err(Refusal::UnavailableProof);
    };
    let mut loops = vec![];
    let method = match exact {
        ExactSatDrat { .. } => ExactMethod::ExactSatDrat,
        ExactSmtUnsat { .. } => ExactMethod::ExactSmtUnsat,
        ExactExhaustive { .. } => ExactMethod::ExactExhaustive,
        ExactInductive { cuts, .. } => {
            for cut in cuts {
                let mut expressions = cut.invariants.iter().map(|x| {
                    Ok::<_, Refusal>(spec::Predicate {
                        function: read(&x.body)?,
                        args: x.args.iter().map(cut_value).collect(),
                    })
                });
                let invariant = expressions.next().ok_or(Refusal::UnavailableProof)??;
                let extra = expressions.collect::<Result<_, _>>()?;
                let variant = match &cut.ranking {
                    Some((x, signed)) => Some(spec::Measure {
                        function: read(&x.body)?,
                        args: x.args.iter().map(cut_value).collect(),
                        signed: *signed,
                    }),
                    None => None,
                };
                let split = cut.split.as_ref().map(|(v, cases)| spec::Split {
                    value: cut_value(v),
                    cases: cases.clone(),
                });
                loops.push(spec::LoopAnnotation {
                    header: cut.header.0 as usize,
                    invariant,
                    extra,
                    variant,
                    split,
                });
            }
            ExactMethod::ExactInductive
        }
    };
    let premises = claim.declarations.iter().map(Axiom::try_from).collect::<Result<Vec<_>, _>>()?;
    let d = &claim.domain;
    validate_registers(d)?;
    let Some(i) = &claim.interface else {
        let mut r = Request::new(program, read(&claim.model)?, d.clone(), method)?;
        r.loops = loops;
        r.premises = premises;
        return Ok(r);
    };
    let registers = d
        .registers
        .iter()
        .map(|&(r, width, lo, hi)| {
            (
                r,
                if lo == hi {
                    WordInit::Fixed(Bits::from_u64(width, lo))
                } else {
                    WordInit::Range { width, lo, hi }
                },
            )
        })
        .collect();
    let postcondition = if let Some(expr) = &i.predicate {
        let mut widths: BTreeMap<RegId, Width> = d.registers.iter().map(|&(r, w, _, _)| (r, w)).collect();
        for inst in program.original().function().blocks.iter().flat_map(|b| &b.insts) {
            if let Op::WriteReg(r, w) = inst.op {
                widths.insert(r, w);
            }
        }
        let args = expr
            .args
            .iter()
            .map(|v| match v {
                wire::CutValue::Entry(r) => Ok(ValueSource::Register {
                    when: Moment::Entry,
                    reg: *r,
                }),
                wire::CutValue::Register(r) => Ok(ValueSource::Register {
                    when: Moment::Exit,
                    reg: *r,
                }),
                wire::CutValue::Param(_) | wire::CutValue::Memory(..) | wire::CutValue::EntryMemory(..) => {
                    Err(Refusal::UnsupportedObservation)
                }
            })
            .collect::<Result<_, _>>()?;
        let body = OwnedVerifiedFunction::verify(read(&expr.body)?).map_err(|e| Refusal::Invalid(e.to_string()))?;
        Some(Predicate::check(Arc::new(body), args, Moment::Exit, &widths, &[])?)
    } else {
        None
    };
    let bus = |gba| if gba { Bus::Gba } else { Bus::Flat };
    let contract = Contract {
        registers,
        regions: d.regions.iter().map(super::region).collect(),
        binary_args: i.binary_args.iter().map(source).collect(),
        spec_args: i.spec_args.iter().map(source).collect(),
        outputs: i.outputs.iter().map(|(a, b)| (place(a), place(b))).collect(),
        preserved: i.preserved.clone(),
        binary_exit: d.target.map_or(BinaryExit::Return, |a| BinaryExit::Indirect(a.into())),
        binary_bus: bus(d.gba),
        spec_bus: bus(i.spec_gba),
        loops,
        postcondition,
        calls: None,
        site_axioms: None,
        symbolic_undefined_flags: matches!(
            program.machine(),
            MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus
        ),
    };
    let mut request = Request::verification(program, read(&i.spec)?, contract, method)?;
    request.premises = premises;
    Ok(request)
}
