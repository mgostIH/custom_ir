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
    for reg in &d.registers {
        reg.validate().map_err(Refusal::Invalid)?;
    }
    Ok(())
}

pub(super) fn precondition_record(p: &Precondition) -> Result<wire::PreconditionRecord, Refusal> {
    let mut conjuncts = Vec::with_capacity(p.conjuncts.len());
    for req in &p.conjuncts {
        conjuncts.push(match req {
            Requirement::Predicate(pred) => {
                let mut arguments = Vec::with_capacity(pred.arguments().len());
                for arg in pred.arguments() {
                    arguments.push(match arg {
                        ValueSource::Register { when: Moment::Entry, reg } => {
                            wire::ValueSourceRecord::Register {
                                when: wire::MomentRecord::Entry,
                                reg: *reg,
                            }
                        }
                        ValueSource::Bytes { when: Moment::Entry, range, endian } => {
                            wire::ValueSourceRecord::Bytes {
                                when: wire::MomentRecord::Entry,
                                range: *range,
                                endian: *endian,
                            }
                        }
                        ValueSource::Constant(bits) => wire::ValueSourceRecord::Constant {
                            width: bits.width(),
                            bytes: wire::encode_bits_le(bits),
                        },
                        ValueSource::Register { when: Moment::Exit, .. }
                        | ValueSource::Bytes { when: Moment::Exit, .. } => {
                            return Err(Refusal::Invalid("exit value in entry precondition".into()));
                        }
                        ValueSource::Parameter(_) => {
                            return Err(Refusal::Invalid("unbound parameter in domain precondition".into()));
                        }
                    });
                }
                wire::RequirementRecord::Predicate(wire::PredicateRecord {
                    body: *ir_key(pred.body().function()).bytes(),
                    arguments,
                })
            }
            Requirement::Mapped { range, write } => wire::RequirementRecord::Mapped {
                range: *range,
                write: *write,
            },
            Requirement::Aligned { base, alignment } => wire::RequirementRecord::Aligned {
                base: *base,
                alignment: *alignment,
            },
            Requirement::NonWrapping(range) => wire::RequirementRecord::NonWrapping(*range),
            Requirement::Disjoint(a, b) => wire::RequirementRecord::Disjoint(*a, *b),
            Requirement::StackCongruent => wire::RequirementRecord::StackCongruent,
            Requirement::ValidReturnToken => wire::RequirementRecord::ValidReturnToken,
            Requirement::Immutable { range, content } => wire::RequirementRecord::Immutable {
                range: *range,
                content: *content.bytes(),
            },
        });
    }
    Ok(wire::PreconditionRecord { conjuncts })
}

pub(super) fn decode_precondition(
    r: &wire::PreconditionRecord,
    d: &wire::Domain,
    read: &mut impl FnMut(&wire::Digest) -> Result<Function, Refusal>,
) -> Result<Precondition, Refusal> {
    let widths: BTreeMap<RegId, Width> = d.registers.iter().map(|e| (e.reg, e.width)).collect();
    let mapped = d
        .regions
        .iter()
        .filter(|reg| reg.kind != wire::RegionKind::MmioWrite)
        .map(|reg| reg.span)
        .collect::<Vec<_>>();
    let mut conjuncts = Vec::with_capacity(r.conjuncts.len());
    for req in &r.conjuncts {
        conjuncts.push(match req {
            wire::RequirementRecord::Predicate(pred) => {
                let mut arguments = Vec::with_capacity(pred.arguments.len());
                for arg in &pred.arguments {
                    arguments.push(match arg {
                        wire::ValueSourceRecord::Register { when: wire::MomentRecord::Entry, reg } => {
                            ValueSource::Register {
                                when: Moment::Entry,
                                reg: *reg,
                            }
                        }
                        wire::ValueSourceRecord::Bytes { when: wire::MomentRecord::Entry, range, endian } => {
                            ValueSource::Bytes {
                                when: Moment::Entry,
                                range: *range,
                                endian: *endian,
                            }
                        }
                        wire::ValueSourceRecord::Constant { width, bytes } => {
                            ValueSource::Constant(wire::decode_bits_le(*width, bytes)?)
                        }
                        wire::ValueSourceRecord::Register { when: wire::MomentRecord::Exit, .. }
                        | wire::ValueSourceRecord::Bytes { when: wire::MomentRecord::Exit, .. } => {
                            return Err(Refusal::Invalid("exit value in entry precondition".into()));
                        }
                        wire::ValueSourceRecord::Parameter(_) => {
                            return Err(Refusal::Invalid("unbound parameter in domain precondition".into()));
                        }
                    });
                }
                let body = OwnedVerifiedFunction::verify(read(&pred.body)?)
                    .map_err(|e| Refusal::Invalid(e.to_string()))?;
                Requirement::Predicate(Predicate::check_mapped(
                    Arc::new(body),
                    arguments.into(),
                    Moment::Entry,
                    &widths,
                    &[],
                    &mapped,
                )?)
            }
            wire::RequirementRecord::Mapped { range, write } => Requirement::Mapped {
                range: *range,
                write: *write,
            },
            wire::RequirementRecord::Aligned { base, alignment } => Requirement::Aligned {
                base: *base,
                alignment: *alignment,
            },
            wire::RequirementRecord::NonWrapping(range) => Requirement::NonWrapping(*range),
            wire::RequirementRecord::Disjoint(a, b) => Requirement::Disjoint(*a, *b),
            wire::RequirementRecord::StackCongruent => Requirement::StackCongruent,
            wire::RequirementRecord::ValidReturnToken => Requirement::ValidReturnToken,
            wire::RequirementRecord::Immutable { range, content } => Requirement::Immutable {
                range: *range,
                content: Key::from_digest(*content),
            },
        });
    }
    Ok(Precondition {
        conjuncts: conjuncts.into(),
    })
}

pub(super) fn domain(c: &Contract) -> Result<wire::Domain, Refusal> {
    let mut registers = Vec::new();
    for (&reg, v) in &c.registers {
        v.validate().map_err(Refusal::Invalid)?;
        let width = v.width();
        let canonical = v.clone().canonical().map_err(Refusal::Invalid)?;
        let init = match canonical {
            WordInit::Full(_) => wire::RegisterInit::Full,
            WordInit::Fixed(x) => wire::RegisterInit::Fixed {
                bytes: wire::encode_bits_le(&x),
            },
            WordInit::Range { lo, hi } => wire::RegisterInit::Range {
                lo: wire::encode_bits_le(&lo),
                hi: wire::encode_bits_le(&hi),
            },
        };
        registers.push(wire::RegisterDomain { reg, width, init });
    }
    let mut regions: Vec<_> = c
        .regions
        .iter()
        .map(|r| {
            Ok::<_, Refusal>(wire::Region {
                span: ByteSpan::absolute(r.base, r.bytes.len() as u64)?,
                bytes: r.bytes.iter().map(|b| (b.value, b.free)).collect(),
                kind: match r.kind {
                    spec::RegionKind::ReadOnly => wire::RegionKind::ReadOnly,
                    spec::RegionKind::Ram => wire::RegionKind::Ram,
                    spec::RegionKind::ObservedRam => wire::RegionKind::ObservedRam,
                    spec::RegionKind::MmioWrite => wire::RegionKind::MmioWrite,
                },
            })
        })
        .collect::<Result<_, _>>()?;
    regions.sort_by_key(|r| r.span);
    Ok(wire::Domain {
        registers,
        regions,
        gba: c.binary_bus == Bus::Gba,
        target: match c.binary_exit {
            BinaryExit::Return => None,
            BinaryExit::Indirect(a) => Some(a.into()),
        },
        requires: c.requires.as_ref().map(precondition_record).transpose()?,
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
            contract.registers.entry(sp).or_insert(WordInit::Full(Width::B64));
        }
        let domain = domain(&contract)?;
        // The wire domain represents a singleton and full width canonically.
        for init in contract.registers.values_mut() {
            *init = init.clone().canonical().map_err(Refusal::Invalid)?;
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

fn input(arg: &Source) -> Result<wire::Input, Refusal> {
    Ok(match arg {
        Source::Constant(v) => wire::Input::Constant(v.width(), wire::encode_bits_le(v)),
        Source::Register(r) => wire::Input::Register(*r),
        Source::Memory(m) => wire::Input::Memory(wire::MemoryWord::absolute(m.address, m.width, m.endian)?),
    })
}
fn output(place: Output) -> Result<wire::Output, Refusal> {
    Ok(match place {
        Output::Register(r) => wire::Output::Register(r),
        Output::Memory(m) => wire::Output::Memory(wire::MemoryWord::absolute(m.address, m.width, m.endian)?),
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
            binary_args: c.binary_args.iter().map(input).collect::<Result<_, _>>()?,
            spec_args: c.spec_args.iter().map(input).collect::<Result<_, _>>()?,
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

fn source(v: &wire::Input) -> Result<Source, Refusal> {
    Ok(match v {
        wire::Input::Register(r) => Source::Register(*r),
        wire::Input::Memory(m) => Source::Memory(MemoryWord {
            address: m.absolute_address()?,
            width: m.width()?,
            endian: m.endian,
        }),
        wire::Input::Constant(w, b) => Source::Constant(wire::decode_bits_le(*w, b)?),
    })
}
fn place(v: &wire::Output) -> Result<Output, Refusal> {
    Ok(match v {
        wire::Output::Register(r) => Output::Register(*r),
        wire::Output::Memory(m) => Output::Memory(MemoryWord {
            address: m.absolute_address()?,
            width: m.width()?,
            endian: m.endian,
        }),
        wire::Output::Return(n) => Output::Return(*n as usize),
    })
}
fn cut_value(v: &wire::CutValue) -> Result<spec::CutValue, Refusal> {
    use wire::CutValue::*;
    Ok(match v {
        Entry(r) => spec::CutValue::Entry(*r),
        Register(r) => spec::CutValue::Register(*r),
        Param(n) => spec::CutValue::Param(*n as usize),
        Memory(m) => spec::CutValue::Memory(MemoryWord {
            address: m.absolute_address()?,
            width: m.width()?,
            endian: m.endian,
        }),
        EntryMemory(m) => spec::CutValue::EntryMemory(MemoryWord {
            address: m.absolute_address()?,
            width: m.width()?,
            endian: m.endian,
        }),
    })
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
                        args: x.args.iter().map(cut_value).collect::<Result<_, _>>()?,
                    })
                });
                let invariant = expressions.next().ok_or(Refusal::UnavailableProof)??;
                let extra = expressions.collect::<Result<_, _>>()?;
                let variant = match &cut.ranking {
                    Some((x, signed)) => Some(spec::Measure {
                        function: read(&x.body)?,
                        args: x.args.iter().map(cut_value).collect::<Result<_, _>>()?,
                        signed: *signed,
                    }),
                    None => None,
                };
                let split = cut.split.as_ref().map(|(v, cases)| {
                    Ok::<_, Refusal>(spec::Split {
                        value: cut_value(v)?,
                        cases: cases.clone(),
                    })
                }).transpose()?;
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
        .map(|entry| {
            let init = match &entry.init {
                wire::RegisterInit::Full => WordInit::Full(entry.width),
                wire::RegisterInit::Fixed { bytes } => {
                    WordInit::Fixed(wire::decode_bits_le(entry.width, bytes)?)
                }
                wire::RegisterInit::Range { lo, hi } => WordInit::range(
                    wire::decode_bits_le(entry.width, lo)?,
                    wire::decode_bits_le(entry.width, hi)?,
                )?,
            };
            Ok::<_, Refusal>((entry.reg, init))
        })
        .collect::<Result<_, _>>()?;
    let postcondition = if let Some(expr) = &i.predicate {
        let mut widths: BTreeMap<RegId, Width> = d.registers.iter().map(|r| (r.reg, r.width)).collect();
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
    let requires = d
        .requires
        .as_ref()
        .map(|req| decode_precondition(req, d, &mut read))
        .transpose()?;
    let contract = Contract {
        registers,
        regions: d.regions.iter().map(super::region).collect::<Result<_, _>>()?,
        binary_args: i.binary_args.iter().map(source).collect::<Result<_, _>>()?,
        spec_args: i.spec_args.iter().map(source).collect::<Result<_, _>>()?,
        outputs: i.outputs.iter().map(|(a, b)| Ok::<_, Refusal>((place(a)?, place(b)?))).collect::<Result<_, _>>()?,
        preserved: i.preserved.clone(),
        binary_exit: d.target.map_or(BinaryExit::Return, |a| BinaryExit::Indirect(a.into())),
        binary_bus: bus(d.gba),
        spec_bus: bus(i.spec_gba),
        loops,
        requires,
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
