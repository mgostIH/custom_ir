//! Conversion of explicit verify observations to canonical, replayable proposals.
//! The executable remains the original; only checked invocations may use the scalar relation.
use super::*;
use crate::spec::{self, BinaryExit, Bus, Contract, Output, Source, WordInit};
use ir_core::ast::{Op, Width};

#[derive(Clone, Debug)]
pub(super) struct Interface {
    pub spec: Arc<OwnedVerifiedFunction>,
    pub contract: Contract,
    pub stack_return: bool,
}

pub(super) fn to_word_init(entry: &wire::RegisterDomain) -> Result<WordInit, Refusal> {
    match &entry.init {
        wire::RegisterInit::Full => Ok(WordInit::Full(entry.width)),
        wire::RegisterInit::Fixed { bytes } => Ok(WordInit::Fixed(wire::decode_bits_le(entry.width, bytes)?)),
        wire::RegisterInit::Range { lo, hi } => Ok(WordInit::range(
            wire::decode_bits_le(entry.width, lo)?,
            wire::decode_bits_le(entry.width, hi)?,
        )?),
    }
}

pub(super) fn validate_registers(d: &wire::Domain) -> Result<(), Refusal> {
    for reg in &d.registers {
        reg.validate().map_err(Refusal::Invalid)?;
    }
    Ok(())
}

pub(super) fn precondition_record(p: &Precondition) -> Result<wire::PreconditionRecord, Refusal> {
    if p.conjuncts.is_empty() {
        return Err(Refusal::Invalid("empty entry precondition must be encoded as None".into()));
    }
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
            Requirement::Mapped { .. }
            | Requirement::Aligned { .. }
            | Requirement::NonWrapping(_)
            | Requirement::Disjoint(_, _)
            | Requirement::StackCongruent
            | Requirement::ValidReturnToken
            | Requirement::Immutable { .. } => {
                return Err(Refusal::Invalid("only pure entry predicates are supported in domain.requires".into()));
            }
        });
    }
    Ok(wire::PreconditionRecord { conjuncts })
}

pub(super) fn decode_precondition(
    r: &wire::PreconditionRecord,
    d: &wire::Domain,
    read: &mut impl FnMut(&wire::Digest) -> Result<Function, Refusal>,
) -> Result<Precondition, Refusal> {
    if r.conjuncts.is_empty() {
        return Err(Refusal::Invalid("empty entry precondition must be encoded as None".into()));
    }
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
            wire::RequirementRecord::Mapped { .. }
            | wire::RequirementRecord::Aligned { .. }
            | wire::RequirementRecord::NonWrapping(_)
            | wire::RequirementRecord::Disjoint(_, _)
            | wire::RequirementRecord::StackCongruent
            | wire::RequirementRecord::ValidReturnToken
            | wire::RequirementRecord::Immutable { .. } => {
                return Err(Refusal::Invalid("only pure entry predicates are supported in domain.requires".into()));
            }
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
                span: r.span,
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
            BinaryExit::Return | BinaryExit::MachineReturn => None,
            BinaryExit::Indirect(a) => Some(a.into()),
        },
        requires: c.requires.as_ref().map(precondition_record).transpose()?,
    })
}

pub(super) fn observation_for(
    c: &Contract,
    d: &wire::Domain,
    binary: &Function,
    machine: MachineKind,
) -> Result<Observation, Refusal> {
    let stack = if c.binary_exit == BinaryExit::MachineReturn && let Some(p) = &c.machine
        && let Some(abi) = p.stack_abi() {
        let above = u64::from(abi.call_return_stack_adjust) + u64::from(abi.call_stack_home);
        let below = c.regions.iter().filter(|r| r.span.base == Base::EntrySp && r.span.displacement <= 0
            && matches!(r.kind, spec::RegionKind::Ram | spec::RegionKind::ObservedRam)
            && i128::from(r.span.displacement) + i128::from(r.span.len.get()) >= i128::from(above))
            .map(|r| r.span.displacement.unsigned_abs()).max().ok_or(Refusal::MappingMismatch)?;
        StackPolicy::ReturnWindow { below, above: above.try_into().map_err(|_| Refusal::AbiMismatch)? }
    } else { StackPolicy::Flat };
    let address = if matches!(stack, StackPolicy::ReturnWindow { .. }) {
        AddressRule::X86Canonical48
    } else if d.gba {
        AddressRule::GbaPhysical
    } else if machine == MachineKind::MipsO32N64 {
        AddressRule::MipsSignExtended32
    } else {
        AddressRule::Flat64
    };
    let mut regs: BTreeSet<_> = c.preserved.iter().copied().collect();
    let mut words = BTreeSet::new();
    for (out, _) in &c.outputs {
        match out {
            Output::Register(r) => {
                regs.insert(*r);
            }
            Output::Memory(m) => {
                words.insert(m.span);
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
            address,
            immutable_write: ImmutableWrite::RejectContractViolation,
            fault: FaultPolicy::RequireCompletion,
            stack,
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
        contract.calls = None;
        bind_machine(&program, &mut contract, spec::ExactLimits::default().max_bytes)?;
        contract.regions.sort_by_key(|r| r.span);
        let stack_return = contract.binary_exit == BinaryExit::MachineReturn && program.stack_abi().is_some();
        let domain = domain(&contract)?;
        // The wire domain represents a singleton and full width canonically.
        for init in contract.registers.values_mut() {
            *init = init.clone().canonical().map_err(Refusal::Invalid)?;
        }
        let loops = std::mem::take(&mut contract.loops);
        if program.original().function().blocks.iter().flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::Havoc(_) | Op::Observe(_))) {
            return Err(Refusal::UnsupportedOperation);
        }
        let model = program.shared_original();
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

/// Bind all invocation-specific premises before constructing OriginalBodies:
/// the replay subject (including link-return validation) depends on them.
pub(super) fn entry_guards(binary: &Function, c: &Contract) -> Result<Vec<Requirement>, Refusal> {
    let mut guards = Vec::new();
    if let Some(req) = &c.requires { guards.extend(req.conjuncts.iter().cloned()); }
    guards.extend(argument_guards(binary, c)?);
    if c.binary_exit == BinaryExit::MachineReturn {
        guards.extend([Requirement::StackCongruent, Requirement::ValidReturnToken]);
    }
    for r in &c.regions {
        if matches!(r.span.base, Base::Absolute(_)) { continue; }
        guards.push(Requirement::NonWrapping(r.span));
        // Mapped denotes readable memory (and optionally writable RAM),
        // not an output port. The domain still binds the MMIO extent.
        if r.kind != spec::RegionKind::MmioWrite {
            guards.push(Requirement::Mapped { range: r.span, write: r.kind != spec::RegionKind::ReadOnly });
        }
    }
    Ok(guards)
}

/// Parameter bindings are assumptions of a projected relation too. A bare
/// parameter is not an independent input once an interface supplies it.
pub(super) fn argument_guards(f: &Function, c: &Contract) -> Result<Vec<Requirement>, Refusal> {
    if c.binary_args.is_empty() { return Ok(Vec::new()); }
    let widths = c.registers.iter().map(|(&r,v)| (r,v.width())).collect();
    let params: Vec<_> = f.params.iter().map(|p| p.width).collect();
    let mapped = c.regions.iter().filter(|r| r.kind != spec::RegionKind::MmioWrite)
        .map(|r| r.span).collect::<Vec<_>>();
    c.binary_args.iter().enumerate().map(|(n, source)| {
        let width = params.get(n).ok_or(Refusal::UnsupportedObservation)?;
        let arg = match source {
            Source::Constant(v) => ValueSource::Constant(v.clone()),
            Source::Register(reg) => ValueSource::Register { when: Moment::Entry, reg: *reg },
            Source::Memory(m) => ValueSource::Bytes { when: Moment::Entry,
                range: m.span, endian: m.endian },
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
        Source::Memory(m) => wire::Input::Memory(*m),
    })
}
fn output(place: Output) -> Result<wire::Output, Refusal> {
    Ok(match place {
        Output::Register(r) => wire::Output::Register(r),
        Output::Memory(m) => wire::Output::Memory(m),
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
        wire::Input::Memory(m) => Source::Memory(*m),
        wire::Input::Constant(w, b) => Source::Constant(wire::decode_bits_le(*w, b)?),
    })
}
fn place(v: &wire::Output) -> Result<Output, Refusal> {
    Ok(match v {
        wire::Output::Register(r) => Output::Register(*r),
        wire::Output::Memory(m) => Output::Memory(*m),
        wire::Output::Return(n) => Output::Return(*n as usize),
    })
}
fn cut_value(v: &wire::CutValue) -> Result<spec::CutValue, Refusal> {
    use wire::CutValue::*;
    Ok(match v {
        Entry(r) => spec::CutValue::Entry(*r),
        Register(r) => spec::CutValue::Register(*r),
        Param(n) => spec::CutValue::Param(*n as usize),
        Memory(m) => spec::CutValue::Memory(*m),
        EntryMemory(m) => spec::CutValue::EntryMemory(*m),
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
        .map(|entry| Ok::<_, Refusal>((entry.reg, to_word_init(entry)?)))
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
        machine: None,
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
