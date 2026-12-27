//! Multi-ISA tests live here so the replay kernel needs no extra lifter edges.
use arch_common::{Abi, Lifter};
use ir_analysis::Pc;
use ir_core::{
    ast::{Bits, ContextId, RegId, TrapReason, Width},
    provenance::Address,
};
use ir_sat::receipt::*;
use wire::{Domain, Region, RegionKind};

fn at(context: ContextId, pc: u64) -> Address {
    Address { context, pc }
}
fn word(v: u64) -> Bits {
    Bits::from_u64(Width::B64, v)
}
fn bank(lifter: &impl Lifter) -> Vec<wire::RegisterDomain> {
    (0..70)
        .filter_map(|i| lifter.register(RegId(i)))
        .map(|r| wire::RegisterDomain {
            reg: r.id,
            width: r.width,
            init: wire::RegisterInit::Full,
        })
        .collect()
}
fn mapped(base: u64, n: usize) -> Region {
    Region {
        span: ByteSpan::absolute(base, n as u64).expect("span"),
        bytes: vec![(0, 255); n],
        kind: RegionKind::Ram,
    }
}
fn closure(programs: Vec<Program>, d: Domain) -> Result<OriginalBodies, Refusal> {
    let regs = d.registers.iter().map(|r| r.reg).collect();
    let words = d
        .regions
        .iter()
        .filter(|r| matches!(r.kind, RegionKind::Ram | RegionKind::ObservedRam))
        .map(|r| r.span)
        .collect();
    let mips = programs[0].machine() == MachineKind::MipsO32N64;
    let o = Observation {
        registers: regs,
        words,
        returned: Box::new([]),
        exits: ExitObservation::AllFinite,
        host: HostContract {
            address: if mips {
                AddressRule::MipsSignExtended32
            } else if d.gba {
                AddressRule::GbaPhysical
            } else {
                AddressRule::Flat64
            },
            immutable_write: if mips {
                ImmutableWrite::IgnoreCoveredBytes
            } else {
                ImmutableWrite::RejectContractViolation
            },
            fault: if mips {
                FaultPolicy::NormalExecutions
            } else {
                FaultPolicy::RequireCompletion
            },
            stack: StackPolicy::Flat,
            events: if mips {
                EventPolicy::HiddenHost
            } else {
                EventPolicy::OrderedStores
            },
            memory: MemoryObservation::Selected,
            mapping: d.key(),
            policy_version: VERSION.memory,
        },
    };
    OriginalBodies::new(programs[0].entry(), programs, o, d, Default::default())
}
fn run(b: &OriginalBodies, initial: InitialState) -> Result<ReplayedRun, Refusal> {
    b.replay(
        Witness {
            subject: b.subject(),
            initial,
            replies: Box::new([]),
        },
        None,
        Default::default(),
    )
}
fn programs(
    kind: MachineKind,
    abi: &Abi<'_>,
    lifter: &impl Lifter,
    base: Address,
    image: &[u8],
    windows: &[&[u64]],
) -> Result<Vec<Program>, String> {
    windows
        .iter()
        .map(|offsets| {
            let sites: Vec<_> = offsets
                .iter()
                .map(|&i| at(base.context, base.pc + i))
                .collect();
            Program::linked(kind, abi, lifter, base.pc, image, sites[0], &sites)
        })
        .collect()
}
const X86: u64 = 0x401000;
const RESUME: u64 = X86 + 10;
const TOP: u64 = 0x2008;
const RET: u64 = 0x404040;
#[test]
fn producer_checks_real_ret_stack_geometry_and_aliasing() -> Result<(), String> {
    use ir_sat::spec::{
        BinaryExit, Byte, Contract, MemoryWord, Output, Region, RegionKind, Verdict, WordInit,
        exact,
    };
    let lifter = arch_x86::assume_canonical_memory_and_control_targets();
    let entry = at(arch_common::registers::x86::LONG, X86);
    let empty = ir_core::text::parse("fn @empty() -> () { entry: ret }")?;
    for (kind, abi, home) in [
        (MachineKind::X86Win64Pe32Plus, &arch_common::abi::WIN64, 32),
        (MachineKind::X86SysVElf64, &arch_common::abi::SYSV, 0),
    ] {
        let lift = |code: &[u8], sites: &[u64]| -> Result<_, String> {
            Ok(programs(kind, abi, &lifter, entry, code, &[sites])?.remove(0))
        };
        let ret = lift(&[0xc3], &[0])?;
        let mut c = Contract {
            binary_exit: BinaryExit::MachineReturn,
            registers: [(RegId(3), WordInit::Full(Width::B64))].into(),
            preserved: vec![RegId(3)],
            ..Default::default()
        };
        bind_machine(&ret, &mut c, 64)?;
        assert_eq!(c.regions[0].span.len.get(), 8 + home);
        assert!(matches!(
            exact(ret.original().function(), &empty, &c, Default::default())?,
            Verdict::ProvedEquivalent { .. }
        ));
        let mut bad = c.clone();
        bad.registers.insert(
            arch_common::registers::x86::RSP,
            WordInit::Fixed(word(TOP + 8)),
        );
        assert!(exact(ret.original().function(), &empty, &bad, Default::default()).is_err());
        let corrupt = lift(&[0xc6, 0x04, 0x24, 0, 0xc3], &[0, 4])?;
        bind_machine(&corrupt, &mut bad, 64)?;
        bad.registers
            .insert(arch_common::registers::x86::RSP, WordInit::Full(Width::B64));
        assert!(
            exact(
                corrupt.original().function(),
                &empty,
                &bad,
                Default::default()
            )
            .is_err()
        );
        let alias = lift(&[0xc6, 0x00, 0x55, 0xc3], &[0, 3])?;
        let mut through_rax = c.clone();
        through_rax
            .registers
            .insert(RegId(0), WordInit::Full(Width::B64));
        through_rax.regions.push(Region {
            span: ByteSpan {
                base: Base::EntryReg(RegId(0)),
                displacement: 0,
                len: std::num::NonZeroU64::MIN,
            },
            bytes: vec![Byte::ANY],
            kind: RegionKind::Ram,
        });
        bind_machine(&alias, &mut through_rax, 64)?;
        assert!(
            exact(
                alias.original().function(),
                &empty,
                &through_rax,
                Default::default()
            )
            .is_err()
        );
        let home_store = lift(&[0xc6, 0x44, 0x24, 8, 0x55, 0xc3], &[0, 5])?;
        bind_machine(&home_store, &mut c, 64)?;
        if home == 0 {
            assert!(
                exact(
                    home_store.original().function(),
                    &empty,
                    &c,
                    Default::default()
                )
                .is_err()
            );
        } else {
            // RET has already advanced SP; this output is still at entry SP+8.
            c.outputs.push((
                Output::Memory(MemoryWord {
                    span: ByteSpan {
                        base: Base::EntrySp,
                        displacement: 8,
                        len: std::num::NonZeroU64::MIN,
                    },
                    endian: ir_core::ast::Endian::Little,
                }),
                Output::Return(0),
            ));
            let spec = ir_core::text::parse("fn @home() -> bv8 { entry: ret 0x55:bv8 }")?;
            assert!(matches!(
                exact(
                    home_store.original().function(),
                    &spec,
                    &c,
                    Default::default()
                )?,
                Verdict::ProvedEquivalent { .. }
            ));
        }
    }
    Ok(())
}

#[test]
fn producer_checks_interwork_and_full_ra_after_the_delay_slot() -> Result<(), String> {
    use ir_sat::spec::{
        BinaryExit, Bus, Byte, Contract, Output, Region, RegionKind, Verdict, WordInit, exact,
    };
    let empty = ir_core::text::parse("fn @empty() -> () { entry: ret }")?;
    for (ctx, bytes) in [
        (arch_common::registers::gba::ARM, arm(&[0xe12fff1e])),
        (arch_common::registers::gba::THUMB, vec![0x70, 0x47]),
    ] {
        let p = programs(
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            &arch_gba::Gba,
            at(ctx, GBA),
            &bytes,
            &[&[0]],
        )?
        .remove(0);
        let mut c = Contract {
            binary_bus: Bus::Gba,
            binary_exit: BinaryExit::MachineReturn,
            preserved: vec![arch_common::registers::gba::LR],
            ..Default::default()
        };
        bind_machine(&p, &mut c, 128)?;
        assert!(matches!(
            exact(p.original().function(), &empty, &c, Default::default())?,
            Verdict::ProvedEquivalent { .. }
        ));
    }
    // lbu v0,0(a0); jr ra; addiu v0,v0,1
    let bytes: Vec<_> = [0x90820000u32, 0x03e00008, 0x24420001]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect();
    let p = programs(
        MachineKind::MipsO32N64,
        &arch_common::abi::O32,
        &arch_mips::Vr4300,
        at(arch_common::registers::mips::MIPS, MIPS),
        &bytes,
        &[&[0, 4]],
    )?
    .remove(0);
    let spec = ir_core::text::parse("fn @after() -> bv64 { entry: ret 43:bv64 }")?;
    let mut c = Contract {
        binary_exit: BinaryExit::MachineReturn,
        registers: [(RegId(4), WordInit::Fixed(word(0xffff_ffff_8000_0040)))].into(),
        regions: vec![Region::absolute(
            0x8000_0040,
            vec![Byte::fixed(42)],
            RegionKind::Ram,
        )?],
        outputs: vec![(Output::Register(RegId(2)), Output::Return(0))],
        ..Default::default()
    };
    bind_machine(&p, &mut c, 128)?;
    assert!(matches!(
        exact(p.original().function(), &spec, &c, Default::default())?,
        Verdict::ProvedEquivalent { .. }
    ));
    // A word operand is an O32 pointer on either side. The same numeric
    // bits in a bv64 operand are malformed, not shorthand for a kernel VA.
    let input = ir_sat::spec::Case {
        registers: c
            .registers
            .iter()
            .map(|(&r, init)| {
                (
                    r,
                    match init {
                        WordInit::Fixed(v) | WordInit::Range { lo: v, .. } => v.clone(),
                        WordInit::Full(width) => Bits::from_u64(*width, 0),
                    },
                )
            })
            .collect(),
        memory: vec![vec![42]],
    };
    for (width, valid) in [(32, true), (64, false)] {
        let load = ir_core::text::parse(&format!(
            "fn @load() -> bv64 {{ entry:
            %x:bv8 = read_mem[bv8,be,align=1] 0x80000040:bv{width}
            %v:bv64 = zext[bv64] %x
            %r:bv64 = add %v,1:bv64
            ret %r }}"
        ))?;
        let proof = exact(p.original().function(), &load, &c, Default::default());
        let replay = ir_sat::spec::replay(p.original().function(), &load, &c, &input, 32);
        if valid {
            assert!(matches!(proof?, Verdict::ProvedEquivalent { .. }));
            let (actual, expected) = replay?;
            assert_eq!(actual, expected);
        } else {
            assert!(proof.is_err() && replay.is_err());
        }
    }
    c.registers
        .insert(RegId(4), WordInit::Fixed(word(0x8000_0040)));
    assert!(exact(p.original().function(), &spec, &c, Default::default()).is_err());
    Ok(())
}

fn admitted_leaf(
    name: &str,
    p: &Program,
    spec: &str,
    c: ir_sat::spec::Contract,
) -> Result<Plan, Refusal> {
    let request = Request::verification(
        p.clone(),
        ir_core::text::parse(spec)?,
        c,
        ExactMethod::ExactSmtUnsat,
    )?;
    let dir = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    publish(&dir, &[request])?;
    let plan = session(&dir, |_| Ok(p.clone()))?;
    std::fs::remove_dir_all(dir)?;
    Ok(plan)
}

#[test]
fn unchecked_entry_alias_cannot_be_forgotten_by_a_return_relation() -> Result<(), Refusal> {
    use ir_analysis::view::PreparedFunction;
    use ir_core::verified::OwnedVerifiedFunction;
    use ir_sat::spec::{BinaryExit, Byte, Contract, Region, RegionKind, WordInit};
    use std::{borrow::Cow, sync::Arc};
    let ps = programs(
        MachineKind::X86SysVElf64,
        &arch_common::abi::SYSV,
        &arch_x86::assume_canonical_memory_and_control_targets(),
        at(arch_common::registers::x86::LONG, X86),
        &[0xe8, 1, 0, 0, 0, 0xc3, 0xb8, 0, 0x10, 0, 0, 0xc3],
        &[&[0, 5], &[6, 11]],
    )?;
    let (rax, rdi) = (RegId(0), RegId(7));
    let pred = ir_core::text::parse(
        "fn @bound(%x:bv64,%y:bv64) -> bv1 { entry: %ok:bv1 = ult %x,%y
 ret %ok }",
    )?;
    let postcondition = Predicate::check(
        Arc::new(OwnedVerifiedFunction::verify(pred).expect("pure predicate")),
        Box::new([
            ValueSource::Register {
                when: Moment::Exit,
                reg: rax,
            },
            ValueSource::Register {
                when: Moment::Entry,
                reg: rdi,
            },
        ]),
        Moment::Exit,
        &[(rax, Width::B64), (rdi, Width::B64)].into(),
        &[],
    )?;
    let image = ir_passes::ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(
        Cow::Borrowed(ps[0].original().function()),
        &image,
        None,
        true,
    )?;
    for aliases in [false, true] {
        let lo = if aliases { 0x1000 } else { 0x1001 };
        let mut c = Contract {
            binary_exit: BinaryExit::MachineReturn,
            postcondition: Some(postcondition.clone()),
            registers: [
                (rax, WordInit::Full(Width::B64)),
                (rdi, WordInit::range(word(lo), word(0x1002))?),
            ]
            .into(),
            ..Default::default()
        };
        if aliases {
            c.regions = vec![
                Region::absolute(0x1000, vec![Byte::fixed(0)], RegionKind::Ram)?,
                Region {
                    span: ByteSpan {
                        base: Base::EntryReg(rdi),
                        displacement: 0,
                        len: std::num::NonZeroU64::MIN,
                    },
                    bytes: vec![Byte::fixed(1)],
                    kind: RegionKind::Ram,
                },
            ];
        }
        let plan = Arc::new(admitted_leaf(
            "path-alias",
            &ps[1],
            "fn @truth() -> bv64 { entry: ret 1:bv64 }",
            c,
        )?);
        let calls = plan.path_calls(&ps[0], &prepared)?;
        let (_, site) = calls.sites().next().ok_or(Refusal::UnresolvedTarget)?;
        assert_eq!(site.relation().is_none(), aliases);
        if aliases {
            assert_eq!(site.refusal(), Some(&Refusal::UnsupportedOperation));
        }
    }
    Ok(())
}

#[test]
fn win64_original_child_must_preserve_callers_full_xmm6() -> Result<(), Refusal> {
    use ir_sat::spec::{BinaryExit, Byte, Contract, Region, RegionKind, Verdict, WordInit, exact};
    let ps = programs(
        MachineKind::X86Win64Pe32Plus,
        &arch_common::abi::WIN64,
        &arch_x86::assume_canonical_memory_and_control_targets(),
        at(arch_common::registers::x86::LONG, X86),
        // lea rsp,[rsp-40]; call child; lea rsp,[rsp+40]; ret; child: pxor xmm6,xmm6; ret
        &[
            0x48, 0x8d, 0x64, 0x24, 0xd8, 0xe8, 6, 0, 0, 0, 0x48, 0x8d, 0x64, 0x24, 0x28, 0xc3,
            0x66, 0x0f, 0xef, 0xf6, 0xc3,
        ],
        &[&[0, 5, 10, 15], &[16, 20]],
    )?;
    let xmm6 = RegId(38);
    let zero = WordInit::Fixed(Bits::from_u64(Width::new(128).expect("xmm"), 0));
    let empty = "fn @noop() -> () { entry: ret }";
    let plan = admitted_leaf(
        "nested-xmm",
        &ps[1],
        empty,
        Contract {
            binary_exit: BinaryExit::MachineReturn,
            registers: [(xmm6, zero.clone())].into(),
            ..Default::default()
        },
    )?;
    for fixed in [true, false] {
        let mut c = Contract {
            binary_exit: BinaryExit::MachineReturn,
            regions: vec![Region {
                span: ByteSpan {
                    base: Base::EntrySp,
                    displacement: -48,
                    len: 48.try_into().expect("frame"),
                },
                bytes: vec![Byte::ANY; 48],
                kind: RegionKind::Ram,
            }],
            ..Default::default()
        };
        if fixed {
            c.registers.insert(xmm6, zero.clone());
        }
        bind_machine(&ps[0], &mut c, 512)?;
        c.regions.sort_by_key(|r| r.span);
        c.calls = Some(std::sync::Arc::new(plan.calls(&ps[0], &c)?));
        let result = exact(
            ps[0].original().function(),
            &ir_core::text::parse(empty)?,
            &c,
            Default::default(),
        )?;
        if fixed {
            assert!(matches!(result, Verdict::ProvedEquivalent { .. }));
        } else {
            assert!(matches!(result, Verdict::Counterexample(_)));
        }
    }
    Ok(())
}

#[test]
fn machine_return_projection_resumes_the_original_arm_continuation() -> Result<(), Refusal> {
    use arch_common::registers::gba::ARM;
    use ir_sat::spec::{
        BinaryExit, Bus, Contract, EliminationTelemetry, Output, Verdict, exact_with_telemetry,
    };
    // Save LR, BL, restore LR, BX; child MOV r0,#42; BX LR.
    let code = arm(&[
        0xe1a0300e, 0xeb000001, 0xe1a0e003, 0xe12fff1e, 0xe3a0002a, 0xe12fff1e,
    ]);
    let ps = programs(
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        at(ARM, GBA),
        &code,
        &[&[0, 4, 8, 12], &[16, 20]],
    )?;
    let value = "fn @result() -> bv32 { entry: ret 42:bv32 }";
    let mut c = Contract {
        binary_exit: BinaryExit::MachineReturn,
        binary_bus: Bus::Gba,
        registers: [(RegId(0), ir_sat::spec::WordInit::Full(Width::B32))].into(),
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        ..Default::default()
    };
    let plan = admitted_leaf("eliminate-arm", &ps[1], value, c.clone())?;
    bind_machine(&ps[0], &mut c, 128)?;
    c.calls = Some(std::sync::Arc::new(plan.calls(&ps[0], &c)?));
    for wrong in [false, true] {
        let rhs = ir_core::text::parse(&value.replace("42", if wrong { "41" } else { "42" }))?;
        let mut t = EliminationTelemetry::default();
        let result = exact_with_telemetry(
            ps[0].original().function(),
            &rhs,
            &c,
            Default::default(),
            &mut Vec::new(),
            Some(&mut t),
        )?;
        assert_eq!(t.eliminated_callee_activations, 1, "{t:?}");
        assert_eq!(t.original_callee_activations, 0);
        if wrong {
            assert!(matches!(result, Verdict::Counterexample(_)));
        } else {
            assert!(matches!(result, Verdict::ProvedEquivalent { .. }));
        }
    }
    Ok(())
}

#[test]
fn fixed_target_is_not_a_machine_return_theorem_even_with_matching_link() -> Result<(), Refusal> {
    use arch_common::registers::gba::{ARM, LR};
    use ir_sat::spec::{
        BinaryExit, Bus, Byte, Contract, EliminationTelemetry, ExactLimits, Output, Region,
        RegionKind, Verdict, WordInit, exact_with_telemetry,
    };
    let value = "fn @result() -> bv32 { entry: ret 42:bv32 }";
    let load = "fn @read() -> bv32 { entry: %b:bv8 = read_mem[bv8,le,align=1] 0x02000000:bv32
        %r:bv32 = zext[bv32] %b
        ret %r }";
    let fixed = |v| WordInit::Fixed(Bits::from_u64(Width::B32, v));
    for relative in [false, true] {
        // Save LR in r3 across a known leaf, restore, BX. The leaf either
        // returns a literal (the only load is synthetic) or reads [r0].
        let child = if relative { 0xe5d00000 } else { 0xe3a0002a };
        let code = arm(&[
            0xe1a0300e, 0xeb000001, 0xe1a0e003, 0xe12fff1e, child, 0xe12fff1e,
        ]);
        let ps = programs(
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            &arch_gba::Gba,
            at(ARM, GBA),
            &code,
            &[&[0, 4, 8, 12], &[16, 20]],
        )?;
        let mut region = Region::absolute(RAM, vec![Byte::fixed(42)], RegionKind::Ram)?;
        if relative {
            region.span.base = Base::EntryReg(RegId(0));
            region.kind = RegionKind::ReadOnly;
        }
        let mut c = Contract {
            binary_exit: BinaryExit::Indirect(at(ARM, GBA + 8)),
            binary_bus: Bus::Gba,
            registers: [(LR, fixed(GBA + 8)), (RegId(0), fixed(RAM))].into(),
            regions: vec![region],
            outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
            ..Default::default()
        };
        let plan = admitted_leaf(
            "nested-link",
            &ps[1],
            if relative { value } else { load },
            c.clone(),
        )?;
        c.binary_exit = BinaryExit::MachineReturn;
        c.registers.remove(&LR);
        bind_machine(&ps[0], &mut c, 128)?;
        c.calls = Some(std::sync::Arc::new(plan.calls(&ps[0], &c)?));
        for force_original in [false, true] {
            let mut telemetry = EliminationTelemetry::default();
            let result = exact_with_telemetry(
                ps[0].original().function(),
                &ir_core::text::parse(value)?,
                &c,
                ExactLimits {
                    force_original,
                    ..Default::default()
                },
                &mut Vec::new(),
                Some(&mut telemetry),
            )?;
            assert!(matches!(result, Verdict::ProvedEquivalent { .. }));
            assert_eq!(telemetry.eliminated_callee_activations, 0);
            assert_eq!(telemetry.original_callee_activations, 1);
        }
    }
    Ok(())
}

#[test]
fn arm_same_mode_return_checks_mode_and_replays_relative_mmio() -> Result<(), Refusal> {
    use arch_common::registers::gba::{ARM, LR};
    use ir_sat::spec::{BinaryExit, Bus, Byte, Contract, Region, RegionKind, WordInit, exact};
    let code = arm(&[0xe1a0f00e]); // mov pc,lr
    let p = programs(
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        at(ARM, GBA),
        &code,
        &[&[0]],
    )?
    .remove(0);
    let empty = "fn @noop() -> () { entry: ret }";
    let fixed = |v| WordInit::Fixed(Bits::from_u64(Width::B32, v));
    let mut c = Contract {
        binary_exit: BinaryExit::MachineReturn,
        binary_bus: Bus::Gba,
        registers: [(LR, fixed(GBA + 2)), (RegId(0), fixed(0x04000000))].into(),
        preserved: vec![LR],
        regions: vec![Region {
            span: ByteSpan {
                base: Base::EntryReg(RegId(0)),
                displacement: 0,
                len: std::num::NonZeroU64::MIN,
            },
            bytes: vec![Byte::fixed(0)],
            kind: RegionKind::MmioWrite,
        }],
        ..Default::default()
    };
    let plan = admitted_leaf("arm-mov", &p, empty, c.clone())?;
    let originals = plan.originals(p.entry())?;
    let replay = run(&originals, InitialState::default())?;
    assert_eq!(replay.observation().target, Some(at(ARM, GBA)));
    c.registers.insert(LR, fixed(GBA + 1));
    bind_machine(&p, &mut c, 64)?;
    let proof = exact(
        p.original().function(),
        &ir_core::text::parse(empty)?,
        &c,
        Default::default(),
    );
    assert!(proof.is_err(), "MOV pc,lr cannot resume Thumb");
    Ok(())
}
#[test]
fn stack_package_reopens_with_a_relocated_dynamic_token() -> Result<(), Refusal> {
    use ir_sat::spec::{Contract, Output};
    let entry = at(arch_common::registers::x86::LONG, X86);
    let code = [0xb8, 42, 0, 0, 0, 0xc3]; // mov eax,42; ret
    // Use the verification lift; the receipt's checked domain must enforce
    // both canonical-address assumptions when replaying the machine code.
    let lifter = arch_x86::assume_canonical_memory_and_control_targets();
    let program = Program::linked(
        MachineKind::X86SysVElf64,
        &arch_common::abi::SYSV,
        &lifter,
        X86,
        &code,
        entry,
        &[entry, at(entry.context, X86 + 5)],
    )?;
    let contract = Contract {
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        ..Default::default()
    };
    let request = Request::verification(
        program.clone(),
        ir_core::text::parse("fn @value() -> bv64 { entry: ret 42:bv64 }")?,
        contract,
        ExactMethod::ExactSatDrat,
    )?;
    let dir = std::env::temp_dir().join(format!("stack-reopen-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    publish(&dir, &[request])?;
    let plan = session(&dir, |_| Ok(program.clone()))?;
    std::fs::remove_dir_all(dir)?;
    let statement = plan.receipt(entry).expect("entry").statement();
    assert!(
        statement
            .domain()
            .conjuncts
            .iter()
            .any(|r| matches!(r, Requirement::ValidReturnToken))
    );
    assert!(statement.domain().conjuncts.iter().any(
        |r| matches!(r,Requirement::Mapped { range, write: true } if range.base == Base::EntrySp)
    ));
    let b = plan.originals(entry)?;
    let state = |sp, token: u64| InitialState {
        registers: [(arch_common::registers::x86::RSP, word(sp))].into(),
        memory: token
            .to_le_bytes()
            .into_iter()
            .enumerate()
            .map(|(i, b)| (sp + i as u64, b))
            .collect(),
        ..Default::default()
    };
    for (sp, token) in [(TOP, RET), (TOP + 0x1000, RET + 1)] {
        let result = run(&b, state(sp, token))?;
        assert_eq!(result.observation().target, Some(at(entry.context, token)));
        assert_eq!(result.observation().registers[&RegId(0)], word(42));
    }
    assert!(run(&b, state(TOP + 8, RET)).is_err());
    assert!(run(&b, state(TOP, 1 << 48)).is_err());
    Ok(())
}

#[test]
fn symbolic_post_setup_reservation_distinguishes_home_slot_and_caller_cells() -> Result<(), Refusal>
{
    for (kind, abi, home) in [
        (MachineKind::X86SysVElf64, &arch_common::abi::SYSV, 0),
        (MachineKind::X86Win64Pe32Plus, &arch_common::abi::WIN64, 32),
    ] {
        let p = Program::lift(
            kind,
            abi,
            &arch_x86::X86,
            X86,
            &[0xc3],
            at(arch_common::registers::x86::LONG, X86),
        )?;
        let mut bank = bank(&arch_x86::X86);
        let sp = bank
            .iter_mut()
            .find(|r| r.reg == arch_common::registers::x86::RSP)
            .expect("x86 stack pointer");
        sp.init = wire::RegisterInit::Fixed {
            bytes: wire::encode_bits_le(&word(TOP)),
        };
        let mut bytes = mapped(TOP - 8, 56);
        for (i, v) in RET.to_le_bytes().iter().enumerate() {
            bytes.bytes[i + 8] = (*v, 0);
        }
        let b = closure(
            vec![p],
            Domain {
                registers: bank,
                regions: vec![bytes],
                gba: false,
                target: Some(Pc(0, RET)),
                requires: None,
            },
        )?;
        let t = Transition::new(&b);
        t.check_frame(&ByteFootprint::Empty)?;
        let check =
            |a, n| t.check_stack_separation(&[ByteSpan::absolute(a, n).expect("live cell")]);
        assert_eq!(check(TOP - 1, 2), Err(Refusal::Overlap));
        assert_eq!(check(TOP + 7, 2), Err(Refusal::Overlap));
        assert_eq!(check(TOP + 8, 1).is_ok(), home == 0);
        check(TOP + 8 + home, 1)?;
    }
    Ok(())
}
fn x86(
    kind: MachineKind,
    callee: &[u8],
    offsets: &[u64],
    home: usize,
) -> Result<(OriginalBodies, InitialState), Refusal> {
    // lea rsp,[rsp-40]; call helper; lea rsp,[rsp+40]; ret
    let mut image = vec![
        0x48, 0x8d, 0x64, 0x24, 0xd8, 0xe8, 22, 0, 0, 0, 0x48, 0x8d, 0x64, 0x24, 40, 0xc3,
    ];
    image.resize(32, 0);
    image.extend_from_slice(callee);
    let abi = if kind == MachineKind::X86Win64Pe32Plus {
        &arch_common::abi::WIN64
    } else {
        &arch_common::abi::SYSV
    };
    let bodies = programs(
        kind,
        abi,
        &arch_x86::X86,
        at(arch_common::registers::x86::LONG, X86),
        &image,
        &[&[0, 5, 10, 15], offsets],
    )?;
    let d = Domain {
        registers: bank(&arch_x86::X86),
        regions: vec![mapped(TOP - 48, 56 + home)],
        gba: false,
        target: Some(Pc(0, RET)),
        requires: None,
    };
    let b = closure(bodies, d)?;
    let xmm = Bits::from_le_bytes(Width::new(128).expect("XMM"), &[0x96; 16]);
    let mut s = InitialState {
        registers: [
            (arch_common::registers::x86::RSP, word(TOP)),
            (
                arch_common::registers::x86::CF,
                Bits::from_u64(Width::B1, 1),
            ),
            (RegId(38), xmm),
        ]
        .into(),
        ..Default::default()
    };
    for (sp, pc) in [(TOP, RET), (TOP - 40, RESUME)] {
        s.memory.extend(
            pc.to_le_bytes()
                .into_iter()
                .enumerate()
                .map(|(i, b)| (sp + i as u64, b)),
        );
    }
    Ok((b, s))
}
#[test]
fn x86_ordinary_ret_pops_once_keeps_flags_vector_and_real_home_bytes() -> Result<(), Refusal> {
    for (kind, home) in [
        (MachineKind::X86SysVElf64, 0),
        (MachineKind::X86Win64Pe32Plus, 32),
    ] {
        let (b, s) = x86(kind, &[0xc6, 0x44, 0x24, 8, 0x55, 0xc3], &[32, 37], home)?;
        let r = run(&b, s.clone())?;
        let o = r.observation();
        assert_eq!(o.exit, Some(Exit::Returned));
        assert_eq!(o.target, Some(at(arch_common::registers::x86::LONG, RET)));
        assert_eq!(
            o.registers[&arch_common::registers::x86::RSP],
            word(TOP + 8)
        );
        assert_eq!(o.memory[&(TOP - 40)], 0x55);
        for reg in [arch_common::registers::x86::CF, RegId(38)] {
            assert_eq!(o.registers[&reg], s.registers[&reg]);
        }
    }
    let (b, s) = x86(MachineKind::X86Win64Pe32Plus, &[0xc3], &[32], 0)?;
    assert_eq!(
        run(&b, s).expect_err("unmapped Win64 home"),
        Refusal::MappingMismatch
    );
    assert!(
        Program::lift(
            MachineKind::X86Win64Pe32Plus,
            &arch_common::abi::SYSV,
            &arch_x86::X86,
            X86,
            &[0xc3],
            at(arch_common::registers::x86::LONG, X86)
        )
        .is_err()
    );
    Ok(())
}
#[test]
fn x86_one_damaged_slot_byte_is_an_unmatched_exit_not_a_resume() -> Result<(), Refusal> {
    for kind in [MachineKind::X86SysVElf64, MachineKind::X86Win64Pe32Plus] {
        let (b, s) = x86(kind, &[0xc6, 0x04, 0x24, 11, 0xc3], &[32, 36], 32)?;
        let r = run(&b, s)?;
        assert_eq!(
            r.observation().exit,
            Some(Exit::Indirect(at(
                arch_common::registers::x86::LONG,
                RESUME + 1
            )))
        );
        assert_eq!(
            r.observation().registers[&arch_common::registers::x86::RSP],
            word(TOP - 40)
        );
        assert_eq!(r.observation().memory[&(TOP - 48)], 11);
    }
    Ok(())
}
#[test]
fn x86_wrong_sp_matching_pc_ret_imm16_wrap_and_residue_refuse() -> Result<(), Refusal> {
    for (code, offsets) in [
        (&[0x48, 0x8d, 0x64, 0x24, 8, 0xc3][..], &[32, 37][..]),
        (&[0xc2, 8, 0], &[32]),
        (&[0xc2, 0, 0], &[32]),
    ] {
        let (b, s) = x86(MachineKind::X86SysVElf64, code, offsets, 0)?;
        assert_eq!(run(&b, s).expect_err("not RET+8"), Refusal::AbiMismatch);
    }
    let (b, s) = x86(MachineKind::X86SysVElf64, &[0xc3], &[32], 0)?;
    for sp in [TOP - 8, u64::MAX - 7, u64::MAX - 3] {
        let mut bad = s.clone();
        bad.registers
            .insert(arch_common::registers::x86::RSP, word(sp));
        assert_eq!(run(&b, bad).expect_err("invalid SP"), Refusal::AbiMismatch);
    }
    Ok(())
}

const GBA: u64 = 0x0800_0100;
const RAM: u64 = 0x0200_0000;
fn arm(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}
fn gba(
    programs: Vec<Program>,
    target: Address,
    regions: Vec<Region>,
) -> Result<OriginalBodies, Refusal> {
    closure(
        programs,
        Domain {
            registers: bank(&arch_gba::Gba),
            regions,
            gba: true,
            target: Some(target.into()),
            requires: None,
        },
    )
}
fn gba_state(lr: u64) -> InitialState {
    InitialState {
        registers: [
            (
                arch_common::registers::gba::LR,
                Bits::from_u64(Width::B32, lr),
            ),
            (
                arch_common::registers::gba::SP,
                Bits::from_u64(Width::B32, RAM + 32),
            ),
        ]
        .into(),
        ..Default::default()
    }
}
#[test]
fn gba_four_interworking_pairs_lr_mode_and_arm_mask() -> Result<(), Refusal> {
    for (mode, code) in [
        (arch_common::registers::gba::THUMB, &[0x70, 0x47][..]),
        (arch_common::registers::gba::ARM, &[0x1e, 0xff, 0x2f, 0xe1]),
    ] {
        let p = Program::lift(
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            &arch_gba::Gba,
            GBA,
            code,
            at(mode, GBA),
        )?;
        for (low, expected) in [
            (0, at(arch_common::registers::gba::ARM, GBA)),
            (1, at(arch_common::registers::gba::THUMB, GBA)),
            (2, at(arch_common::registers::gba::ARM, GBA)),
            (3, at(arch_common::registers::gba::THUMB, GBA + 2)),
        ] {
            let b = gba(vec![p.clone()], expected, vec![])?;
            let r = run(&b, gba_state(GBA + low))?;
            assert_eq!(r.observation().target, Some(expected));
            assert_eq!(
                r.observation().registers[&arch_common::registers::gba::T].low_u64(),
                low & 1
            );
            assert_eq!(
                run(&b, gba_state(GBA + (low ^ 1))).expect_err("mode mismatch"),
                Refusal::AbiMismatch
            );
        }
        let wrong = gba(
            vec![p],
            at(arch_common::registers::gba::ARM, GBA + 2),
            vec![],
        )?;
        assert!(run(&wrong, gba_state(GBA + 2)).is_err());
    }
    Ok(())
}
#[test]
fn gba_nested_bl_restores_lr_from_shared_stack_and_returns_thumb() -> Result<(), Refusal> {
    // stmdb sp!,{r4,lr}; bl next; ldmia sp!,{r4,lr}; bx lr
    let code = arm(&[
        0xe92d4010, 0xeb000001, 0xe8bd4010, 0xe12fff1e, 0xe92d4010, 0xeb000001, 0xe8bd4010,
        0xe12fff1e, 0xe3a0002a, 0xe12fff1e,
    ]);
    let ps = programs(
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        at(arch_common::registers::gba::ARM, GBA),
        &code,
        &[&[0, 4, 8, 12], &[16, 20, 24, 28], &[32, 36]],
    )?;
    let b = gba(
        ps,
        at(arch_common::registers::gba::THUMB, GBA + 64),
        vec![mapped(RAM, 32)],
    )?;
    let r = run(&b, gba_state(GBA + 65))?;
    let o = r.observation();
    assert_eq!(o.exit, Some(Exit::Returned));
    assert_eq!(o.registers[&RegId(0)].low_u64(), 42);
    assert_eq!(
        o.registers[&arch_common::registers::gba::SP].low_u64(),
        RAM + 32
    );
    assert_eq!(
        o.registers[&arch_common::registers::gba::LR].low_u64(),
        GBA + 65
    );
    assert_eq!(o.memory[&(RAM + 28)], 65);
    assert_eq!(o.memory[&(RAM + 20)], 8);
    Ok(())
}
#[test]
fn gba_physical_rom_read_and_ordered_ram_mmio_stores_exclude_gpio_and_eeprom() -> Result<(), Refusal>
{
    // ldr r0,[r1]; str r0,[r2]; str r0,[r3]; bx lr
    let code = arm(&[0xe5910000, 0xe5820000, 0xe5830000, 0xe12fff1e]);
    let ps = programs(
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        at(arch_common::registers::gba::ARM, GBA),
        &code,
        &[&[0, 4, 8, 12]],
    )?;
    for rom in [GBA + 64, 0x080000c4, 0x0d000000, 0x0e000000] {
        let mut s = gba_state(GBA + 32);
        for (reg, addr) in [(1, rom), (2, RAM + 1), (3, 0x04000000)] {
            s.registers
                .insert(RegId(reg), Bits::from_u64(Width::B32, addr));
        }
        let b = gba(
            ps.clone(),
            at(arch_common::registers::gba::ARM, GBA + 32),
            vec![
                Region {
                    kind: RegionKind::ObservedRam,
                    ..mapped(RAM, 4)
                },
                Region {
                    span: ByteSpan::absolute(0x04000000, 4).expect("span"),
                    kind: RegionKind::MmioWrite,
                    bytes: vec![(0, 0); 4],
                },
                Region {
                    span: ByteSpan::absolute(rom, 4).expect("span"),
                    kind: RegionKind::ReadOnly,
                    bytes: vec![(0x5a, 0); 4],
                },
            ],
        )?;
        if rom != GBA + 64 {
            assert!(run(&b, s).is_err());
            continue;
        }
        let r = run(&b, s)?;
        assert_eq!(r.observation().memory[&RAM], 0x5a);
        assert_eq!(
            r.observation()
                .stores
                .iter()
                .map(|v| (v.address, v.value.low_u64()))
                .collect::<Vec<_>>(),
            [(RAM + 1, 0x5a5a5a5a), (0x04000000, 0x5a5a5a5a)]
        );
        assert!(!r.observation().memory.contains_key(&0x04000000));
    }
    Ok(())
}

const MIPS: u64 = 0xffff_ffff_8000_1000;
const SP: u64 = 0xffff_ffff_8033_b068;
fn mips(
    ctx: ContextId,
    indirect: bool,
    delay: u32,
    ret_delay: u32,
    target: ContextId,
) -> Result<(OriginalBodies, InitialState), Refusal> {
    let call = if indirect { 0x0320f809 } else { 0x0c000408 };
    // Copy incoming ra to s0; call; restore ra; jr ra. Callee spills and
    // reloads ra after clearing it. The caller observes the return slot's effect.
    let words: [u32; 14] = [
        0x03e08025, call, delay, 0x0200f825, 0x03e00008, 0x24820001, 0, 0, 0xafbf0000, 0x241f0000,
        0x8fbf0000, 0xafa40004, 0x03e00008, ret_delay,
    ];
    let code: Vec<_> = words.into_iter().flat_map(u32::to_be_bytes).collect();
    let ps = programs(
        MachineKind::MipsO32N64,
        &arch_common::abi::O32,
        &arch_mips::Vr4300,
        at(ctx, MIPS),
        &code,
        &[&[0, 4, 12, 16], &[32, 36, 40, 44, 48]],
    )?;
    let d = Domain {
        registers: bank(&arch_mips::Vr4300),
        regions: vec![mapped(SP, 16)],
        gba: false,
        target: Some(Pc(target.0, MIPS + 64)),
        requires: None,
    };
    let mut s = InitialState {
        registers: [
            (RegId(29), word(SP)),
            (RegId(31), word(MIPS + 64)),
            (RegId(25), word(MIPS + 32)),
            (RegId(4), word(0x12345678)),
        ]
        .into(),
        ..Default::default()
    };
    s.memory.insert(0x8033b06c, 0x12);
    Ok((closure(ps, d)?, s))
}
#[test]
fn o32_nonwrapping_keeps_the_base_half_for_both_spellings() -> Result<(), Refusal> {
    let p = Program::supplied(
        at(arch_common::registers::mips::MIPS, MIPS),
        MachineKind::MipsO32N64,
        &arch_common::abi::O32,
        ir_core::text::parse("fn @noop() -> () { entry: ret }")?,
    )?;
    for (base, valid) in [
        (0x8000_0000, false),
        (0xffff_ffff_8000_0000, false),
        (0xffff_ffff_8000_0001, true),
        (0x8000_0001, true),
    ] {
        let d = Domain {
            registers: vec![],
            regions: vec![],
            gba: false,
            target: None,
            requires: None,
        };
        let observation = Observation {
            registers: Box::default(),
            words: Box::default(),
            returned: Box::default(),
            exits: ExitObservation::NormalOnly,
            host: HostContract {
                address: AddressRule::MipsSignExtended32,
                immutable_write: ImmutableWrite::IgnoreCoveredBytes,
                fault: FaultPolicy::NormalExecutions,
                stack: StackPolicy::Flat,
                events: EventPolicy::Reject,
                memory: MemoryObservation::None,
                mapping: d.key(),
                policy_version: VERSION.memory,
            },
        };
        let mut span = ByteSpan::absolute(base, 1)?;
        span.displacement = -1;
        let b = OriginalBodies::new(
            p.entry(),
            [p.clone()],
            observation,
            d,
            Precondition {
                conjuncts: Box::new([Requirement::NonWrapping(span)]),
            },
        )?;
        assert_eq!(run(&b, Default::default()).is_ok(), valid, "{base:x}");
        assert_eq!(Transition::new(&b).check().is_ok(), valid, "{base:x}");
    }
    Ok(())
}

#[test]
fn direct_link_leaves_close_their_original_call_sites() -> Result<(), Refusal> {
    use ir_analysis::view::PreparedFunction;
    use ir_passes::ReadOnlyImage;
    use ir_sat::spec::{BinaryExit, Contract, WordInit};
    use std::{borrow::Cow, sync::Arc};
    let arm_code = arm(&[0xeb000000, 0xe12fff1e, 0xe12fff1e]);
    let mips_code: Vec<_> = [0x0c000404u32, 0, 0x03e00008, 0, 0x03e00008, 0]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect();
    for (programs, reg, width, resume) in [
        (
            programs(
                MachineKind::GbaAapcs,
                &arch_common::abi::AAPCS,
                &arch_gba::Gba,
                at(arch_common::registers::gba::ARM, GBA),
                &arm_code,
                &[&[0, 4], &[8]],
            )?,
            arch_common::registers::gba::LR,
            Width::B32,
            at(arch_common::registers::gba::ARM, GBA + 4),
        ),
        (
            programs(
                MachineKind::MipsO32N64,
                &arch_common::abi::O32,
                &arch_mips::Vr4300,
                at(arch_common::registers::mips::MIPS, MIPS),
                &mips_code,
                &[&[0, 8], &[16]],
            )?,
            RegId(31),
            Width::B64,
            at(arch_common::registers::mips::MIPS, MIPS + 8),
        ),
    ] {
        let root = &programs[0];
        let callee = &programs[1];
        let c = Contract {
            registers: [(reg, WordInit::Fixed(Bits::from_u64(width, resume.pc)))].into(),
            preserved: vec![reg],
            binary_exit: BinaryExit::Indirect(resume),
            ..Default::default()
        };
        let request = Request::verification(
            callee.clone(),
            ir_core::text::parse("fn @leaf() -> () { entry: ret }")?,
            c,
            ExactMethod::ExactSmtUnsat,
        )?;
        let dir = std::env::temp_dir().join(format!("link-leaf-{}-{}", std::process::id(), reg.0));
        std::fs::create_dir(&dir)?;
        publish(&dir, &[request])?;
        let plan = Arc::new(session(&dir, |_| Ok(callee.clone()))?);
        std::fs::remove_dir_all(dir)?;
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(
            Cow::Borrowed(root.original().function()),
            &image,
            None,
            true,
        )?;
        let calls = plan.path_calls(root, &prepared)?;
        let (_, site) = calls.sites().next().ok_or(Refusal::UnresolvedTarget)?;
        assert!(
            matches!(site.control(), ControlEffect::Closed(_)),
            "{:?}",
            root.machine()
        );
    }
    Ok(())
}

#[test]
fn o32_jal_jalr_capture_delay_slot_spill_and_sign_extended_address() -> Result<(), Refusal> {
    for ctx in [
        arch_common::registers::mips::MIPS,
        arch_common::registers::mips::MIPS_FR1,
    ] {
        for indirect in [false, true] {
            let (b, s) = mips(
                ctx,
                indirect,
                if indirect { 0x24190007 } else { 0x24040009 },
                0x24840001,
                ctx,
            )?;
            let mut long = s.clone();
            long.memory.clear();
            long.memory.insert(SP + 4, 0x12);
            let r = run(&b, s)?;
            assert_eq!(r.trace(), run(&b, long)?.trace());
            let o = r.observation();
            assert_eq!(o.exit, Some(Exit::Returned));
            assert_eq!(o.target, Some(at(ctx, MIPS + 64)));
            let data = if indirect { 0x12345678_u32 } else { 9 };
            assert_eq!(o.registers[&RegId(2)].low_u64(), u64::from(data + 2));
            if indirect {
                assert_eq!(o.registers[&RegId(25)], word(7));
            }
            for (i, v) in [0x80, 0, 0x10, 12]
                .into_iter()
                .chain(data.to_be_bytes())
                .enumerate()
            {
                assert_eq!(o.memory[&(SP + i as u64)], v);
            }
        }
    }
    Ok(())
}
#[test]
fn o32_call_or_return_delay_trap_and_wrong_context_do_not_resume() -> Result<(), Refusal> {
    let ctx = arch_common::registers::mips::MIPS;
    for (call, ret) in [(0x8fa40001, 0), (0, 0x8fa40001)] {
        let (b, s) = mips(ctx, true, call, ret, ctx)?;
        let r = run(&b, s)?;
        assert_eq!(r.observation().exit, Some(Exit::Trap(TrapReason::Arch(4))));
        assert_eq!(r.observation().registers[&RegId(2)], word(0));
        assert_eq!(
            r.observation().memory[&SP],
            if call == 0 { 0x80 } else { 0 }
        );
    }
    let (b, s) = mips(ctx, true, 0, 0, arch_common::registers::mips::MIPS_FR1)?;
    assert_eq!(
        run(&b, s).expect_err("same pc, wrong context"),
        Refusal::AbiMismatch
    );
    assert!(mips(ContextId(2), true, 0, 0, ctx).is_err());
    Ok(())
}

#[test]
fn x86_two_calls_with_canonical_traps_and_scratch_clobber_eliminate_both() -> Result<(), Refusal> {
    use ir_sat::spec::{
        BinaryExit, Byte, Contract, EliminationTelemetry, ExactLimits, Output, Region, RegionKind,
        Source, Verdict, WordInit, exact_with_telemetry,
    };
    // caller: sub rsp,8; call child; call child; add rsp,8; ret
    // child:  mov edx,7; add rax,1; ret
    let code = [
        0x48, 0x83, 0xec, 0x08, 0xe8, 0x0a, 0x00, 0x00, 0x00, 0xe8, 0x05, 0x00, 0x00, 0x00, 0x48,
        0x83, 0xc4, 0x08, 0xc3, 0xba, 0x07, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc0, 0x01, 0xc3,
    ];
    let ps = programs(
        MachineKind::X86SysVElf64,
        &arch_common::abi::SYSV,
        &arch_x86::X86,
        at(arch_common::registers::x86::LONG, X86),
        &code,
        &[&[0, 4, 9, 14, 18], &[19, 24, 28]],
    )?;
    // Verify the lifted canonical caller really contains Op::Trap blocks.
    assert!(
        ps[0]
            .original()
            .function()
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, ir_core::ast::Op::Trap(_))),
        "expected canonical x86-64 caller to include Op::Trap checks"
    );
    let child_spec = "fn @inc(%x: bv64) -> bv64 { entry: %y: bv64 = add %x, 1:bv64\n ret %y }";
    let caller_spec = "fn @inc2(%x: bv64) -> bv64 { entry: %y: bv64 = add %x, 2:bv64\n ret %y }";
    let rax = RegId(0);
    let rdx = RegId(2);
    let child_contract = Contract {
        binary_exit: BinaryExit::MachineReturn,
        registers: [
            (rax, WordInit::Full(Width::B64)),
            (rdx, WordInit::Full(Width::B64)),
        ]
        .into(),
        spec_args: vec![Source::Register(rax)],
        outputs: vec![(Output::Register(rax), Output::Return(0))],
        regions: vec![Region {
            span: ByteSpan {
                base: Base::EntrySp,
                displacement: 0,
                len: 8.try_into().expect("ret slot"),
            },
            bytes: vec![Byte::ANY; 8],
            kind: RegionKind::Ram,
        }],
        ..Default::default()
    };
    let plan = admitted_leaf("x86-inc-leaf", &ps[1], child_spec, child_contract)?;
    let mut c = Contract {
        binary_exit: BinaryExit::MachineReturn,
        registers: [(rax, WordInit::Full(Width::B64))].into(),
        spec_args: vec![Source::Register(rax)],
        outputs: vec![(Output::Register(rax), Output::Return(0))],
        regions: vec![Region {
            span: ByteSpan {
                base: Base::EntrySp,
                displacement: -24,
                len: 32.try_into().expect("stack frame"),
            },
            bytes: vec![Byte::ANY; 32],
            kind: RegionKind::Ram,
        }],
        ..Default::default()
    };
    bind_machine(&ps[0], &mut c, 512)?;
    c.regions.sort_by_key(|r| r.span);
    c.calls = Some(std::sync::Arc::new(plan.calls(&ps[0], &c)?));
    let spec = ir_core::text::parse(caller_spec)?;
    let mut t_a = EliminationTelemetry::default();
    let v_a = exact_with_telemetry(
        ps[0].original().function(),
        &spec,
        &c,
        ExactLimits {
            force_original: true,
            ..Default::default()
        },
        &mut Vec::new(),
        Some(&mut t_a),
    )?;
    assert!(matches!(v_a, Verdict::ProvedEquivalent { .. }), "{v_a:?}");
    assert_eq!(t_a.original_callee_activations, 2, "{t_a:?}");
    assert_eq!(t_a.eliminated_callee_activations, 0, "{t_a:?}");
    assert_eq!(
        t_a.elimination_refusals.get("force_original"),
        Some(&2),
        "{t_a:?}"
    );

    let mut t_b = EliminationTelemetry::default();
    let v_b = exact_with_telemetry(
        ps[0].original().function(),
        &spec,
        &c,
        ExactLimits::default(),
        &mut Vec::new(),
        Some(&mut t_b),
    )?;
    assert!(matches!(v_b, Verdict::ProvedEquivalent { .. }), "{v_b:?}");
    assert_eq!(t_b.original_callee_activations, 0, "{t_b:?}");
    assert_eq!(t_b.projected_callee_activations, 2, "{t_b:?}");
    assert_eq!(t_b.eliminated_callee_activations, 2, "{t_b:?}");
    assert!(t_b.elimination_refusals.is_empty(), "{t_b:?}");
    assert_eq!(t_b.applications.len(), 2, "{t_b:?}");
    assert_eq!(
        t_a.site_original_activations.values().sum::<u64>(),
        2,
        "{t_a:?}"
    );
    assert_eq!(
        t_a.site_refusals
            .values()
            .flat_map(|m| m.values())
            .sum::<u64>(),
        2,
        "{t_a:?}"
    );

    // End-to-end site-keyed projection: ir-sat -> ir-workbench -> ir-report.
    let caller_ir_key = *ir_sat::receipt::ir_key(ps[0].original().function()).bytes();
    let wrong_ir_key = *ir_sat::receipt::ir_key(&spec).bytes();
    let caller_body_id = ir_analysis::CanonicalBody::standalone(
        ps[0].entry(),
        ir_passes::VerifiedBody::canonical(
            ps[0].original().function().clone(),
            ir_core::provenance::Provenance::new(),
        )?,
    )
    .id();
    let notes_wrong =
        ir_workbench::claim::CheckedApplicationProjection::site_receipt_annotations_from_telemetry(
            &t_b,
            wrong_ir_key,
            caller_body_id,
            ps[0].entry(),
            "eq_caller",
            ir_workbench::claim::ConclusionScope::Machine,
            true,
        );
    assert!(
        notes_wrong.is_empty(),
        "mismatched caller_ir_key must emit zero annotations"
    );
    let notes_a =
        ir_workbench::claim::CheckedApplicationProjection::site_receipt_annotations_from_telemetry(
            &t_a,
            caller_ir_key,
            caller_body_id,
            ps[0].entry(),
            "eq_caller",
            ir_workbench::claim::ConclusionScope::Machine,
            true,
        );
    assert!(
        notes_a.is_empty(),
        "force_original must emit zero elimination annotations"
    );
    let notes_b =
        ir_workbench::claim::CheckedApplicationProjection::site_receipt_annotations_from_telemetry(
            &t_b,
            caller_ir_key,
            caller_body_id,
            ps[0].entry(),
            "eq_caller",
            ir_workbench::claim::ConclusionScope::Machine,
            true,
        );
    assert_eq!(notes_b.len(), 2, "{notes_b:?}");
    for note in &notes_b {
        assert_eq!(note.observer, "x86_canonical48");
        assert_eq!(note.termination, "total");
        assert_eq!(note.reads, "bounded(1)");
        assert_eq!(note.writes, "preserve");
        assert!(
            note.guard_status == "always_satisfied" || note.guard_status == "guarded",
            "{note:?}"
        );
    }
    // Non-proved / inconclusive verdict emits zero annotations even when applications exist.
    let notes_inc =
        ir_workbench::claim::CheckedApplicationProjection::site_receipt_annotations_from_telemetry(
            &t_b,
            caller_ir_key,
            caller_body_id,
            ps[0].entry(),
            "eq_caller",
            ir_workbench::claim::ConclusionScope::Machine,
            false,
        );
    assert!(
        notes_inc.is_empty(),
        "inconclusive run must emit zero annotations"
    );
    // Synthesizing a refusal on one site suppresses only that site.
    let mut t_mixed = t_b.clone();
    t_mixed.record_site_refusal(
        t_b.applications[0].caller_entry(),
        t_b.applications[0].call_block(),
        "live_clobber",
    );
    let notes_mixed =
        ir_workbench::claim::CheckedApplicationProjection::site_receipt_annotations_from_telemetry(
            &t_mixed,
            caller_ir_key,
            caller_body_id,
            ps[0].entry(),
            "eq_caller",
            ir_workbench::claim::ConclusionScope::Machine,
            true,
        );
    assert_eq!(
        notes_mixed.len(),
        1,
        "refused site must be suppressed while clean site survives: {notes_mixed:?}"
    );
    // Multi-run merged telemetry must refuse to project site annotations.
    let mut t_merged = t_b.clone();
    t_merged.merge(&t_b);
    assert!(t_merged.run_count > 1);
    let notes_merged =
        ir_workbench::claim::CheckedApplicationProjection::site_receipt_annotations_from_telemetry(
            &t_merged,
            caller_ir_key,
            caller_body_id,
            ps[0].entry(),
            "eq_caller",
            ir_workbench::claim::ConclusionScope::Machine,
            true,
        );
    assert!(
        notes_merged.is_empty(),
        "multi-run merged telemetry must emit zero annotations"
    );
    Ok(())
}
