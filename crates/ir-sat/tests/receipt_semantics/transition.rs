//! §7.4. The oracle predicts the complete result before the symbolic checker
//! sees it. Expected RAM is compiled as independent byte stores (no packing).
use super::oracle::{self, ByteMap, Stop};
use ir_core::{
    ast::{Bits, ContextId, Endian, RegId, Width},
    provenance::Address,
    text::parse,
    verified::OwnedVerifiedFunction,
};
use ir_sat::receipt::*;
use std::{fmt::Write, num::NonZeroU64};
use wire::{Domain, Region, RegionKind};
const ORDERS: [&str; 2] = ["le", "be"];

fn kill(original: &str, mutant: &str) {
    let b = run(original);
    assert_eq!(
        Transition::new(&b).check_model(&body(mutant)),
        Err(Refusal::UnavailableProof)
    );
}
#[test]
fn mutant_01_reverse_byte_shifts() {
    for (good, bad) in [("le", "be"), ("be", "le")] {
        let f = |e| {
            shell(&format!(
                "write_mem[bv32,{e},align=1] 72:bv64,0x11223344:bv32"
            ))
        };
        kill(&f(good), &f(bad));
    }
}
#[test]
fn mutant_02_drop_final_byte() {
    for e in ORDERS {
        let src = shell(&format!("write_mem[bv16,{e},align=1] 72:bv64,0x1122:bv16"));
        let first = if e == "le" { 34 } else { 17 };
        kill(
            &src,
            &shell(&format!("write_mem[bv8,{e},align=1] 72:bv64,{first}:bv8")),
        );
    }
}
#[test]
fn mutant_03_check_only_start_for_overlap() {
    for e in ORDERS {
        let b = run(&shell(&format!(
            "write_mem[bv32,{e},align=1] 70:bv64,1:bv32"
        )));
        let start_only = |address: u64, _len: u64| (70..72).contains(&address);
        assert!(start_only(70, 4));
        assert_eq!(
            Transition::new(&b).check_frame(&span(70, 2)),
            Err(Refusal::Overlap)
        );
    }
}
#[test]
fn mutant_04_per_pointer_ram() {
    for e in ORDERS {
        let src = format!(
            "fn @pair() -> bv8 {{ entry: %before:bv8 = read_mem[bv8,{e},align=1] 72:bv64\n write_mem[bv16,{e},align=1] 71:bv64,0x1234:bv16\n %after:bv8 = read_mem[bv8,{e},align=1] 72:bv64\n ret %after }}"
        );
        kill(&src, &src.replace("ret %after", "ret %before"));
    }
}
#[test]
fn mutant_05_simultaneous_stores_use_old_ram() {
    for e in ORDERS {
        let first = format!("write_mem[bv32,{e},align=1] 72:bv64,0x11223344:bv32");
        let second = format!("write_mem[bv16,{e},align=1] 73:bv64,0xaabb:bv16");
        kill(&shell(&format!("{first}\n{second}")), &shell(&second));
    }
}
#[test]
fn mutant_06_disjoint_argument_registers() {
    for e in ORDERS {
        let src = format!(
            "fn @pair() -> bv8 {{ entry: %p:bv64 = read_reg[0,bv64]\n %q:bv64 = read_reg[1,bv64]\n write_mem[bv8,{e},align=1] %p,3:bv8\n %v:bv8 = read_mem[bv8,{e},align=1] %q\n ret %v }}"
        );
        let mut d = domain();
        d.registers = (0..2).map(|id| fixed_reg(id, Width::B64, 72)).collect();
        let b = check(&src, d.clone(), host(&d));
        assert_eq!(
            Transition::new(&b).check_model(&body(&src.replace("ret %v", "ret 0:bv8"))),
            Err(Refusal::UnavailableProof)
        );
    }
}
#[test]
fn mutant_07_wrapped_end_is_empty() {
    for e in ORDERS {
        let p = u64::MAX;
        let mut mutant = String::new();
        for x in p..p.wrapping_add(2) {
            writeln!(mutant, "write_mem[bv8,{e},align=1] {x}:bv64,255:bv8")
                .expect("valid byte-map case");
        }
        kill(
            &shell(&format!("write_mem[bv16,{e},align=1] {p}:bv64,65535:bv16")),
            &shell(&mutant),
        );
    }
}
#[test]
fn mutant_08_cached_private_cell_survives_alias() {
    for e in ORDERS {
        let b = private(e, 72);
        let mutant = body(&format!(
            "fn @cached() -> bv32 {{entry: %cache:bv32 = read_mem[bv32,{e},align=1] 72:bv64\n write_mem[bv32,{e},align=1] 72:bv64,0x11223344:bv32\nret %cache }}"
        ));
        assert_eq!(
            Transition::new(&b).check_model(&mutant),
            Err(Refusal::UnavailableProof)
        );
    }
}
fn at(pc: u64) -> Address {
    Address {
        context: ContextId(0),
        pc,
    }
}
fn body(src: &str) -> OwnedVerifiedFunction {
    OwnedVerifiedFunction::verify(parse(src).expect(src)).expect("valid byte-map case")
}
fn fixed_reg(reg: u16, width: Width, value: u64) -> wire::RegisterDomain {
    wire::RegisterDomain {
        reg: RegId(reg),
        width,
        init: wire::RegisterInit::Fixed {
            bytes: wire::encode_bits_le(&Bits::from_u64(width, value)),
        },
    }
}
fn region(base: u64, n: usize) -> Region {
    Region {
        span: ByteSpan::absolute(base, n as u64).expect("span"),
        kind: RegionKind::Ram,
        bytes: vec![(0, 0); n],
    }
}
fn domain() -> Domain {
    Domain {
        registers: vec![],
        regions: vec![region(64, 32)],
        gba: false,
        target: None,
        requires: None,
    }
}
fn host(d: &Domain) -> HostContract {
    HostContract {
        address: AddressRule::Flat64,
        immutable_write: ImmutableWrite::FaultWholeAccess,
        fault: FaultPolicy::ObservableFirstAccess,
        stack: StackPolicy::Flat,
        events: EventPolicy::OrderedHost,
        memory: MemoryObservation::PublicAtEventsAndFinal,
        mapping: d.key(),
        policy_version: VERSION.memory,
    }
}
fn resolver(src: &str, child: Option<&str>, d: Domain, h: HostContract) -> OriginalBodies {
    let kind = if h.address == AddressRule::MipsSignExtended32 {
        MachineKind::MipsO32N64
    } else {
        MachineKind::GbaAapcs
    };
    let program = |a, src: &str| {
        Program::supplied(at(a), kind, &arch_common::abi::AAPCS, parse(src).expect(src))
            .expect("valid byte-map case")
    };
    let p = program(0, src);
    let observation = Observation {
        registers: d.registers.iter().map(|r| r.reg).collect(),
        words: Box::new([]),
        returned: p.original().function().returns.clone().into(),
        exits: ExitObservation::AllFinite,
        host: h,
    };
    OriginalBodies::new(
        at(0),
        std::iter::once(p).chain(child.map(|c| program(4, c))),
        observation,
        d,
        Default::default(),
    )
    .expect("valid byte-map case")
}
fn flat(src: &str) -> OriginalBodies {
    let d = domain();
    let h = host(&d);
    resolver(src, None, d, h)
}
fn shell(ops: &str) -> String {
    format!("fn @test() -> () {{entry: {ops}\n ret }}")
}
fn span(base: u64, n: u64) -> ByteFootprint {
    ByteFootprint::bounded(vec![
        ByteSpan::absolute(base, n).expect("valid byte-map case"),
    ])
    .expect("valid byte-map case")
}
fn check(src: &str, d: Domain, h: HostContract) -> OriginalBodies {
    let mut map = ByteMap {
        default_byte: Some(0),
        gba: d.gba,
        o32: h.address == AddressRule::MipsSignExtended32,
        policy: if h.immutable_write == ImmutableWrite::IgnoreCoveredBytes {
            oracle::ImmutableWrite::IgnoreCoveredBytes
        } else {
            oracle::ImmutableWrite::FaultWholeAccess
        },
        ..Default::default()
    };
    for entry in &d.registers {
        let wire::RegisterInit::Fixed { bytes } = &entry.init else {
            panic!("expected fixed register");
        };
        map.registers.insert(entry.reg, wire::decode_bits_le(entry.width, bytes).expect("bits"));
    }
    for r in &d.regions {
        let base = r.absolute_base().expect("base");
        for (i, &(v, free)) in r.bytes.iter().enumerate() {
            assert_eq!(free, 0);
            let a = base + i as u64;
            if r.kind == RegionKind::ReadOnly {
                map.immutable.insert(a, v);
            } else {
                map.ram.insert(a, v);
            }
        }
    }
    let result = map
        .run(&parse(src).expect("valid byte-map case"), &[], &[])
        .expect("valid byte-map case");
    let mut expected = String::new();
    if h.events == EventPolicy::OrderedStores {
        for s in &map.stores {
            let a = s.access;
            let e = if a.endian == Endian::Little {
                "le"
            } else {
                "be"
            };
            writeln!(
                expected,
                "write_mem[{}, {e},align={}] {}:bv64,{}:{}",
                a.width,
                a.align,
                s.address,
                s.value.low_u64(),
                a.width
            )
            .expect("valid byte-map case");
        }
    } else {
        // Zero bytes are writes too: the unbounded flat host does not
        // constrain entry RAM outside the explicit fixture regions.
        for (&a, &v) in &map.ram {
            if map.stores.iter().any(|store| {
                let p = if map.o32 {
                    i64::from(store.address as u32 as i32) as u64
                } else {
                    store.address
                };
                a.checked_sub(p)
                    .is_some_and(|offset| offset < u64::from(store.access.width.bits() / 8))
            }) {
                writeln!(expected, "write_mem[bv8,le,align=1] {a}:bv64,{v}:bv8")
                    .expect("valid byte-map case");
            }
        }
    }
    for (&r, v) in &map.registers {
        writeln!(
            expected,
            "write_reg[{},{}] {}:{}",
            r.0,
            v.width(),
            v.low_u64(),
            v.width()
        )
        .expect("valid byte-map case");
    }
    let (signature, ret) = match result {
        Stop::Exit(ir_eval::Exit::Return(vs)) => {
            let widths = vs
                .iter()
                .map(|v| v.width().to_string())
                .collect::<Vec<_>>()
                .join(",");
            let values = vs
                .iter()
                .map(|v| format!("{}:{}", v.low_u64(), v.width()))
                .collect::<Vec<_>>()
                .join(",");
            (format!("({widths})"), format!("ret {values}"))
        }
        Stop::Fault(f) => {
            let a = f.access;
            let e = if a.endian == Endian::Little {
                "le"
            } else {
                "be"
            };
            if f.write {
                writeln!(
                    expected,
                    "write_mem[{}, {e},align={}] {}:bv64,0:{}",
                    a.width, a.align, f.address, a.width
                )
                .expect("valid byte-map case");
            } else {
                writeln!(
                    expected,
                    "%fault:{} = read_mem[{}, {e},align={}] {}:bv64",
                    a.width, a.width, a.align, f.address
                )
                .expect("valid byte-map case");
            }
            ("()".into(), "ret".into())
        }
        x => panic!("unexpected oracle exit: {x:?}"),
    };
    let expected = format!("fn @oracle() -> {signature} {{ entry:\n{expected}{ret}\n}}");
    let b = resolver(src, None, d, h);
    Transition::new(&b)
        .check_model(&body(&expected))
        .unwrap_or_else(|e| panic!("{e:?}\n{src}\n{expected}"));
    b
}
fn run(src: &str) -> OriginalBodies {
    let d = domain();
    let h = host(&d);
    check(src, d, h)
}
fn alias(offset: i64, n: u16, other: u16, reversed: bool) {
    for e in ORDERS {
        let mut d = domain();
        let q = 80u64
            .checked_add_signed(offset)
            .expect("valid byte-map case");
        d.registers = vec![fixed_reg(0, Width::B64, 80), fixed_reg(1, Width::B64, q)];
        let first = format!(
            "write_mem[bv{n},{e},align=1] %p,{}:bv{n}",
            0x1122334455667788u64 >> (64 - n)
        );
        let second = format!(
            "write_mem[bv{other},{e},align=1] %q,{}:bv{other}",
            0xaabbccddeeff1234u64 >> (64 - other)
        );
        let (a, b) = if reversed {
            (second, first)
        } else {
            (first, second)
        };
        let src = format!(
            "fn @alias() -> (bv{n},bv{other},bv{n}) {{entry: %p:bv64 = read_reg[0,bv64]\n %q:bv64 = read_reg[1,bv64]\n %before:bv{n} = read_mem[bv{n},{e},align=1] %p\n {a}\n %mid:bv{other} = read_mem[bv{other},{e},align=1] %q\n {b}\n %after:bv{n} = read_mem[bv{n},{e},align=1] %p\n ret %before,%mid,%after }}"
        );
        check(&src, d.clone(), host(&d));
    }
}
#[test]
fn m01_equal() {
    alias(0, 32, 32, false)
}
#[test]
fn m02_disjoint() {
    alias(-12, 64, 32, false)
}
#[test]
fn m03_every_partial_overlap() {
    for n in [2, 4, 8] {
        for off in 1 - n..n {
            alias(off, (n * 8) as u16, (n * 8) as u16, false);
        }
    }
}
#[test]
fn m04_unequal_both_orders() {
    for reverse in [true, false] {
        for i in -3..=3 {
            alias(i, 32, 16, reverse);
        }
    }
}
#[test]
fn m05_cross_argument_load() {
    alias(1, 64, 32, false)
}
#[test]
fn m06_live_pre_store_value() {
    alias(-1, 32, 16, true)
}
#[test]
fn m07_derived_updated_register() {
    for e in ORDERS {
        let mut d = domain();
        d.registers.push(fixed_reg(3, Width::B64, 64));
        let h = host(&d);
        check(
            &format!(
                "fn @reg() -> bv16 {{entry: write_reg[3,bv64] 75:bv64\n %r:bv64 = read_reg[3,bv64]\n %p:bv64 = add %r,2:bv64\n write_mem[bv16,{e},align=1] %p,346:bv16\n %v:bv16 = read_mem[bv16,{e},align=1] 77:bv64\n ret %v }}"
            ),
            d,
            h,
        );
    }
}
#[test]
fn m08_unaligned_is_legal() {
    for e in ORDERS {
        for n in [16, 32, 64] {
            run(&shell(&format!(
                "write_mem[bv{n},{e},align=1] 65:bv64,1234:bv{n}"
            )));
        }
    }
}
#[test]
fn m09_alignment_fault() {
    for e in ORDERS {
        for n in [16, 32, 64] {
            for a in [64, 65] {
                let b = run(&shell(&format!(
                    "write_mem[bv{n},{e},align={}] {a}:bv64,1234:bv{n}",
                    n / 8
                )));
                assert_eq!(
                    Transition::new(&b)
                        .check_frame(&ByteFootprint::Empty)
                        .is_ok(),
                    a == 65
                );
            }
        }
    }
}
fn last(n: u16, back: u64) {
    for e in ORDERS {
        let a = u64::MAX - back;
        let b = run(&shell(&format!(
            "write_mem[bv{n},{e},align=1] {a}:bv64,211:bv{n}"
        )));
        assert_eq!(
            Transition::new(&b)
                .check_frame(&ByteFootprint::Empty)
                .is_ok(),
            back + 1 < u64::from(n / 8)
        );
    }
}
#[test]
fn m10_final_byte() {
    last(8, 0)
}
#[test]
fn m11_exact_upper_bound() {
    last(64, 7);
    assert_eq!(
        checked_interval(i128::from(u64::MAX), -7, 8, 64)
            .expect("valid byte-map case")
            .end,
        1i128 << 64
    );
    assert!(checked_interval(i128::MAX, 1, 1, 64).is_err());
}
#[test]
fn m12_wrap() {
    for i in 0..7 {
        last(64, i)
    }
}
#[test]
fn m13_gba_cpu_event_and_physical_frame() {
    let mut d = domain();
    d.gba = true;
    d.regions[0].span = ByteSpan::absolute(0x2000000, d.regions[0].bytes.len() as u64).expect("span");
    d.regions[0].kind = RegionKind::ObservedRam;
    let h = HostContract {
        address: AddressRule::GbaPhysical,
        immutable_write: ImmutableWrite::RejectContractViolation,
        fault: FaultPolicy::RequireCompletion,
        events: EventPolicy::OrderedStores,
        memory: MemoryObservation::Selected,
        ..host(&d)
    };
    let src = "fn @gba() -> bv16 { entry: write_mem[bv16,le,align=1] 0x02000001:bv32,1234:bv16\n %v:bv16 = read_mem[bv16,le,align=1] 0x02000000:bv32\n ret %v }";
    let b = check(src, d, h);
    let t = Transition::new(&b);
    t.check_frame(&span(0x02000000, 2))
        .expect("valid byte-map case");
    assert_eq!(t.check_frame(&span(0x02000001, 2)), Err(Refusal::Overlap));
    assert!(
        t.check_model(&body(&src.replace("0x02000001", "0x02000000")))
            .is_err()
    );
}
fn ignore(d: &Domain) -> HostContract {
    HostContract {
        immutable_write: ImmutableWrite::IgnoreCoveredBytes,
        fault: FaultPolicy::NormalExecutions,
        events: EventPolicy::HiddenHost,
        memory: MemoryObservation::None,
        ..host(d)
    }
}
#[test]
fn m14_o32_negative_and_word_boundary() {
    for e in ORDERS {
        let mut d = domain();
        d.regions.clear();
        let h = HostContract {
            address: AddressRule::MipsSignExtended32,
            ..ignore(&d)
        };
        let b = check(
            &format!(
                "fn @mips() -> bv16 {{entry: write_mem[bv16,{e},align=1] 0x80000001:bv32,234:bv16\n %v:bv16 = read_mem[bv16,{e},align=1] 0xffffffff80000001:bv64\n ret %v }}"
            ),
            d.clone(),
            h.clone(),
        );
        Transition::new(&b)
            .check_frame(&span(0xffffffff80000001, 2))
            .expect("valid byte-map case");
        for a in [0x7fff_ffffu64, 0xffff_ffff] {
            let b = resolver(
                &shell(&format!("write_mem[bv16,{e},align=1] {a}:bv32,1:bv16")),
                None,
                d.clone(),
                h.clone(),
            );
            assert!(Transition::new(&b).check().is_err());
        }
    }
}
fn overlay() -> Domain {
    let mut d = domain();
    d.regions = vec![Region {
        kind: RegionKind::ReadOnly,
        span: ByteSpan::absolute(81, 1).expect("span"),
        bytes: vec![(203, 0)],
    }];
    d
}
#[test]
fn m15_cross_immutable_policies() {
    for e in ORDERS {
        let d = overlay();
        for h in [ignore(&d), host(&d)] {
            let fault = h.immutable_write == ImmutableWrite::FaultWholeAccess;
            let b = check(
                &shell(&format!(
                    "write_mem[bv32,{e},align=1] 80:bv64,0x11223344:bv32"
                )),
                d.clone(),
                h,
            );
            assert_eq!(
                Transition::new(&b)
                    .check_frame(&ByteFootprint::Empty)
                    .is_ok(),
                fault
            );
        }
    }
}
#[test]
fn m16_mixed_read() {
    for e in ORDERS {
        let d = overlay();
        check(
            &format!(
                "fn @mix() -> bv16 {{ entry: write_mem[bv8,{e},align=1] 80:bv64,17:bv8\n %v:bv16 = read_mem[bv16,{e},align=1] 80:bv64\n ret %v }}"
            ),
            d.clone(),
            host(&d),
        );
    }
}
#[test]
fn m17_first_committed_second_faults() {
    for e in ORDERS {
        let b = run(&shell(&format!(
            "write_mem[bv8,{e},align=1] 80:bv64,9:bv8\n write_mem[bv16,{e},align=2] 81:bv64,111:bv16\n write_mem[bv8,{e},align=1] 82:bv64,42:bv8"
        )));
        Transition::new(&b)
            .check_frame(&span(80, 1))
            .expect("valid byte-map case");
    }
}
#[test]
fn m18_restoration_and_intervening_observation() {
    for e in ORDERS {
        for input in ["", "%i:bv8 = read_input[3,bv8]"] {
            let src = shell(&format!(
                "write_mem[bv32,{e},align=1] 80:bv64,321:bv32\n{input}\nwrite_mem[bv32,{e},align=1] 80:bv64,0:bv32"
            ));
            let replies = if input.is_empty() {
                vec![]
            } else {
                vec![oracle::Reply::Input {
                    site: ir_core::provenance::Site::Inst(ir_core::ast::BlockId(0), 1),
                    source: 3,
                    value: Bits::from_u64(Width::B8, 7),
                }]
            };
            let mut oracle = ByteMap::default();
            let stop = oracle
                .run(&parse(&src).expect("restore body"), &[], &replies)
                .expect("restore trace");
            assert_eq!(stop, Stop::Exit(ir_eval::Exit::Return(vec![])));
            assert_eq!(
                oracle
                    .stores
                    .iter()
                    .map(|s| s.value.low_u64())
                    .collect::<Vec<_>>(),
                [321, 0]
            );
            assert!(oracle.ram.values().all(|&b| b == 0));
            let b = flat(&src);
            let t = Transition::new(&b);
            assert_eq!(
                t.check_model(&body(&shell(input))).is_ok(),
                input.is_empty()
            );
            assert_eq!(t.check_frame(&ByteFootprint::Empty), Err(Refusal::Overlap));
        }
    }
}
fn private(e: &str, at: u64) -> OriginalBodies {
    let mut d = domain();
    d.registers = vec![
        fixed_reg(0, Width::B64, 80),
        fixed_reg(1, Width::B64, at),
    ];
    let h = HostContract {
        stack: StackPolicy::HiddenWindow {
            sp: RegId(0),
            below: NonZeroU64::new(16).expect("valid byte-map case"),
            align: NonZeroU64::new(8).expect("valid byte-map case"),
        },
        ..host(&d)
    };
    check(
        &format!(
            "fn @alias() -> bv32 {{ entry: %p:bv64 = read_reg[1,bv64]\nwrite_mem[bv32,{e},align=1] %p,0x11223344:bv32\n %x:bv32 = read_mem[bv32,{e},align=1] 72:bv64\nret %x }}"
        ),
        d,
        h,
    )
}
#[test]
fn m19_pointer_aliases_private_window() {
    for e in ORDERS {
        let b = private(e, 72);
        assert_eq!(
            Transition::new(&b).check_frame(&span(80, 8)),
            Err(Refusal::Overlap)
        );
    }
}
#[test]
fn m20_adjacent_private_cells() {
    for e in ORDERS {
        let b = private(e, 74);
        let t = Transition::new(&b);
        for a in [72, 76] {
            assert_eq!(t.check_frame(&span(a, 4)), Err(Refusal::Overlap));
        }
        t.check_frame(&span(72, 8)).expect("valid byte-map case");
    }
}
#[test]
fn m21_nested_child_updates_parent_live_slot() {
    for e in ORDERS {
        let root = format!(
            "fn @parent() -> bv32 {{entry: call 0:bv32,4:bv64,next\n next: %v:bv32 = read_mem[bv32,{e},align=1] 72:bv64\nret %v }}"
        );
        let ops = format!("write_mem[bv32,{e},align=1] 72:bv64,0x11223344:bv32");
        let child = shell(&ops);
        let mut map = ByteMap::default();
        map.run(&parse(&child).expect("valid byte-map case"), &[], &[])
            .expect("valid byte-map case");
        let mut model = String::new();
        for (p, v) in map.ram {
            writeln!(model, "write_mem[bv8,le,align=1] {p}:bv64,{v}:bv8")
                .expect("valid byte-map case");
        }
        let d = domain();
        let b = resolver(&root, Some(&child), d.clone(), host(&d));
        let t = Transition::new(&b);
        t.check_model(&body(&format!(
            "fn @expected() -> bv32 {{entry: {model}ret 0x11223344:bv32 }}"
        )))
        .expect("valid byte-map case");
        assert_eq!(t.check_frame(&ByteFootprint::Empty), Err(Refusal::Overlap));
    }
}
#[test]
fn m22_hidden_alias_still_observable() {
    for e in ORDERS {
        let b = private(e, 72);
        let wrong = body(&format!(
            "fn @stale() -> bv32 {{entry: write_mem[bv32,{e},align=1] 72:bv64,0x11223344:bv32\nret 0:bv32 }}"
        ));
        assert_eq!(
            Transition::new(&b).check_model(&wrong),
            Err(Refusal::UnavailableProof)
        );
    }
}
#[test]
fn m23_home_space_is_not_callee_scratch() {
    for e in ORDERS {
        let b = private(e, 88);
        assert_eq!(
            Transition::new(&b).check_frame(&span(64, 16)),
            Err(Refusal::Overlap)
        );
    }
}
#[test]
fn m24_return_slot_is_not_callee_scratch() {
    for e in ORDERS {
        let b = private(e, 79);
        assert_eq!(
            Transition::new(&b).check_frame(&span(64, 16)),
            Err(Refusal::Overlap)
        );
    }
}

#[test]
fn symbolic_alias_not_just_enumerated_constants() {
    let mut d = domain();
    d.registers = vec![
        wire::RegisterDomain {
            reg: RegId(0),
            width: Width::B64,
            init: wire::RegisterInit::Range {
                lo: wire::encode_bits_le(&Bits::from_u64(Width::B64, 72)),
                hi: wire::encode_bits_le(&Bits::from_u64(Width::B64, 76)),
            },
        },
        wire::RegisterDomain {
            reg: RegId(1),
            width: Width::B64,
            init: wire::RegisterInit::Range {
                lo: wire::encode_bits_le(&Bits::from_u64(Width::B64, 72)),
                hi: wire::encode_bits_le(&Bits::from_u64(Width::B64, 76)),
            },
        },
    ];
    let h = host(&d);
    let src = "fn @cross() -> bv8 {entry: %p:bv64 = read_reg[0,bv64]\n %q:bv64 = read_reg[1,bv64]\nwrite_mem[bv8,le,align=1] %p,1:bv8\n %v:bv8 = read_mem[bv8,le,align=1] %q\nret %v }";
    let b = resolver(src, None, d, h);
    let t = Transition::new(&b);
    t.check_frame(
        &ByteFootprint::bounded(vec![ByteSpan {
            base: Base::EntryReg(RegId(0)),
            displacement: 0,
            len: NonZeroU64::MIN,
        }])
        .expect("valid byte-map case"),
    )
    .expect("valid byte-map case");
    t.check_model(&body(&src.replace(
        "%v:bv8 = read_mem[bv8,le,align=1] %q",
        "%eq:bv1 = eq %p,%q\n %v:bv8 = zext[bv8] %eq",
    )))
    .expect("valid byte-map case");
    assert_eq!(
        t.check_model(&body(&src.replace("ret %v", "ret 0:bv8"))),
        Err(Refusal::UnavailableProof)
    );
}
