//! Consumer baselines for receipt composition. Compare the same original L1
//! across hosts where possible; none of these tests needs a summary or seal.
mod oracle;
mod transition;

use std::borrow::Cow;

use ir_analysis::view::PreparedFunction;
use ir_core::{
    ast::{Access, Bits, BlockId, ContextId, Endian, Function, Operand, RegId, ValueId, Width},
    provenance::{Address, Site},
    text::parse,
};
use ir_eval::Exit;
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{self, Cmp, Rhs, Scope},
    compare::{self, Fault, Observe, Side, Table},
    equiv::{
        ObservationKind, PrivateStack, RamContract, RamExit, RamLimits,
        verify_ram_equivalence,
    },
    path::Limits,
    spec::{
        self, BinaryExit, Bus, Byte, ExactLimits, MemoryWord, Output, Region, RegionKind, Source,
        Store,
    },
};
use oracle::{ByteMap, ImmutableWrite, Reply, Stop};

fn byte(value: u8) -> Bits {
    Bits::from_u64(Width::B8, value.into())
}

fn divergence(
    left: &Function,
    right: &Function,
    c: &compare::Contract,
) -> Box<compare::Divergence> {
    let verdict = compare::compare(left, right, c, RamLimits::default());
    let compare::Verdict::Divergent(d) = verdict else {
        panic!("expected divergence: {verdict:?}")
    };
    d
}

#[test]
fn verify_observes_cpu_stores_but_reads_physical_final_bytes_and_raw_inputs() -> Result<(), String>
{
    let stores = "write_mem[bv16, le, align=1] 0x02000001:bv32, 0xabcd:bv16
                  write_mem[bv8, le, align=1] 0x02000003:bv32, %initial";
    let binary = parse(&format!(
        "fn @guest(%initial:bv8) -> () {{ entry:
        {stores}
        indirect_jump 1:bv32, 0x08001000:bv32
    }}"
    ))?;
    let model = |body: &str| {
        parse(&format!(
            "fn @model(%initial:bv8) -> () {{ entry:\n{body}\nret\n}}"
        ))
    };
    let spec = model(stores)?;
    let base = 0x0200_0000;
    let word = MemoryWord {
        address: base,
        width: Width::B32,
        endian: Endian::Little,
    };
    let initial = Source::Memory(MemoryWord {
        address: base + 1,
        width: Width::B8,
        ..word
    });
    let mut c = spec::Contract {
        binary_args: vec![initial.clone()],
        spec_args: vec![initial],
        binary_exit: BinaryExit::Indirect(Address {
            context: ContextId(1),
            pc: 0x0800_1000,
        }),
        binary_bus: Bus::Gba,
        spec_bus: Bus::Gba,
        regions: vec![Region {
            base,
            bytes: [0x10, 0x20, 0x30, 0x40].map(Byte::fixed).into(),
            kind: RegionKind::ObservedRam,
        }],
        outputs: vec![(Output::Memory(word), Output::Memory(word))],
        ..Default::default()
    };
    let exact =
        |s: &Function, c: &spec::Contract| spec::exact(&binary, s, c, ExactLimits::default());
    assert!(matches!(
        exact(&spec, &c)?,
        spec::Verdict::ProvedEquivalent { .. }
    ));
    let (a, b) = stores.split_once('\n').expect("two stores");
    let reversed = model(&format!("{b}\n{a}"))?;
    let spec::Verdict::Counterexample(order) = exact(&reversed, &c)? else {
        panic!("store order lost")
    };
    let expected = [
        Store {
            address: base + 1,
            access: Access {
                width: Width::B16,
                endian: Endian::Little,
                align: 1,
            },
            value: Bits::from_u64(Width::B16, 0xabcd),
        },
        Store {
            address: base + 3,
            access: Access {
                width: Width::B8,
                endian: Endian::Little,
                align: 1,
            },
            value: byte(0x20),
        },
    ];
    assert_eq!(order.binary_outputs.stores, expected);
    assert_eq!(
        order.spec_outputs.stores,
        [expected[1].clone(), expected[0].clone()]
    );
    assert_eq!(order.binary_outputs.outputs, order.spec_outputs.outputs);
    c.spec_bus = Bus::Flat;
    let spec::Verdict::Counterexample(bus) = exact(&spec, &c)? else {
        panic!("lost physical translation")
    };
    assert_eq!(bus.binary_outputs.stores, bus.spec_outputs.stores);
    assert_eq!(
        bus.binary_outputs.outputs,
        [Bits::from_u64(Width::B32, 0x2030_abcd)]
    );
    assert_eq!(
        bus.spec_outputs.outputs,
        [Bits::from_u64(Width::B32, 0x20ab_cd10)]
    );
    Ok(())
}

// The second store overlaps exactly one immutable byte. Split the loads so
// path's immutable lookup and ordinary RAM lookup are each exact.
const CROSS: &str = "fn @cross() -> (bv8,bv8) { entry:
    write_mem[bv8, le, align=1] 0x2000:bv64, 7:bv8
    write_mem[bv16, le, align=1] 0x2000:bv64, 0x1122:bv16
    %0:bv8 = read_mem[bv8, le, align=1] 0x2000:bv64
    %1:bv8 = read_mem[bv8, le, align=1] 0x2001:bv64
    ret %0, %1
}";

#[test]
fn verify_requires_mapped_writable_transfers_and_the_prescribed_exit() -> Result<(), String> {
    let f = parse(CROSS)?;
    let mut c = spec::Contract {
        regions: vec![Region {
            base: 0x2000,
            bytes: vec![Byte::fixed(0); 2],
            kind: RegionKind::Ram,
        }],
        outputs: vec![
            (Output::Return(0), Output::Return(0)),
            (Output::Return(1), Output::Return(1)),
        ],
        ..Default::default()
    };
    let exact = |b: &Function, c: &spec::Contract| spec::exact(b, &f, c, ExactLimits::default());
    assert!(matches!(
        exact(&f, &c)?,
        spec::Verdict::ProvedEquivalent { .. }
    ));
    let wrong = parse(&CROSS.replace("ret %0, %1", "indirect_jump 1:bv32, 0x4000:bv64"))?;
    assert!(
        exact(&wrong, &c)
            .expect_err("wrong exit")
            .contains("IndirectJump")
    );
    c.regions[0].kind = RegionKind::ReadOnly;
    assert!(
        exact(&f, &c)
            .expect_err("immutable write")
            .contains("read-only")
    );
    c.regions[0].kind = RegionKind::Ram;
    c.regions[0].bytes.pop();
    assert!(
        exact(&f, &c)
            .expect_err("second byte not mapped")
            .contains("unmapped")
    );
    Ok(())
}

#[test]
fn check_ignores_only_immutable_bytes_while_compare_faults_before_any_write() -> Result<(), String>
{
    let f = parse(CROSS)?;
    let image = ReadOnlyImage::new(&[(0x2001, &[0x99])])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, true)?;
    let scope = Scope::new(&prepared, Limits::default());
    let mut map = ByteMap {
        immutable: [(0x2001, 0x99)].into(),
        policy: ImmutableWrite::IgnoreCoveredBytes,
        ..Default::default()
    };
    let ignored = map.run(&f, &[], &[])?;
    assert_eq!(
        ignored,
        Stop::Exit(Exit::Return(vec![byte(0x22), byte(0x99)]))
    );
    assert!(matches!(
        check::reach(&scope, BlockId(0))?,
        check::Verdict::Witnessed(_)
    ));
    for (id, addr) in [(0, 0x2000), (1, 0x2001)] {
        let v = Operand::Value(ValueId(id));
        let expected = Rhs::constant(map.byte(addr)?);
        assert_eq!(
            check::assert(&scope, BlockId(0), &v, Cmp::Eq, expected)?,
            check::Verdict::Proved
        );
    }

    let c = compare::Contract {
        sides: [
            Side {
                image: (&image).into(),
                ..Default::default()
            },
            Side::default(),
        ],
        observe: Observe::Ram,
        ..Default::default()
    };
    let d = divergence(&f, &f, &c);
    let mut protected = ByteMap {
        immutable: map.immutable,
        ..Default::default()
    };
    let Stop::Fault(fault) = protected.run(&f, &[], &[])? else {
        panic!("partial commit")
    };
    assert_eq!(d.faults, [Some(fault), None]);
    assert_eq!(d.replay.left.exit, RamExit::Fault);
    assert_eq!(d.replay.left.memory[&0x2000], 7);
    assert_eq!(protected.ram, [(0x2000, 7)].into());
    assert_eq!(
        d.replay.right.exit,
        RamExit::Return(vec![byte(0x22), byte(0x11)])
    );
    Ok(())
}

#[test]
fn check_private_spills_do_not_require_general_ram_values() -> Result<(), String> {
    let f = parse(
        "fn @spill(%x:bv32) -> bv32 { entry:
        %sp:bv32 = read_reg[13, bv32]
        %slot:bv32 = sub %sp, 8:bv32
        write_mem[bv32, le, align=4] %slot, %x
        %r:bv32 = read_mem[bv32, le, align=4] %slot
        %hit:bv1 = eq %r, 0x12345678:bv32
        br_if %hit, yes, no
    yes: ret %r
    no: ret 0:bv32
    }",
    )?;
    let image = ReadOnlyImage::new(&[])?;
    for (abi, ram) in [(None, false), (Some(&arch_common::abi::AAPCS), false), (None, true)] {
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, abi, ram)?;
        let scope = Scope::new(&prepared, Limits::default()).with_smt_witness_only();
        let reached = check::reach(&scope, BlockId(1))?;
        if abi.is_none() && !ram {
            assert!(matches!(reached, check::Verdict::Unknown(_)), "{reached:?}");
            continue;
        }
        let check::Verdict::Witnessed(w) = reached else {
            panic!("{reached:?}")
        };
        assert_eq!(w.params, [Bits::from_u64(Width::B32, 0x1234_5678)]);
        if abi.is_some() {
            let sp = w.registers[&arch_common::registers::gba::SP].low_u64();
            assert!(sp >= 8 && sp.is_multiple_of(8));
        }
        let w = w.into_candidate();
        let mut map = ByteMap {
            registers: w.registers,
            ram: w.memory,
            ..Default::default()
        };
        assert_eq!(
            map.run(&f, &w.params, &[])?,
            Stop::Exit(Exit::Return(w.params))
        );
    }
    Ok(())
}

#[test]
fn faults_cut_check_paths_direct_hides_identity_compare_keeps_first_access() -> Result<(), String> {
    let read = "%unused:bv16 = read_mem[bv16, be, align=2] 1:bv64";
    let write = "write_mem[bv32, le, align=4] 3:bv64, 42:bv32";
    let body = |reg, prefix, first, second| {
        parse(&format!(
            "fn @fault() -> () {{ entry:
        write_reg[7, bv8] {reg}:bv8
        write_mem[bv8, le, align=1] 16:bv64, {prefix}:bv8
        {first}
        {second}
        ret
    }}"
        ))
    };
    let left = body(5, 7, read, write)?;
    let right = body(6, 7, write, read)?;
    let image = ReadOnlyImage::new(&[])?;
    for f in [&left, &right] {
        let prepared = PreparedFunction::new(Cow::Borrowed(f), &image, None, true)?;
        let scope = Scope::new(&prepared, Limits::default());
        assert_eq!(check::reach(&scope, BlockId(0))?, check::Verdict::Proved);
    }
    let direct =
        |r| verify_ram_equivalence(&left, r, &RamContract::default(), RamLimits::default());
    assert!(direct(&right)?.is_none());
    let diff =
        direct(&body(6, 8, write, read)?)?.expect("committed RAM remains observable on fault");
    assert!(diff.left.registers.is_empty() && diff.right.registers.is_empty());
    assert_eq!((diff.left.memory[&16], diff.right.memory[&16]), (7, 8));
    let d = divergence(&left, &right, &compare::Contract::default());
    assert_eq!(d.first, "exit.fault");
    assert_eq!(
        d.faults,
        [
            Some(Fault {
                address: 1,
                access: Access {
                    width: Width::B16,
                    endian: Endian::Big,
                    align: 2
                },
                write: false
            }),
            Some(Fault {
                address: 3,
                access: Access {
                    width: Width::B32,
                    endian: Endian::Little,
                    align: 4
                },
                write: true
            }),
        ]
    );
    Ok(())
}

#[test]
fn direct_excludes_sp_independent_aliases_compare_only_hides_the_window() -> Result<(), String> {
    let body = |load: &str, store: &str| {
        parse(&format!(
            "fn @alias(%p:bv64) -> bv8 {{ entry:
        %sp:bv64 = read_reg[4, bv64]
        %slot:bv64 = sub %sp, 1:bv64
        {store}
        %out:bv8 = read_mem[bv8, le, align=1] {load}
        ret %out
    }}"
        ))
    };
    let store = "write_mem[bv8, le, align=1] %slot, 91:bv8";
    let private_stack = Some(PrivateStack {
        sp: RegId(4),
        frame: 8,
        alignment: 8,
    });
    let direct = RamContract {
        private_stack,
        ..Default::default()
    };
    let relational = compare::Contract {
        private_stack,
        observe: Observe::Ram,
        ..Default::default()
    };
    let left = body("%p", store)?;
    let right = body("%p", "")?;
    assert!(verify_ram_equivalence(&left, &right, &direct, RamLimits::default())?.is_none());
    let d = divergence(&left, &right, &relational);
    let slot = d.replay.registers[&RegId(4)].low_u64() - 1;
    assert_eq!(d.replay.inputs[0].low_u64(), slot);
    assert_eq!(d.replay.left.exit, RamExit::Return(vec![byte(91)]));
    assert_ne!(d.replay.left.exit, d.replay.right.exit);
    assert!(!d.replay.left.memory.contains_key(&slot));
    // An SP-derived read is allowed to see the store even on the direct host.
    let diff = verify_ram_equivalence(
        &body("%slot", store)?,
        &body("%slot", "")?,
        &direct,
        RamLimits::default(),
    )?
    .expect("private does not mean unreadable");
    assert_ne!(diff.left.exit, diff.right.exit);
    Ok(())
}

#[test]
fn direct_events_see_transient_ram_compare_can_hide_the_trace() -> Result<(), String> {
    let body = |v| {
        parse(&format!(
            "fn @events() -> bv8 {{ entry:
        write_mem[bv8, le, align=1] 8:bv64, {v}:bv8
        %a:bv8 = read_input[3, bv8]
        write_mem[bv8, le, align=1] 8:bv64, 0:bv8
        %b:bv8 = read_input[4, bv8]
        ret %b
    }}"
        ))
    };
    let (l, r) = (body(5)?, body(6)?);
    let d = verify_ram_equivalence(&l, &r, &RamContract::default(), RamLimits::default())?
        .expect("transient store");
    assert_eq!(
        d.left.events,
        [3, 4].map(|id| (ObservationKind::ReadInput(id, Width::B8), None))
    );
    assert_eq!(
        (
            d.left.host_state[&0].memory[&8],
            d.right.host_state[&0].memory[&8]
        ),
        (5, 6)
    );
    assert_eq!(d.left.host_state[&1].memory[&8], 0);
    assert_eq!(d.left.memory, d.right.memory);
    assert_eq!(
        d.left.exit,
        RamExit::Return(vec![d.host_reads[&(1, Width::B8)].clone()])
    );
    assert!(matches!(
        compare::compare(&l, &r, &Default::default(), RamLimits::default()),
        compare::Verdict::Equivalent(_)
    ));
    let c = compare::Contract {
        observe: Observe::Events,
        ..Default::default()
    };
    assert_eq!(divergence(&l, &r, &c).first, "event[0].ram[0x8]");
    Ok(())
}

#[test]
fn compare_side_local_overlay_precedes_image_and_only_selected_registers_escape()
-> Result<(), String> {
    let f = parse(
        "fn @mixed() -> () { entry:
        write_mem[bv8, le, align=1] 0x600:bv64, 0x11:bv8
        %mixed:bv16 = read_mem[bv16, be, align=1] 0x600:bv64
        write_reg[7, bv16] %mixed
        ret
    }",
    )?;
    let image = ReadOnlyImage::new(&[(0x601, &[0x33])])?;
    let mut c = compare::Contract {
        sides: [
            Side {
                image: (&image).into(),
                table: Some(Table {
                    base: 0x601,
                    bytes: vec![0x22],
                }),
            },
            Side {
                image: (&image).into(),
                table: None,
            },
        ],
        observe: Observe::Ram,
        ..Default::default()
    };
    assert!(matches!(
        compare::compare(&f, &f, &c, RamLimits::default()),
        compare::Verdict::Equivalent(_)
    ));
    c.registers.insert(RegId(7));
    let d = divergence(&f, &f, &c);
    assert_eq!(d.first, "exit.reg7");
    for (side, low) in [(&d.replay.left, 0x22), (&d.replay.right, 0x33)] {
        let mut map = ByteMap {
            immutable: [(0x601, low)].into(),
            ..Default::default()
        };
        assert_eq!(map.run(&f, &[], &[])?, Stop::Exit(Exit::Return(vec![])));
        assert_eq!(side.registers[&RegId(7)], map.registers[&RegId(7)]);
        assert_eq!(side.registers[&RegId(7)].low_u64(), 0x1100 | u64::from(low));
    }
    Ok(())
}

#[test]
fn direct_original_body_shares_overlapping_bytes_with_its_caller() -> Result<(), String> {
    let caller = parse(
        "fn @caller() -> bv32 { entry:
        call 0:bv32, 0x1000:bv64, done
    done:
        %out:bv32 = read_mem[bv32, le, align=1] 0x101:bv64
        ret %out
    }",
    )?;
    for (endian, bytes) in [
        ("le", [0x44, 0xbb, 0xaa, 0x11]),
        ("be", [0x11, 0xaa, 0xbb, 0x44]),
    ] {
        let callee = parse(&format!(
            "fn @helper() -> () {{ entry:
            write_mem[bv32, {endian}, align=1] 0x101:bv64, 0x11223344:bv32
            write_mem[bv16, {endian}, align=1] 0x102:bv64, 0xaabb:bv16
            ret
        }}"
        ))?;
        let mut map = ByteMap::default();
        assert_eq!(
            map.run(&callee, &[], &[])?,
            Stop::Exit(Exit::Return(vec![]))
        );
        assert_eq!(map.ram.values().copied().collect::<Vec<_>>(), bytes);
        assert_eq!(
            map.stores.iter().map(|s| s.address).collect::<Vec<_>>(),
            [0x101, 0x102]
        );
        let target = Address {
            context: ContextId(0),
            pc: 0x1000,
        };
        use ir_sat::receipt::{MachineKind, Program,RamPlan};
        let p = |pc,body| Program::supplied(pc,MachineKind::GbaAapcs,&arch_common::abi::AAPCS,body);
        let plan = RamPlan::originals(p(Address { pc:0,..target },caller.clone())?,[p(target,callee)?]).map_err(|e|e.to_string())?;
        let contract = RamContract { calls:[Some(&plan),None], ..Default::default() };
        let result = u32::from_le_bytes(bytes);
        let flat = parse(&format!(
            "fn @flat() -> bv32 {{ entry:
            write_mem[bv32, le, align=1] 0x101:bv64, {result}:bv32
            ret {result}:bv32
        }}"
        ))?;
        assert!(verify_ram_equivalence(plan.original(), &flat, &contract, RamLimits::default())?.is_none());
    }
    Ok(())
}

#[test]
fn original_body_consumes_dynamic_replies_in_order_and_rejects_bad_tapes() -> Result<(), String> {
    let f = parse(
        "fn @draw() -> (bv8,bv8) { entry:
        jump draw(1:bv1, 0:bv8)
    draw(%again:bv1, %sum:bv8):
        %v:bv8 = read_input[3, bv8]
        %next:bv8 = add %sum, %v
        br_if %again, draw(0:bv1, %next), done
    done:
        device_write[9, bv8] %v
        %r:bv8 = read_reg[7, bv8]
        ret %next, %r
    }",
    )?;
    let input = |source, value| Reply::Input {
        site: Site::Inst(BlockId(1), 0),
        source,
        value,
    };
    let tape = [
        input(3, byte(5)),
        input(3, byte(7)),
        Reply::DeviceWrite {
            site: Site::Inst(BlockId(2), 0),
            port: 9,
            payload: byte(7),
            registers: [(RegId(7), byte(42))].into(),
        },
    ];
    let run = |tape: &[Reply]| ByteMap::default().run(&f, &[], tape);
    assert_eq!(
        run(&tape)?,
        Stop::Exit(Exit::Return(vec![byte(12), byte(42)]))
    );
    for bad in [
        input(4, byte(5)),
        input(3, Bits::from_u64(Width::B16, 5)),
        tape[2].clone(),
    ] {
        let mut changed = tape.clone();
        changed[0] = bad;
        assert!(run(&changed).is_err());
    }
    let mut reordered = tape.clone();
    reordered.swap(0, 1);
    assert!(
        run(&reordered).is_err(),
        "last draw must match the device payload"
    );
    assert!(run(&tape[..2]).is_err());
    assert!(run(&[&tape[..], &tape[..1]].concat()).is_err());
    Ok(())
}
