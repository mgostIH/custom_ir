//! Adversarial reader tests. Reseal mutated records and update the manifest
//! so that reconstruction, not just digest consistency, has to reject them.
use arch_common::sha256::digest;
use ir_analysis::Pc;
use ir_core::{
    ast::{ContextId, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_sat::{
    receipt::{ExactMethod::*, *},
    spec,
};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};
use wire::{Domain, ExactRecord, Manifest, ProofRecord, Region, RegionKind};
#[path = "receipts/guard.rs"]
mod guard;
#[path = "receipts/elimination.rs"]
mod elimination;

struct Package(PathBuf);
impl Drop for Package {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn hex(key: &wire::Digest) -> String {
    key.iter().map(|b| format!("{b:02x}")).collect()
}
fn file(dir: &Path, group: &str, key: &wire::Digest, ext: &str) -> PathBuf {
    dir.join(group).join(format!("{}.{ext}", hex(key)))
}
impl Package {
    fn new(rs: &[Request]) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let path = std::env::temp_dir().join(format!(
            "custom-ir-claims-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).expect("fresh package");
        let package = Self(path);
        publish(&package.0, rs).expect("generate genuine fixture");
        admit(&package.0, rs).expect("admit original");
        package
    }
    fn manifest(&self) -> Manifest {
        wire::decode(&fs::read(self.0.join("manifest.json")).expect("read manifest"))
            .expect("decode manifest")
    }
    fn replace(&self, m: &Manifest) {
        fs::write(
            self.0.join("manifest.json"),
            wire::encode(m).expect("encode manifest"),
        )
        .expect("replace manifest");
    }
    fn change(&self, edit: impl FnOnce(&mut ProofRecord)) {
        let mut m = self.manifest();
        let old = m.roots[0];
        let path = file(&self.0, "proofs", &old, "json");
        let mut proof: ProofRecord =
            wire::decode(&fs::read(path).expect("read proof")).expect("decode proof");
        edit(&mut proof);
        let new = *proof.key().bytes();
        assert_ne!(old, new);
        fs::write(
            file(&self.0, "proofs", &new, "json"),
            wire::encode(&proof).expect("encode mutation"),
        )
        .expect("write mutated proof");
        m.roots[0] = new;
        m.nodes
            .iter_mut()
            .find(|n| n.proof == old)
            .expect("root inventory")
            .proof = new;
        self.replace(&m);
    }
    fn claim(&self, edit: impl FnOnce(&mut wire::ClaimRecord)) {
        let path = file(&self.0, "claims", &self.manifest().nodes[0].claim, "json");
        let mut c = wire::decode(&fs::read(&path).expect("read claim")).expect("decode claim");
        edit(&mut c);
        fs::write(path, wire::encode(&c).expect("encode claim")).expect("change claim");
    }
    fn rejects(&self, rs: &[Request]) {
        assert!(admit(&self.0, rs).is_err());
    }
}
fn at(pc: u64) -> Address {
    Address {
        context: ContextId(0),
        pc,
    }
}
const RET: &str = "fn @unchanged() -> () { entry: ret }";
fn request(pc: u64, src: &str, method: ExactMethod) -> Request {
    let program = Program::supplied(
        at(pc),
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        parse(src).expect("parse body"),
    )
    .expect("verify original");
    let d = Domain {
        registers: vec![wire::RegisterDomain {
            reg: RegId(0),
            width: Width::B8,
            init: wire::RegisterInit::Range { lo: vec![0], hi: vec![3] },
        }],
        regions: vec![Region {
            span: ByteSpan::absolute(16, 2).expect("span"),
            kind: RegionKind::Ram,
            bytes: vec![(0, 1), (3, 0)],
        }],
        gba: false,
        target: None,
        requires: None,
    };
    Request::new(program, parse(RET).expect("parse return"), d, method).expect("valid request")
}
#[test]
fn exhaustive_cannot_skip_a_possible_incompatible_layout() -> Result<(), Refusal> {
    use ir_core::ast::Bits;
    use spec::{Byte, Contract, WordInit};
    let reg = RegId(0);
    let pointer = |v| Bits::from_u64(Width::B32, v);
    let mut c = Contract {
        registers: [(reg, WordInit::range(pointer(0x1000), pointer(0x1001))?)].into(),
        preserved: vec![reg],
        regions: vec![
            spec::Region::absolute(0x1000, vec![Byte::fixed(0)], spec::RegionKind::Ram)?,
            spec::Region {
                span: ByteSpan { base: Base::EntryReg(reg), displacement: 0, len: std::num::NonZeroU64::MIN },
                bytes: vec![Byte::fixed(1)], kind: spec::RegionKind::Ram,
            },
        ],
        ..Default::default()
    };
    let build = |c| Request::verification(request(0, RET, ExactExhaustive).program, parse(RET)?, c, ExactExhaustive);
    // An incompatible value excludes a register assignment, not the domain.
    let _valid = Package::new(&[build(c.clone())?]);
    c.regions[1].bytes[0] = Byte::fixed(0);
    c.regions[1].kind = spec::RegionKind::ReadOnly;
    let dir = Package(std::env::temp_dir().join(format!("bad-layout-{}", std::process::id())));
    fs::create_dir(&dir.0)?;
    let error = publish(&dir.0, &[build(c)?]).expect_err("backing conflict is not a skipped assignment");
    assert!(error.to_string().contains("incompatible"), "{error}");
    Ok(())
}

#[test]
fn noncanonical_and_malformed_wide_register_domains_are_refused() {
    let mut r = request(4, RET, ExactSmtUnsat);
    // Wrong byte length for 128-bit register (15 instead of 16 bytes).
    r.domain.registers[0] = wire::RegisterDomain {
        reg: RegId(0),
        width: Width::new(128).expect("valid IR width"),
        init: wire::RegisterInit::Fixed { bytes: vec![0; 15] },
    };
    assert!(Request::new(r.program.clone(), parse(RET).expect("model"), r.domain.clone(), r.method).is_err());

    // Nonzero unused high bit for 65-bit and 127-bit registers.
    r.domain.registers[0] = wire::RegisterDomain {
        reg: RegId(0),
        width: Width::new(65).expect("valid IR width"),
        init: wire::RegisterInit::Fixed { bytes: vec![0, 0, 0, 0, 0, 0, 0, 0, 0x02] },
    };
    assert!(Request::new(r.program.clone(), parse(RET).expect("model"), r.domain.clone(), r.method).is_err());
    r.domain.registers[0] = wire::RegisterDomain {
        reg: RegId(0),
        width: Width::new(127).expect("valid IR width"),
        init: wire::RegisterInit::Fixed { bytes: [vec![0; 15], vec![0x80]].concat() },
    };
    assert!(Request::new(r.program.clone(), parse(RET).expect("model"), r.domain.clone(), r.method).is_err());

    // Reversed range.
    r.domain.registers[0] = wire::RegisterDomain {
        reg: RegId(0),
        width: Width::B8,
        init: wire::RegisterInit::Range { lo: vec![5], hi: vec![3] },
    };
    assert!(Request::new(r.program.clone(), parse(RET).expect("model"), r.domain.clone(), r.method).is_err());

    // Singleton and full-width ranges must use Fixed and Full respectively.
    r.domain.registers[0] = wire::RegisterDomain {
        reg: RegId(0),
        width: Width::B8,
        init: wire::RegisterInit::Range { lo: vec![7], hi: vec![7] },
    };
    assert!(Request::new(r.program.clone(), parse(RET).expect("model"), r.domain.clone(), r.method).is_err());
    r.domain.registers[0] = wire::RegisterDomain {
        reg: RegId(0),
        width: Width::B8,
        init: wire::RegisterInit::Range { lo: vec![0], hi: vec![0xff] },
    };
    assert!(Request::new(r.program.clone(), parse(RET).expect("model"), r.domain.clone(), r.method).is_err());

    // Region span length mismatch must be rejected on decode/admission.
    let mut bad_span = request(4, RET, ExactSmtUnsat);
    bad_span.domain.regions[0].span = ByteSpan::absolute(16, 4).expect("4-byte span");
    let dir_bad = std::env::temp_dir().join(format!("bad-span-v4-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir_bad);
    fs::create_dir(&dir_bad).expect("fresh output");
    let _pkg_bad = Package(dir_bad);
    assert!(publish(&_pkg_bad.0, &[bad_span]).is_err());

    // Valid 128-bit fixed register survives publish -> admit -> reopen -> replay intact.
    let hi_bits: [u8; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
    let wide_prog = Program::supplied(
        at(4),
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        parse("fn @wide128() -> () { entry: %x: bv128 = read_reg[0, bv128]\n write_reg[0, bv128] %x\n ret }")
            .expect("wide128 body"),
    )
    .expect("verified wide128");
    let wide_domain = Domain {
        registers: vec![wire::RegisterDomain {
            reg: RegId(0),
            width: Width::new(128).expect("valid IR width"),
            init: wire::RegisterInit::Fixed { bytes: hi_bits.to_vec() },
        }],
        regions: vec![],
        gba: false,
        target: None,
        requires: None,
    };
    let wide_req = Request::new(
        wide_prog,
        parse("fn @wide128() -> () { entry: ret }").expect("model"),
        wide_domain,
        ExactSmtUnsat,
    )
    .expect("128-bit register supported in Receipt v4");
    let wide_pkg = Package::new(std::slice::from_ref(&wide_req));
    let wide_plan = admit(&wide_pkg.0, &[wide_req]).expect("128-bit receipt admits and reopens");
    let admitted_domain = &wide_plan.contract(at(4)).expect("contract").1;
    assert_eq!(
        admitted_domain.registers[0].init,
        wire::RegisterInit::Fixed { bytes: hi_bits.to_vec() }
    );

    // Noncanonical entry precondition cases: exit moment, missing byte map,
    // wrong width, noncanonical constant high bits, and cyclic predicate.
    let pred_ok = parse("fn @nonzero(%x: bv8) -> bv1 { entry: %ok: bv1 = ne %x, 0:bv8\n ret %ok }")
        .expect("valid predicate");
    let pred_body = std::sync::Arc::new(
        ir_core::verified::OwnedVerifiedFunction::verify(pred_ok).expect("verified"),
    );
    let widths = [(RegId(0), Width::B8)].into();
    let mapped = [ByteSpan::absolute(16, 2).expect("span")];
    assert!(
        Predicate::check_mapped(
            std::sync::Arc::clone(&pred_body),
            Box::new([ValueSource::Register { when: Moment::Exit, reg: RegId(0) }]),
            Moment::Entry,
            &widths,
            &[],
            &mapped,
        )
        .is_err(),
        "exit-state register in entry predicate must be rejected"
    );
    assert!(
        Predicate::check_mapped(
            std::sync::Arc::clone(&pred_body),
            Box::new([ValueSource::Bytes {
                when: Moment::Entry,
                range: ByteSpan::absolute(64, 1).expect("unmapped"),
                endian: ir_core::ast::Endian::Little,
            }]),
            Moment::Entry,
            &widths,
            &[],
            &mapped,
        )
        .is_err(),
        "unmapped byte span in entry predicate must be rejected"
    );
    assert!(
        Predicate::check_mapped(
            std::sync::Arc::clone(&pred_body),
            Box::new([ValueSource::Constant(ir_core::ast::Bits::from_u64(Width::B16, 1))]),
            Moment::Entry,
            &widths,
            &[],
            &mapped,
        )
        .is_err(),
        "wrong-width predicate argument must be rejected"
    );
    assert!(
        wire::decode_bits_le(Width::new(65).expect("65-bit"), &[0, 0, 0, 0, 0, 0, 0, 0, 2]).is_err(),
        "noncanonical constant high bit must be rejected"
    );
    let pred_cycle = parse("fn @cyc(%x: bv8) -> bv1 { entry: jump loop\n loop: br_if 1:bv1, loop, done\n done: ret 1:bv1 }")
        .expect("cyclic predicate IR");
    assert!(
        Predicate::check_mapped(
            std::sync::Arc::new(ir_core::verified::OwnedVerifiedFunction::verify(pred_cycle).expect("verified")),
            Box::new([ValueSource::Register { when: Moment::Entry, reg: RegId(0) }]),
            Moment::Entry,
            &widths,
            &[],
            &mapped,
        )
        .is_err(),
        "cyclic entry predicate must be rejected"
    );
    // Domain with requires rejected on non-interface Request::new.
    let mut with_req = request(4, RET, ExactSmtUnsat);
    with_req.domain.requires = Some(wire::PreconditionRecord { conjuncts: vec![] });
    assert!(
        Request::new(with_req.program, parse(RET).expect("model"), with_req.domain, with_req.method).is_err(),
        "non-interface request must not silently drop domain.requires"
    );

    // Wrapping absolute MemoryWord rejected before decoding width/address.
    let wrap_word = wire::MemoryWord {
        span: ByteSpan {
            base: Base::Absolute(u64::MAX),
            displacement: 0,
            len: std::num::NonZeroU64::new(2).expect("len"),
        },
        endian: ir_core::ast::Endian::Little,
    };
    assert!(wrap_word.absolute_address().is_err(), "wrapping absolute MemoryWord must be rejected");
}

#[test]
fn pure_entry_precondition_constrains_exact_replay_and_receipt_roundtrip() -> Result<(), String> {
    use ir_core::ast::{Bits, RegId, Width};
    use spec::{Contract, ExactLimits, Output, Verdict, WordInit, exact, replay};

    let binary = parse("fn @id() -> () { entry: %x: bv8 = read_reg[0, bv8]\n write_reg[0, bv8] %x\n ret }")?;
    let spec_zero = parse("fn @zero() -> bv8 { entry: ret 0:bv8 }")?;
    let pred_fn = parse("fn @is_zero(%x: bv8) -> bv1 { entry: %z: bv1 = eq %x, 0:bv8\n ret %z }")?;
    let pred = Predicate::check(
        std::sync::Arc::new(
            ir_core::verified::OwnedVerifiedFunction::verify(pred_fn).map_err(|e| e.to_string())?,
        ),
        Box::new([ValueSource::Register { when: Moment::Entry, reg: RegId(0) }]),
        Moment::Entry,
        &[(RegId(0), Width::B8)].into(),
        &[],
    )?;
    let base_contract = Contract {
        registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
        spec_args: vec![],
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        ..Default::default()
    };
    // Without `requires`, guest returning r0 mismatches spec returning 0.
    assert!(matches!(
        exact(&binary, &spec_zero, &base_contract, ExactLimits::default())?,
        Verdict::Counterexample(_)
    ));

    // With `requires r0 == 0`, exact proves equivalence and replay rejects r0 == 1.
    let mut guarded = base_contract;
    guarded.requires = Some(Precondition {
        conjuncts: Box::new([Requirement::Predicate(pred)]),
    });
    assert!(matches!(
        exact(&binary, &spec_zero, &guarded, ExactLimits::default())?,
        Verdict::ProvedEquivalent { .. }
    ));
    let bad_case = spec::Case {
        registers: [(RegId(0), Bits::from_u64(Width::B8, 1))].into(),
        memory: vec![],
    };
    assert!(replay(&binary, &spec_zero, &guarded, &bad_case, 16).is_err());

    // Roundtrip through Receipt v4 publish -> admit -> reopen.
    let prog = Program::supplied(at(4), MachineKind::GbaAapcs, &arch_common::abi::AAPCS, binary.clone())
        .map_err(|e| e.to_string())?;
    let req = Request::verification(prog, spec_zero.clone(), guarded.clone(), ExactSmtUnsat)
        .map_err(|e| e.to_string())?;
    assert!(req.domain.requires.is_some(), "domain.requires must persist in Receipt v4");
    let pkg = Package::new(std::slice::from_ref(&req));
    let plan = admit(&pkg.0, &[req]).map_err(|e| e.to_string())?;
    assert!(plan.contract(at(4)).expect("admitted").1.requires.is_some());

    // Unsatisfiable entry precondition must NOT produce a vacuous ProvedEquivalent.
    let false_fn = parse("fn @false(%x: bv8) -> bv1 { entry: ret 0:bv1 }")?;
    let false_pred = Predicate::check(
        std::sync::Arc::new(
            ir_core::verified::OwnedVerifiedFunction::verify(false_fn).map_err(|e| e.to_string())?,
        ),
        Box::new([ValueSource::Register { when: Moment::Entry, reg: RegId(0) }]),
        Moment::Entry,
        &[(RegId(0), Width::B8)].into(),
        &[],
    )?;
    let mut unsat_c = guarded.clone();
    unsat_c.requires = Some(Precondition {
        conjuncts: Box::new([Requirement::Predicate(false_pred)]),
    });
    assert!(
        exact(&binary, &spec_zero, &unsat_c, ExactLimits::default()).is_err(),
        "unsatisfiable requires must fail instead of proving vacuously"
    );

    // Non-Predicate Requirement variants and empty PreconditionRecord must be rejected.
    let mut non_pred = guarded.clone();
    non_pred.requires = Some(Precondition {
        conjuncts: Box::new([Requirement::StackCongruent]),
    });
    assert!(non_pred.validate(&binary, &spec_zero).is_err());
    let mut empty_req = guarded.clone();
    empty_req.requires = Some(Precondition {
        conjuncts: Box::new([]),
    });
    let prog2 = Program::supplied(at(4), MachineKind::GbaAapcs, &arch_common::abi::AAPCS, binary.clone())
        .map_err(|e| e.to_string())?;
    assert!(Request::verification(prog2, spec_zero.clone(), empty_req, ExactSmtUnsat).is_err());

    // Wrapping Region::absolute_base() and overlapping fixed/free bits must fail.
    let wrap_region = wire::Region {
        span: ByteSpan {
            base: Base::Absolute(u64::MAX),
            displacement: 0,
            len: std::num::NonZeroU64::new(2).expect("len"),
        },
        kind: wire::RegionKind::Ram,
        bytes: vec![(0, 0); 2],
    };
    assert!(wrap_region.absolute_base().is_err());
    assert!(wrap_region.validate().is_err());
    let overlap_region = wire::Region {
        span: ByteSpan::absolute(16, 1).expect("span"),
        kind: wire::RegionKind::Ram,
        bytes: vec![(1, 1)],
    };
    assert!(overlap_region.validate().is_err());

    // Wide >64-bit register override must return Err cleanly (never underflow panic).
    let mut wide_c = Contract {
        registers: [(RegId(0), WordInit::Full(Width::new(128).expect("bv128")))].into(),
        outputs: vec![(Output::Register(RegId(0)), Output::Register(RegId(0)))],
        ..Default::default()
    };
    wide_c.calls = None;
    let wide_bin = parse("fn @w() -> () { entry: ret }")?;
    assert!(
        spec::differential_with_register_cases(
            &wide_bin,
            &wide_bin,
            &wide_c,
            spec::DifferentialOptions { cases: 1, ..Default::default() },
            |_| vec![(RegId(0), 1)],
        )
        .is_err(),
        "override on >64-bit register must return Err without panic"
    );

    Ok(())
}
fn plain(method: ExactMethod) -> Request {
    request(4, RET, method)
}
fn caller(pc: u64, child: u64, method: ExactMethod) -> Request {
    request(
        pc,
        &format!("fn @parent() -> () {{ entry: call 0:bv32, {child}:bv64, done\n done: ret }}"),
        method,
    )
}
fn graph() -> Vec<Request> {
    vec![
        caller(12, 8, ExactSatDrat),
        caller(8, 4, ExactSmtUnsat),
        plain(ExactExhaustive),
    ]
}
#[test]
fn admitted_replay_uses_the_original_nested_calls_not_the_bare_model() {
    let requests = graph();
    let package = Package::new(&requests);
    let plan = admit(&package.0, &requests).expect("reopen");
    let bodies = plan.originals(at(12)).expect("rebind admitted closure");
    let root = plan
        .receipt(at(12))
        .expect("parent")
        .statement()
        .subject()
        .id();
    assert_eq!(bodies.subject(), root);
    let witness = Witness {
        subject: root,
        initial: InitialState::default(),
        replies: Box::new([]),
    };
    // A replacement ret would fit in one step. The three originals take five.
    assert!(matches!(
        bodies.replay(witness.clone(), None, ReplayLimits { steps: 4, depth: 2 }),
        Err(Refusal::Budget(_))
    ));
    let run = bodies
        .replay(witness, None, ReplayLimits { steps: 5, depth: 2 })
        .expect("nested originals");
    assert_eq!(run.observation().exit, Some(Exit::Returned));
    assert_eq!(run.observation().memory[&17], 3);
    assert!(plan.originals(at(99)).is_err());
}
#[test]
fn admitted_writes_survive_paired_cuts_and_failed_induction_replays_from_entry() -> Result<(), Refusal> {
    use ir_sat::{compare::{Contract,Proof,Verdict,compare},equiv::RamLimits};
    let root = Program::supplied(at(0),MachineKind::GbaAapcs,&arch_common::abi::AAPCS,parse("fn @root() -> bv8 {
        entry:
            write_mem[bv8, le, align=1] 16:bv64, 0:bv8
            jump head
        head:
            %again:bv1 = read_input[1,bv1]
            br_if %again, next, exit
        next:
            call 0:bv32, 8:bv64, head
        exit:
            %v:bv8 = read_mem[bv8, le, align=1] 16:bv64
            ret %v
    }")?)?;
    let bind = |byte:u8|->Result<RamPlan,Refusal> {
        let store=format!("fn @store() -> () {{ entry:
            write_mem[bv8, le, align=1] 16:bv64, {byte}:bv8
            ret
        }}");
        let mut leaf=request(4,&store,ExactSmtUnsat);
        let mut parent=caller(8,4,ExactSmtUnsat);
        for r in [&mut leaf,&mut parent] {
            *r=Request::new(r.program.clone(),parse(&store)?,r.domain.clone(),ExactSmtUnsat)?;
        }
        let requests=[leaf,parent];
        let package=Package::new(&requests);
        let plan = admit(&package.0,&requests)?;
        let mut c = Contract::default();
        let bind = |c: &Contract| plan.ram_calls(&root,RamHost::Comparison(c,&c.sides[0]));
        let base = bind(&c)?;
        let id = |p:&RamPlan| p.decisions().next().expect("site").invocation;
        c.canonical_48 = true;
        let canonical = id(&bind(&c)?);
        assert_ne!(id(&base),canonical);
        c.registers.insert(RegId(3));
        let selected = id(&bind(&c)?);
        assert_ne!(canonical,selected);
        c.sides[0].table = Some(ir_sat::compare::Table { base: 128, bytes:vec![1] });
        let overlay = id(&bind(&c)?);
        assert_ne!(selected,overlay);
        c.private_stack = Some(ir_sat::equiv::PrivateStack { sp:RegId(13), frame:64, alignment:8 });
        assert_ne!(overlay,id(&bind(&c)?));
        Ok(base)
    };
    let (a,b)=(bind(1)?,bind(2)?);
    assert!(a.decisions().any(|d| d.target==at(4) && d.applied.is_some()));
    let check=|other:&RamPlan|compare(a.original(),other.original(),&Contract {
        calls:[Some(&a),Some(other)],..Default::default()
    },RamLimits{max_blocks:16,..Default::default()});
    assert!(matches!(check(&a),Verdict::Equivalent(Proof::Lockstep{..})));
    let Verdict::Divergent(d)=check(&b) else {panic!("lost nested write")};
    assert_eq!(d.replay.left.memory[&16],1);
    assert_eq!(d.replay.right.memory[&16],2);
    assert_eq!(d.replay.host_reads[&(0,Width::B1)].low_u64(),1);
    Ok(())
}

fn induction() -> Request {
    let mut r = request(
        24,
        "fn @loop() -> () {entry: jump head(1:bv8)
        head(%n:bv8): %end:bv1 = eq %n, 0:bv8
        br_if %end, done, more
        more: %prev:bv8 = sub %n, 1:bv8
        jump head(%prev)
        done: ret }",
        ExactInductive,
    );
    let param = spec::CutValue::Param(0);
    r.loops.push(spec::LoopAnnotation {
        header: 1,
        invariant: spec::Predicate {
            function: parse("fn @inv(%n:bv8) -> bv1 { entry: %ok:bv1 = ule %n, 1:bv8\n ret %ok }")
                .expect("invariant"),
            args: vec![param],
        },
        extra: vec![],
        variant: Some(spec::Measure {
            function: parse("fn @rank(%n:bv8) -> bv8 { entry: ret %n }").expect("ranking function"),
            args: vec![param],
            signed: false,
        }),
        split: Some(spec::Split {
            value: param,
            cases: vec![0, 1],
        }),
    });
    r
}
fn machine(base: u64, word: u32) -> Request {
    let pc = 0x0800_0004;
    let image = [word.to_le_bytes(), 0xe3a0_0001_u32.to_le_bytes()].concat();
    let program = Program::lift(
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        base,
        &image,
        at(pc),
    )
    .expect("ARM window");
    let registers = (0..=20)
        .map(|r| {
            let width = if r < 16 { Width::B32 } else { Width::B1 };
            wire::RegisterDomain {
                reg: RegId(r),
                width,
                init: wire::RegisterInit::Fixed {
                    bytes: vec![0; wire::width_byte_len(width)],
                },
            }
        })
        .collect();
    let domain = Domain {
        registers,
        regions: vec![],
        gba: true,
        target: Some(Pc(0, pc + 4)),
        requires: None,
    };
    let model=parse(&format!("fn @mov() -> () {{ entry: write_reg[0,bv32] 1:bv32\nwrite_reg[15,bv32] {}:bv32\nindirect_jump 0:bv32, {}:bv32 }}",pc+4,pc+4)).expect("ARM model");
    Request::new(program, model, domain, ExactSmtUnsat).expect("ARM request")
}
#[test]
fn admitted_arguments_bind_replay_and_normal_projection() -> Result<(), Refusal> {
    use ir_core::ast::{Bits, Endian};
    use spec::{Byte, Contract, MemoryWord, Output, Source, WordInit};
    let src = "fn @bound(%x:bv8,%y:bv8,%z:bv16) -> (bv8,bv8,bv16) { entry: ret %x,%y,%z }";
    let root = request(0,src,ExactSatDrat);
    let run = |n| -> Result<_,Refusal> {
        let args = vec![Source::Constant(Bits::from_u64(Width::B8,n)), Source::Register(RegId(0)),
            Source::Memory(MemoryWord::absolute(16, Width::B16, Endian::Big).expect("valid word"))];
        let predicate = Predicate::check(std::sync::Arc::new(ir_core::verified::OwnedVerifiedFunction::verify(
            parse("fn @ok(%x:bv8) -> bv1 { entry: %y:bv1 = eq %x,3:bv8\n ret %y }")?).expect("predicate")),
            Box::new([ValueSource::Register { when: Moment::Entry, reg: RegId(0) }]), Moment::Exit,
            &[(RegId(0), Width::B8)].into(), &[])?;
        let c = Contract { registers: [(RegId(0),WordInit::Fixed(Bits::from_u64(Width::B8,3)))].into(),
            binary_args: args.clone(), spec_args: args, postcondition: Some(predicate),
            regions: vec![spec::Region::absolute(16, vec![Byte::fixed(1),Byte::fixed(2)], spec::RegionKind::Ram).expect("valid region")],
            outputs: (0..3).map(|i|(Output::Return(i),Output::Return(i))).collect(), ..Default::default() };
        let package = Package::new(&[Request::verification(root.program.clone(),parse(src)?,c,ExactSatDrat)?]);
        let plan = session(&package.0, |_| Ok(root.program.clone()))?;
        let relation = plan.postcondition(at(0)).expect("checked projection");
        assert_eq!(relation.evidence().method(),ExactSatDrat);
        assert_ne!(relation.evidence().root(),plan.roots()[0]);
        Ok((plan.originals(at(0))?,relation.statement().id()))
    };
    let (b, id) = run(7)?;
    let (other, other_id) = run(8)?;
    assert_ne!(b.subject(),other.subject());
    assert_ne!(id,other_id);
    let mut w = Witness { subject:b.subject(), initial: Default::default(), replies: Box::new([]) };
    let replayed = b.replay(w.clone(),None,Default::default())?;
    assert_eq!(replayed.observation().returned.iter().map(Bits::low_u64).collect::<Vec<_>>(),[7,3,258]);
    w.initial.params = Box::new([Bits::from_u64(Width::B8,8)]);
    assert!(b.replay(w,None,Default::default()).is_err());
    Ok(())
}

#[test]
fn executable_mapping_binds_offset_length_mode_and_exclusions() -> Result<(), String> {
    let file = [0xe3a0_0001u32.to_le_bytes(); 3].concat();
    let entry = at(0x0800_0004);
    let map = |start: usize,end: usize| Program::mapped(MachineKind::GbaAapcs, &arch_common::abi::AAPCS,
        &arch_gba::Gba, 0x0800_0000 + start as u64, (&file,0x0800_0000,&file[start..end]), entry, &[entry]);
    let full = map(0,12)?;
    for clipped in [map(0,8)?,map(4,12)?,full.clone().restrict_code([(entry,entry.pc+4)])?] {
        assert_eq!(full.original().function(),clipped.original().function());
        assert_ne!(full.origin(),clipped.origin());
    }
    Ok(())
}

#[test]
fn boundaries_follow_machine_token_rules() {
    use arch_common::{MachineTarget, call::ReturnStorage};
    let boundary = |target: MachineTarget| {
        let pc = target.pc(ContextId(0), 0x1000).expect("entry");
        target.return_boundary(pc).expect("machine boundary")
    };
    let interwork = boundary(MachineTarget::GBA);
    for (raw, expected) in [(0x1002, at(0x1000)), (0x1003, Pc(1, 0x1002).into())] {
        let token = interwork.capture(raw).expect("token");
        assert_eq!(interwork.decode(token).expect("return").address(), expected);
    }
    let stack = boundary(MachineTarget::X86_WIN64);
    assert!(matches!(stack.storage(), ReturnStorage::Stack { adjust: 8, .. }));
    assert!(stack.capture(1 << 48).is_err());
    let link = boundary(MachineTarget::MIPS_O32);
    let token = link.capture(0x1008).expect("aligned");
    assert_eq!(link.decode(token).expect("return").address(), at(0x1008));
    assert!(link.capture(0x1009).is_err());
}
#[test]
fn exact_methods_and_public_route() {
    let mut requests = graph();
    requests.push(induction());
    let p = Package::new(&requests);
    let plan = admit(&p.0, &requests).expect("admitted graph");
    assert_eq!(
        plan.methods().collect::<Vec<_>>(),
        [ExactExhaustive, ExactSmtUnsat, ExactSatDrat, ExactInductive]
    );
    let Admission::Closed(parent) = plan.receipt(at(12)).expect("DRAT root") else {
        panic!()
    };
    assert_eq!(
        parent.evidence().dependencies()[0].proof,
        plan.receipt(at(8)).expect("SMT child").root()
    );
    assert_eq!(
        parent.statement().subject().id(),
        plan.receipt(at(12))
            .expect("parent")
            .statement()
            .subject()
            .id()
    );
    assert_eq!(
        plan.original(at(4)).expect("original leaf").function(),
        parent.statement().claim().model.function()
    );
    assert_eq!(parent.statement().domain().conjuncts.len(), 1);
    assert!(matches!(
        parent.statement().claim().effects.writes,
        WriteEffect::MayWrite(_)
    ));
}
#[test]
fn permuting_roots_input_and_inventory_preserves_identity() {
    let mut rs = graph();
    rs.push(induction());
    let p = Package::new(&rs);
    let mut m = p.manifest();
    rs.reverse();
    let q = Package::new(&rs);
    assert_eq!(m, q.manifest());
    m.nodes.reverse();
    m.roots.reverse();
    p.replace(&m);
    assert_eq!(
        admit(&p.0, &rs).expect("permuted input").roots(),
        admit(&q.0, &rs).expect("permuted package").roots()
    );
}
#[test]
fn mutation_01_instruction_byte() {
    let p = Package::new(&[machine(0x0800_0004, 0xe3a0_0001)]);
    p.rejects(&[machine(0x0800_0004, 0xe3a0_0002)]);
}
#[test]
fn mutation_02_image_placement() {
    let p = Package::new(&[machine(0x0800_0004, 0xe3a0_0001)]);
    assert_eq!(
        admit(&p.0, &[machine(0x0800_0000, 0xe3a0_0001)]).expect_err("placement drift"),
        Refusal::MappingMismatch
    );
}
#[test]
fn mutation_03_context() {
    let mut r = plain(ExactSmtUnsat);
    let p = Package::new(std::slice::from_ref(&r));
    r.program = Program::supplied(
        Pc(1, 4).into(),
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        parse(RET).expect("parse return"),
    )
    .expect("alternate context");
    p.rejects(&[r]);
}
#[test]
fn mutation_04_abi() {
    let mut r = plain(ExactSmtUnsat);
    let p = Package::new(std::slice::from_ref(&r));
    for i in 0..5 {
        let mut abi = arch_common::abi::AAPCS;
        match i {
            0 => abi.call_stack_home += 8,
            1 => abi.call_return_stack_adjust += 8,
            2 => abi.fp_args = &[RegId(19)],
            3 => abi.callee_saved = &[],
            _ => {
                abi.entry_stack = Some(arch_common::StackCongruence {
                    modulus: 16,
                    residue: 8,
                })
            }
        }
        r.program = Program::supplied(
            at(4),
            MachineKind::GbaAapcs,
            &abi,
            parse(RET).expect("parse return"),
        )
        .expect("alternate ABI");
        assert_eq!(
            admit(&p.0, std::slice::from_ref(&r)).expect_err("ABI drift"),
            Refusal::AbiMismatch
        );
    }
}
#[test]
fn mutation_05_semantic_version() {
    let rs = [plain(ExactSmtUnsat)];
    let p = Package::new(&rs);
    let path = file(&p.0, "subjects", &p.manifest().nodes[0].subject, "json");
    let mut s: wire::SubjectRecord =
        wire::decode(&fs::read(&path).expect("read subject")).expect("decode subject");
    s.versions[2] += 1;
    fs::write(path, wire::encode(&s).expect("encode subject")).expect("mutate subject");
    p.rejects(&rs);
}
#[test]
fn mutation_06_immutable_mapping() {
    let mut r = plain(ExactSmtUnsat);
    r.domain.regions[0].kind = RegionKind::ReadOnly;
    let p = Package::new(std::slice::from_ref(&r));
    r.domain.regions[0].bytes.push((0, 0));
    p.rejects(&[r]);
}
#[test]
fn mutation_07_guard_strictness() {
    let mut r = induction();
    r.loops[0].invariant.function =
        parse("fn @inv(%n:bv8) -> bv1 { entry: %ok:bv1 = ult %n, 2:bv8\n ret %ok }")
            .expect("strict invariant");
    let p = Package::new(std::slice::from_ref(&r));
    r.loops[0].invariant.function =
        parse("fn @inv(%n:bv8) -> bv1 { entry: %ok:bv1 = ule %n, 2:bv8\n ret %ok }")
            .expect("weaker invariant");
    p.rejects(&[r]);
}
#[test]
fn mutation_08_domain_widening() {
    let mut r = plain(ExactExhaustive);
    let p = Package::new(std::slice::from_ref(&r));
    if let wire::RegisterInit::Range { hi, .. } = &mut r.domain.registers[0].init {
        hi[0] += 1;
    } else {
        panic!("expected ranged register");
    }
    p.rejects(&[r]);
}
#[test]
fn mutation_09_shrunk_write_bound() {
    let rs = [plain(ExactSmtUnsat)];
    let p = Package::new(&rs);
    p.claim(|c| {
        let WriteEffect::MayWrite(ByteFootprint::Bounded(spans)) = &mut c.effects.writes else {
            panic!()
        };
        spans[0] = ByteSpan::absolute(16, 1).expect("smaller bound");
    });
    p.rejects(&rs);
}
#[test]
fn mutation_10_replacement_child() {
    let mut rs = graph();
    let p = Package::new(&rs);
    rs[2] = request(
        4,
        "fn @child() -> () { entry: write_reg[0,bv8] 0:bv8\nret }",
        ExactExhaustive,
    );
    p.rejects(&rs);
}
#[test]
fn mutation_11_transitive_premise() {
    let mut rs = graph();
    rs[1].premises.push(Axiom::Entropy(EntropySource {
        id: SymbolId::new(1, 3),
        width: Width::B8,
        coupling: Coupling::SharedChannel(ChannelId(5)),
        status: EntropyStatus::SuccessAndValue,
    }));
    rs[2].premises.push(Axiom::Pure(PureSymbol {
        id: SymbolId::new(1, 2),
        arguments: Box::new([Width::B8]),
        results: Box::new([Width::B1]),
    }));
    let p = Package::new(&rs);
    let resolve = |entry| rs.iter().find(|r| r.program.entry() == entry)
        .map(|r| r.program.clone()).ok_or(Refusal::BodyMismatch);
    let proposed = proposals(&p.0, &rs[0].program, resolve).expect("reopen proposals");
    assert_eq!(proposed.iter().map(|r| r.premises.len()).sum::<usize>(), 2);
    let plan = session(&p.0, resolve).expect("reopen conditional graph");
    let Admission::Conditional(root) = plan.receipt(at(12)).expect("conditional root") else {
        panic!()
    };
    assert_eq!(root.evidence().premises().len(), 2);
    let calls = plan.calls(&rs[0].program, &spec::Contract::default()).expect("conditional bindings");
    assert_eq!(calls.premises(), root.evidence().premises());
    for declaration in plan.declarations() {
        let (_, key) = assume(declaration);
        assert!(root.evidence().premises().contains(&key));
    }
    p.change(|proof| proof.premises.clear());
    assert!(matches!(proposals(&p.0,&rs[0].program,resolve), Err(Refusal::UnavailableProof)));
    p.rejects(&rs);
}
#[test]
fn mutation_12_cycle_before_solver() {
    let mut rs = graph();
    let p = Package::new(&rs);
    for target in [4, 12] {
        rs[2] = caller(4, target, ExactExhaustive);
        assert_eq!(
            admit(&p.0, &rs).expect_err("cycle"),
            Refusal::CyclicDependency
        );
    }
}
#[test]
fn mutation_13_duplicate_root() {
    let rs = graph();
    let p = Package::new(&rs);
    let mut m = p.manifest();
    m.roots.push(m.roots[0]);
    p.replace(&m);
    p.rejects(&rs);
}
#[test]
fn mutation_14_perfect_unrelated_refutation() {
    let rs = [plain(ExactSatDrat)];
    let p = Package::new(&rs);
    let cnf = b"p cnf 7 2\n7 0\n-7 0\n";
    let proof = b"0\n";
    fs::write(file(&p.0, "artifacts", &digest(cnf), "cnf"), cnf).expect("replace CNF");
    fs::write(file(&p.0, "artifacts", &digest(proof), "drat"), proof).expect("replace DRAT");
    p.change(|r| {
        r.evidence = match r.evidence {
            EvidenceRecord::Exact(ExactRecord::ExactSatDrat {
                obligation,
                encoding_version,
                ..
            }) => EvidenceRecord::Exact(ExactRecord::ExactSatDrat {
                obligation,
                encoding_version,
                cnf: digest(cnf),
                drat: digest(proof),
            }),
            EvidenceRecord::Exact(_)
            | EvidenceRecord::DeclaredPremise(_)
            | EvidenceRecord::EmpiricalSample(_) => panic!("expected a DRAT record"),
        }
    });
    p.rejects(&rs);
}
#[test]
fn mutation_15_missing_steps_formula_and_obligation() {
    let rs = [plain(ExactSatDrat)];
    for ext in ["drat", "cnf", "obligation"] {
        let p = Package::new(&rs);
        p.change(|r| {
            let EvidenceRecord::Exact(ExactRecord::ExactSatDrat { cnf, drat, .. }) =
                &mut r.evidence
            else {
                panic!()
            };
            if ext == "obligation" {
                r.obligations.pop();
            } else {
                let key = if ext == "drat" { drat } else { cnf };
                *key = digest(b"");
                fs::write(file(&p.0, "artifacts", key, ext), b"").expect("truncate payload");
            }
        });
        p.rejects(&rs);
    }
}
#[test]
fn mutation_16_stored_smt_success() {
    let rs = [plain(ExactSmtUnsat)];
    let p = Package::new(&rs);
    p.change(|r| {
        let EvidenceRecord::Exact(ExactRecord::ExactSmtUnsat {
            solver_revision, ..
        }) = &mut r.evidence
        else {
            panic!()
        };
        *solver_revision = "unsat".into();
    });
    p.rejects(&rs);
    let bad = request(
        4,
        "fn @bad() -> () { entry: write_reg[0,bv8] 0:bv8\nret }",
        ExactSmtUnsat,
    );
    assert!(publish(&p.0, &[bad]).is_err());
    p.rejects(&rs);
}
#[test]
fn mutation_17_exhaustion_and_overflow() {
    let rs = [plain(ExactExhaustive)];
    for n in [4, 9] {
        let p = Package::new(&rs);
        p.change(|r| {
            let EvidenceRecord::Exact(ExactRecord::ExactExhaustive { cases, .. }) = &mut r.evidence
            else {
                panic!()
            };
            assert_eq!(*cases, 8);
            *cases = n;
        });
        p.rejects(&rs);
    }
    let p = Package::new(&rs);
    let mut huge = plain(ExactExhaustive);
    huge.domain.registers = vec![wire::RegisterDomain {
        reg: RegId(0),
        width: Width::B64,
        init: wire::RegisterInit::Full,
    }];
    assert!(matches!(publish(&p.0, &[huge]), Err(Refusal::Budget(_))));
}
#[test]
fn mutation_18_inductive_inventory() {
    let rs = [induction()];
    for missing in [
        ObligationKind::Initiation,
        ObligationKind::SplitRange,
        ObligationKind::UncutCycle,
        ObligationKind::Termination,
    ] {
        let p = Package::new(&rs);
        p.change(|r| r.obligations.retain(|o| o.kind != missing));
        p.rejects(&rs);
    }
}
#[test]
fn mutation_19_partial_total() {
    for partial in [true, false] {
        let mut r = induction();
        if partial {
            r.loops[0].variant = None;
        }
        let p = Package::new(std::slice::from_ref(&r));
        p.claim(|c| {
            assert_eq!(c.exits.total, !partial);
            c.exits.total = partial;
        });
        p.rejects(&[r]);
    }
}
#[test]
fn mutation_20_empirical_substitution() {
    let rs = [plain(ExactExhaustive)];
    let p = Package::new(&rs);
    p.change(|r| {
        r.evidence = EvidenceRecord::EmpiricalSample(wire::SampleRecord {
            seed: 1,
            cases: 8,
            corpus: [0; 32],
        })
    });
    p.rejects(&rs);
}
#[test]
fn mutation_21_untrusted_io() {
    let rs = [plain(ExactSmtUnsat)];
    let p = Package::new(&rs);
    let path = p.0.join("manifest.json");
    let data = fs::read_to_string(&path).expect("read manifest");
    for prefix in [
        "\"extra\":true,",
        "\"path\":\"../x\",",
        "\"path\":\"/x\",",
    ] {
        fs::write(&path, format!("{{{prefix}{}", &data[1..])).expect("inject field");
        p.rejects(&rs);
    }
    // Single format key set to legacy Receipt v4 or v3 must be rejected outright.
    let v4_manifest = data.replace("\"custom-ir-receipts-v5\"", "\"custom-ir-receipts-v4\"");
    assert_ne!(v4_manifest, data, "manifest must contain v5 format tag");
    fs::write(&path, v4_manifest).expect("write legacy v4 manifest");
    p.rejects(&rs);
    let v3_manifest = data.replace("\"custom-ir-receipts-v5\"", "\"custom-ir-receipts-v3\"");
    assert_ne!(v3_manifest, data, "manifest must contain v5 format tag");
    fs::write(&path, v3_manifest).expect("write legacy v3 manifest");
    p.rejects(&rs);
    fs::write(&path, "{").expect("partial manifest");
    p.rejects(&rs);
    fs::File::create(&path)
        .expect("fresh manifest")
        .set_len(wire::MAX_RECORD as u64 + 1)
        .expect("oversized manifest");
    p.rejects(&rs);
    fs::write(&path, data).expect("restore manifest");
    let lock = fs::File::open(p.0.join(".receipt.lock")).expect("open lock");
    lock.lock().expect("exclusive lock");
    p.rejects(&rs);
    drop(lock);
    #[cfg(unix)]
    {
        let dst = p.0.join("other");
        fs::rename(&path, &dst).expect("move manifest");
        std::os::unix::fs::symlink(dst, path).expect("redirect manifest");
        p.rejects(&rs);
    }
}
#[test]
fn mutation_22_replay_budget() {
    let mut r = plain(ExactExhaustive);
    let p = Package::new(std::slice::from_ref(&r));
    r.program = Program::supplied(
        at(4),
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        parse("fn @loop() -> () {entry: jump again\nagain: jump again}").expect("loop body"),
    )
    .expect("verified loop");
    assert!(publish(&p.0, &[r]).is_err());
    assert!(!p.0.join("manifest.json").exists());
}
