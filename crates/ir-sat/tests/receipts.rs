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
        &arch_gba::AAPCS,
        parse(src).expect("parse body"),
    )
    .expect("verify original");
    let d = Domain {
        registers: vec![(RegId(0), Width::B8, 0, 3)],
        regions: vec![Region {
            base: 16,
            kind: RegionKind::Ram,
            bytes: vec![(0, 1), (3, 0)],
        }],
        gba: false,
        target: None,
    };
    Request::new(program, parse(RET).expect("parse return"), d, method).expect("valid request")
}
#[test]
fn oversized_register_is_refused_before_guard_construction() {
    let mut r = request(4, RET, ExactSmtUnsat);
    r.domain.registers[0].1 = Width::new(128).expect("valid IR width");
    assert_eq!(Request::new(r.program.clone(), parse(RET).expect("model"), r.domain.clone(), r.method).err(),
        Some(Refusal::UnsupportedObservation));
    let dir = std::env::temp_dir().join(format!("oversized-register-{}",std::process::id()));
    fs::create_dir(&dir).expect("fresh output");
    let package = Package(dir);
    assert_eq!(publish(&package.0,&[r]).err(),Some(Refusal::UnsupportedObservation));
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
    let root = Program::supplied(at(0),MachineKind::GbaAapcs,&arch_gba::AAPCS,parse("fn @root() -> bv8 {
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
        &arch_gba::AAPCS,
        &arch_gba::Gba,
        base,
        &image,
        at(pc),
    )
    .expect("ARM window");
    let registers = (0..=20)
        .map(|r| (RegId(r), if r < 16 { Width::B32 } else { Width::B1 }, 0, 0))
        .collect();
    let domain = Domain {
        registers,
        regions: vec![],
        gba: true,
        target: Some(Pc(0, pc + 4)),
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
            Source::Memory(MemoryWord { address: 16, width: Width::B16, endian: Endian::Big })];
        let predicate = Predicate::check(std::sync::Arc::new(ir_core::verified::OwnedVerifiedFunction::verify(
            parse("fn @ok(%x:bv8) -> bv1 { entry: %y:bv1 = eq %x,3:bv8\n ret %y }")?).expect("predicate")),
            Box::new([ValueSource::Register { when: Moment::Entry, reg: RegId(0) }]), Moment::Exit,
            &[(RegId(0), Width::B8)].into(), &[])?;
        let c = Contract { registers: [(RegId(0),WordInit::Fixed(Bits::from_u64(Width::B8,3)))].into(),
            binary_args: args.clone(), spec_args: args, postcondition: Some(predicate),
            regions: vec![spec::Region { base: 16, bytes: vec![Byte::fixed(1),Byte::fixed(2)],kind: spec::RegionKind::Ram }],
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
    let map = |start: usize,end: usize| Program::mapped(MachineKind::GbaAapcs, &arch_gba::AAPCS,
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
    use arch_common::{CodePointerKind, ReturnAddress, call::ReturnBoundary};
    use ir_core::ast::Endian;
    let mut abi = arch_gba::AAPCS;
    let interwork = ReturnBoundary::from_abi(&abi, at(0x1000)).expect("interworking return");
    assert_eq!(interwork.decode(0x1002), Some(at(0x1000)));
    assert_eq!(interwork.decode(0x1003), Some(Pc(1, 0x1002).into()));
    abi.code_pointer = CodePointerKind::X86Long;
    abi.return_address = ReturnAddress::Stack {
        context: ContextId(0),
        endian: Endian::Little,
    };
    abi.pointer_width = Width::B64;
    abi.call_return_stack_adjust = 8;
    let stack = ReturnBoundary::from_abi(&abi, at(0x1000)).expect("stack return");
    assert!(matches!(stack, ReturnBoundary::StackSlot { adjust: 8, .. }));
    assert!(stack.decode(1 << 48).is_none());
    abi.call_return_stack_adjust = 0;
    assert!(ReturnBoundary::from_abi(&abi, at(0x1000)).is_err());
    abi.code_pointer = CodePointerKind::MipsO32;
    abi.return_address = ReturnAddress::Link {
        reg: RegId(31),
        contexts: &[ContextId(0)],
    };
    let link = ReturnBoundary::from_abi(&abi, at(0x1008)).expect("O32 link");
    assert_eq!(link.decode(0x1008), Some(at(0x1008)));
    assert!(link.decode(0x1009).is_none());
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
        &arch_gba::AAPCS,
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
        let mut abi = arch_gba::AAPCS;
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
    r.domain.registers[0].3 += 1;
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
    huge.domain.registers = vec![(RegId(0), Width::B64, 0, u64::MAX)];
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
        "\"format\":\"custom-ir-receipts-v3\",",
        "\"path\":\"../x\",",
        "\"path\":\"/x\",",
    ] {
        fs::write(&path, format!("{{{prefix}{}", &data[1..])).expect("inject field");
        p.rejects(&rs);
    }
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
        &arch_gba::AAPCS,
        parse("fn @loop() -> () {entry: jump again\nagain: jump again}").expect("loop body"),
    )
    .expect("verified loop");
    assert!(publish(&p.0, &[r]).is_err());
    assert!(!p.0.join("manifest.json").exists());
}
