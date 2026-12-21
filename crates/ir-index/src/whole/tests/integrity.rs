//! Substitutions invisible to the former size + direct-call check.
use super::*;
use ir_analysis::{CanonicalBody, discover::{Tails, discover_scoped}};
use ir_core::{MemoryContract, observation::{HostBus, ObservationContract}, provenance::{ExitRole, MachineOrigin, SiteOrigin}};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Change {
    Opcode, Immediate, Bytes, Role, Dispatch, Phase, Window, Omitted, Declaration,
    Folded, Observation, Layout, Peer, Static, BodyStatic, OriginOnly, EntryPc, EntryContext, Ssa,
}
use Change::*;
const CHANGES: &[Change] = &[Opcode, Immediate, Bytes, Role, Dispatch, Phase, Window,
    Omitted, Declaration, Folded, Observation, Layout, Peer, Static, BodyStatic, OriginOnly, EntryPc, EntryContext, Ssa];
const DATA: &[(u64, &[u8])] = &[(0x8000, &CALLER.pc.to_le_bytes())];

fn fixture(change: Change, changed: bool) -> Result<Discovery, String> {
    let is = |c| changed && change == c;
    let op = if is(Opcode) { "sub" } else { "add" };
    let immediate = if is(Immediate) { 8 } else { 7 };
    // Folded-write tracking is active only on computed transfers. The
    // immutable word specializes both the store and the same direct backedge.
    let transfer = if change == Folded {
        "%target: bv32 = trunc[bv32] %v\n call 0:bv32, %target, next"
    } else { "call 0:bv32, 8192:bv32, next" };
    let f = parse(&format!("fn @root() -> () {{
        entry:
            %x: bv32 = read_reg[0, bv32]
            %y: bv32 = {op} %x, {immediate}:bv32
            write_reg[0, bv32] %y
            %v: bv64 = read_mem[bv64, le, align=8] 0x8000:bv32
            write_mem[bv64, le, align=8] 0x9000:bv32, %v
            {transfer}
        next: ret }}"))?;
    let mut source = Provenance::new();
    let site = Site::Term(BlockId(0));
    if !is(Omitted) {
        source.insert(site, Arc::from([SourceInst { address: GETTER, bytes: Box::new([u8::from(is(Bytes))]) }]));
    }
    if change == OriginOnly {
        if changed { return Discovery::declared(GETTER, f); }
        let mut found = Discovery::default();
        found.insert_standalone(GETTER, f, Provenance::new())?;
        return Ok(found);
    }
    if matches!(change, Window | Declaration | Folded | BodyStatic) {
        let numeric_readonly = if is(BodyStatic) { Some(&[][..]) } else { is(Folded).then_some(DATA) };
        let tails = Tails { numeric_readonly, ..Tails::REFUSED };
        let mut found = discover_scoped(&[GETTER], &AAPCS, DATA, Limits { max_functions: 1, ..Default::default() },
            |_, at| Ok((at == GETTER).then(|| Lifted::new(f.clone(), source.clone(), if is(Window) { 8 } else { 4 }))),
            None, tails)?;
        let body = &found.bodies[&GETTER];
        if is(Declaration) { return Discovery::declared(GETTER, body.function().clone()); }
        if change == Folded { assert_eq!(!body.folded_writes().is_empty(), changed); }
        if change == BodyStatic {
            assert_eq!(body.static_only_reads(), changed);
            found.graph.static_only_reads = false; // isolate the body's own read authority
        }
        return Ok(found);
    }
    let role = if change == Dispatch { ExitRole::Dispatch(BlockId(u32::from(changed))) }
        else if is(Role) { ExitRole::Fallthrough }
        else { ExitRole::Taken };
    source.set_term_origin(BlockId(0), SiteOrigin::Original(MachineOrigin {
        window_address: GETTER, original_local_site: site, phase: u32::from(is(Phase)),
    }), Some(role));
    let contract = if change == Layout {
        use ir_core::{ast::Width, observation::{Addressing, ExecutionPolicy, IoPolicy, ReadPolicy, ReplayLayout}};
        let layout = ReplayLayout::new([], [if changed { Width::B32 } else { Width::B64 }]).expect("layout");
        let policy = ExecutionPolicy::new(MemoryContract::Normal, ReadPolicy::Total, Addressing::Flat,
            IoPolicy::Ordinary, HostBus::GenericBus);
        ObservationContract::replay(policy, layout).expect("contract")
    } else if is(Observation) {
        ObservationContract::observing_terminators(MemoryContract::Normal, HostBus::GenericBus)
    } else { ir_passes::CANONICAL.clone() };
    let verified = ir_passes::VerifiedBody::new(f, source, &contract)?;
    let mut at = GETTER;
    if is(EntryPc) { at.pc += 4; }
    if is(EntryContext) { at.context.0 += 1; }
    let mut body = CanonicalBody::standalone(at, verified);
    if is(Ssa) {
        let map = ir_analysis::CanonicalMap::new(&body, []).map_err(|e| e.to_string())?;
        let (function, source) = body.into_parts();
        body = CanonicalBody::with_canonical_map(at, function, source, map).map_err(|e| e.to_string())?;
    }
    let mut found = Discovery::default();
    found.bodies.insert(GETTER, Arc::new(body));
    if change == Peer {
        let n = u8::from(changed);
        found.insert_standalone(BIG, parse(&format!("fn @peer() -> () {{ entry: write_reg[0, bv32] {n}:bv32\n ret }}"))?, Provenance::new())?;
    }
    found.graph.static_only_reads = is(Static);
    Ok(found)
}

#[test]
fn exact_identity_on_planner_scc_spool_and_publication_paths() -> Result<(), String> {
    for &change in CHANGES {
        let old = fixture(change, false)?;
        let new = fixture(change, true)?;
        let (a, b) = (&old.bodies[&GETTER], &new.bodies[&GETTER]);
        assert!(catalog::Footprint::of(a.function()) == catalog::Footprint::of(b.function()), "{change:?}");
        assert!(catalog::direct_calls(a.function()).eq(catalog::direct_calls(b.function())), "{change:?}");
        // Compare the actual digest, not BodyId's redundant address field.
        assert_eq!(a.id().digest() == b.id().digest(), matches!(change, Peer | Static), "{change:?}");
        if matches!(change, Folded | OriginOnly | BodyStatic | EntryPc | EntryContext | Ssa | Layout) {
            assert_eq!(a.function(), b.function());
            assert_eq!(a.provenance(), b.provenance());
            assert_eq!(a.admitted_windows(), b.admitted_windows());
            if change != Folded { assert_eq!(a.folded_writes(), b.folded_writes()); }
            if change != OriginOnly { assert_eq!(a.origin(), b.origin()); }
            if change != Layout { assert_eq!(a.observation(), b.observation()); }
            if change != BodyStatic { assert_eq!(a.static_only_reads(), b.static_only_reads()); }
        }
        let mut store = BodyStore::admit(GETTER, &old)?;
        let mut changed = |_| fixture(change, true);
        let mut miss = cache::Cache::new(CacheLimits::DISABLED);
        let error = store.plan(GETTER, &mut miss, &mut changed).optional().expect_err("planning mismatch");
        assert_eq!(store.take(GETTER, &Mutex::new(miss), &mut changed).optional().err(), Some(error));
        let mut joined = JoinedEntry::fixture(GETTER, "catalog-label".into());
        joined.body = Some(store);
        assert_eq!(publication::reload_function(&joined, GETTER, &mut changed).err(), Some(error));
        assert!(publication::reload_function(&joined, GETTER, &mut |_| fixture(change, false))?.is_some());
        for memory_bytes in [0, 16384] {
            let mut cache = cache::Cache::new(CacheLimits { memory_bytes, spool_bytes: 16384 });
            let mut store = BodyStore::admit(GETTER, &old)?;
            let limit = cache.ahead_limit();
            if a.id() != b.id() {
                assert!(store.encode(b, limit).is_err(), "{change:?} stamped ahead");
                assert!(store.keep(&mut cache, b, None).is_err(), "{change:?} stamped in order");
                assert!(!store.cached());
            }
            // Inject an already encoded substitution *below* admission. With
            // different IR/bytes, retain the original binding to test rehashing.
            let encoded = if a.function() != b.function() || a.provenance() != b.provenance() {
                cache::Encoded::new(b, *store.binding(), limit)
            } else if b.address() != GETTER {
                BodyStore::admit(b.address(), &Discovery::single(b.clone()))?.encode(b, limit)?
            } else {
                BodyStore::admit(GETTER, &new)?.encode(b, limit)?
            };
            store.keep(&mut cache, a, Some(encoded))?;
            let mut retry = |_| panic!("{change:?}: integrity failure retried as a miss");
            assert_eq!(store.plan(GETTER, &mut cache, &mut retry).optional().err(), Some(error), "{change:?}");
            let cache = Mutex::new(cache);
            assert_eq!(store.ahead(GETTER, &cache, &mut Vec::new()).err(), Some(error));
            assert_eq!(store.take(GETTER, &cache, &mut retry).optional().err(), Some(error));
        }
    }
    Ok(())
}

#[test]
fn conditional_copy_publication_rejects_a_changed_setter_after_cached_scc_analysis() -> Result<(), String> {
    let entries = BTreeMap::from([(CALLER, "caller".into()), (GETTER, "setter".into())]);
    // The catalog and SCC use cached canonical bodies. Only filter_copies
    // needs to rediscover the setter: a static parameter feeds a guarded copy.
    for substitute in [false, true] {
        let mut reads = 0;
        let result = build_with_options(&entries, &arch_common::abi::WIN64, DATA, Limits::default(),
            BuildOptions::default(), |entry| {
                let function = if entry == CALLER {
                    parse("fn @caller() -> () { entry:
                        write_reg[2, bv64] 0x8000:bv64
                        write_reg[1, bv64] 7:bv64
                        call 0:bv32, 4096:bv64, out
                        out: ret }")?
                } else {
                    assert_eq!(entry, GETTER);
                    reads += 1;
                    let mode = if reads == 2 && substitute { 8 } else { 7 };
                    parse(&format!("fn @setter() -> () {{ entry:
                        %p: bv64 = read_reg[2, bv64]
                        %mode: bv64 = read_reg[1, bv64]
                        %skip: bv1 = eq %mode, {mode}:bv64
                        br_if %skip, done, copy
                        copy:
                        %v: bv64 = read_mem[bv64, le, align=8] %p
                        write_mem[bv64, le, align=8] 0x4000:bv64, %v
                        jump done
                        done: ret }}"))?
                };
                let mut source = Provenance::new();
                for (i, block) in function.blocks.iter().enumerate() {
                    let id = BlockId(i as u32);
                    for site in (0..block.insts.len()).map(|j| Site::Inst(id, j)).chain([Site::Term(id)]) {
                        source.insert(site, Arc::from([SourceInst { address: entry, bytes: Box::new([0]) }]));
                    }
                }
                let mut found = Discovery::default();
                found.insert_standalone(entry, function, source)?;
                Ok(found)
            });
        assert_eq!(reads, 2, "one admission and one publication load");
        if substitute {
            assert!(result.is_err_and(|e| e.contains("body integrity error")));
        } else {
            let (rows, profile) = result?;
            assert_eq!(profile.canonical_cache.memory_hits, 2);
            assert!(rows.iter().all(|row| row.failure().is_none()));
        }
    }
    Ok(())
}

#[test]
fn failed_planner_read_cannot_hide_a_changed_rediscovery() {
    for jobs in [1, 4] {
        let mut reads = 0;
        let result = build_jobs(1, jobs, |entry| {
            let mut found = root(entry)?;
            if entry == CALLER {
                reads += 1;
                if reads == 2 { found.graph.static_only_reads = true; }
            }
            Ok(found)
        });
        assert!(result.is_err_and(|e| e.contains("body integrity error")));
        assert_eq!(reads, 2);
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PhaseOfBuild { ParameterSeeds, Joint, Singleton }

#[test]
fn verified_mismatch_is_sticky_even_if_the_next_read_would_recover() -> Result<(), String> {
    // The dependent SCC raises the scheduler's worker limit to two but
    // cannot run until the cycle finishes, leaving a permit for singleton work.
    let entries = BTreeMap::from([(GETTER, "root".into()), (CALLER, "backedge".into()), (BIG, "parent".into())]);
    for &change in CHANGES {
        for jobs in [1, 4] {
            for phase in [PhaseOfBuild::ParameterSeeds, PhaseOfBuild::Joint, PhaseOfBuild::Singleton] {
                let mut admitted = BTreeSet::new();
                let mut interrupted = false;
                let mut mutated = false;
                let mut retried = false;
                let options = BuildOptions { jobs, cache: CacheLimits::DISABLED, ..Default::default() };
                let seed = |_: Address| true;
                let seeding = phase == PhaseOfBuild::ParameterSeeds;
                let result = build_products(&entries, &AAPCS, if seeding { DATA } else { &[] }, Limits::default(), options,
                    seeding.then_some(&seed as &dyn Fn(Address) -> bool), |entry| {
                        let reload = !admitted.insert(entry);
                        if entry == BIG {
                            assert!(!reload, "the dependent SCC cannot run after an integrity failure");
                            let mut found = Discovery::default();
                            found.insert_standalone(BIG, parse("fn @parent() -> () {
                                entry: call 0:bv32, 4096:bv32, next
                                next: ret }")?, Provenance::new())?;
                            return Ok(found);
                        }
                        if reload && phase == PhaseOfBuild::Singleton && !interrupted {
                            interrupted = true;
                            return Err("force joint reload to split".into());
                        }
                        if entry == GETTER {
                            retried |= mutated;
                            let substitute = reload && !mutated;
                            mutated |= substitute;
                            return fixture(change, substitute);
                        }
                        root(entry)
                    });
                let error = result.err().ok_or_else(|| format!("accepted {change:?} at {phase:?}, jobs={jobs}"))?;
                assert!(error.contains("body integrity error"), "{change:?} at {phase:?}: {error}");
                assert!(mutated && !retried, "{change:?} at {phase:?}, jobs={jobs}");
                assert_eq!(interrupted, phase == PhaseOfBuild::Singleton);
            }
        }
    }
    Ok(())
}

#[test]
fn body_id_excludes_function_name() -> Result<(), String> {
    let a = CanonicalBody::new(GETTER, parse("fn @alpha(%x: bv32) -> bv32 { entry: ret %x }")?, Provenance::new()).map_err(|e| e.to_string())?;
    let b = CanonicalBody::new(GETTER, parse("fn @beta(%x: bv32) -> bv32 { entry: ret %x }")?, Provenance::new()).map_err(|e| e.to_string())?;
    assert_eq!(a.id(), b.id());
    Ok(())
}

#[test]
fn scc_record_and_query_digest_perturb_on_every_field() -> Result<(), String> {
    use super::super::reuse::{InputDigests, SccRecord};
    let base_inputs = InputDigests {
        body: [1; 32],
        contract: [2; 32],
        declaration: [3; 32],
        callee: [4; 32],
        specialization: [5; 32],
        evidence: [6; 32],
    };
    let base_digest = base_inputs.digest();
    for field in 0..6 {
        let mut mutated = base_inputs.clone();
        match field {
            0 => mutated.body[0] ^= 1,
            1 => mutated.contract[0] ^= 1,
            2 => mutated.declaration[0] ^= 1,
            3 => mutated.callee[0] ^= 1,
            4 => mutated.specialization[0] ^= 1,
            _ => mutated.evidence[0] ^= 1,
        }
        assert_ne!(mutated.digest(), base_digest, "InputDigests field {field} did not perturb digest");
    }

    let base_rec = SccRecord {
        digest: base_digest,
        inputs: base_inputs,
        members: Vec::new(),
        uses: BTreeMap::new(),
        passed: Vec::new(),
        summary_digest: [0; 32],
        variant_nodes: 0,
        trampoline_lookups: 0,
    };
    let base_summary = base_rec.summary_digest();
    let mut rec = base_rec.clone();
    rec.digest[0] ^= 1;
    assert_ne!(rec.summary_digest(), base_summary, "SccRecord.digest");
    let mut rec = base_rec.clone();
    rec.variant_nodes = 1;
    assert_ne!(rec.summary_digest(), base_summary, "SccRecord.variant_nodes");
    let mut rec = base_rec.clone();
    rec.trampoline_lookups = 1;
    assert_ne!(rec.summary_digest(), base_summary, "SccRecord.trampoline_lookups");
    let mut rec = base_rec.clone();
    rec.uses.insert(GETTER, Default::default());
    assert_ne!(rec.summary_digest(), base_summary, "SccRecord.uses");
    let mut rec = base_rec.clone();
    rec.passed.push(super::super::reuse::Passed {
        caller: GETTER,
        block: BlockId(0),
        callee: CALLER,
        register: 0,
        value: None,
        place: None,
    });
    assert_ne!(rec.summary_digest(), base_summary, "SccRecord.passed");
    let mut rec = base_rec;
    let member_row = crate::PublishedSummary::fixture().component().clone();
    rec.members.push(super::super::reuse::MemberRecord {
        row: member_row,
        returning_saved: 0,
        edges: Vec::new(),
        code: None,
        export: None,
    });
    assert_ne!(rec.summary_digest(), base_summary, "SccRecord.members");

    // Index::query_digest single-field perturbation matrix.
    let mut row = crate::PublishedSummary::fixture();
    row.edit_identity().entry = crate::Pc(0, 0x1000);
    row.edit_identity().name = "worker".into();
    let base_index = crate::Index {
        header: crate::Header {
            semantic_contract: crate::SemanticContract {
                sha1: "0".repeat(40),
                isa: "gba".into(),
                abi: "aapcs".into(),
                ..Default::default()
            },
            ..Default::default()
        },
        functions: vec![row],
        ..Default::default()
    };
    let base_q = base_index.query_digest(1)?;
    let mut changed = base_index.clone();
    changed.header.semantic_contract.sha1 = "1".repeat(40);
    assert_ne!(changed.query_digest(1)?, base_q, "header.semantic_contract.sha1");
    let mut changed = base_index.clone();
    changed.header.contracts.push("contract".into());
    assert_ne!(changed.query_digest(1)?, base_q, "header.contracts");
    let mut changed = base_index.clone();
    changed.annotations.functions.push(ir_analysis::project::FunctionAnnotation {
        address: crate::Pc(0, 0x1000),
        name: "renamed".into(),
    });
    assert_ne!(changed.query_digest(1)?, base_q, "annotations.functions");
    let mut changed = base_index.clone();
    changed.objects.push(crate::ObjectName {
        base: 0x2000,
        size: 4,
        name: "obj".into(),
        provenance: None,
    });
    assert_ne!(changed.query_digest(1)?, base_q, "objects");
    let mut changed = base_index.clone();
    changed.function_aliases.push(("alias".into(), crate::Pc(0, 0x1000)));
    assert_ne!(changed.query_digest(1)?, base_q, "function_aliases");
    let mut changed = base_index.clone();
    changed.functions[0].edit_identity().blocks += 1;
    assert_ne!(changed.query_digest(1)?, base_q, "row proof digest");
    let mut changed = base_index.clone();
    changed.linked_dispatch.push(crate::DispatchTable {
        base: 0x5000,
        bits: 32,
        big_endian: false,
        targets: vec![crate::Pc(0, 0x1000)],
    });
    assert_ne!(changed.query_digest(1)?, base_q, "slots / linked_dispatch");
    let mut changed = base_index;
    changed.exports = Some(crate::ExportTable {
        image: (0x1000, 0x2000),
        summaries_included: false,
        symbols: vec![],
        tables: vec![],
    });
    assert_ne!(changed.query_digest(1)?, base_q, "exports");
    Ok(())
}
