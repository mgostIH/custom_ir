use super::*;
use crate::{GlobalFootprint, GlobalRegion, GlobalSpan};
use ir_analysis::memory::Preservation;

#[test]
fn confined_publications_preserve_only_disjoint_words() -> Result<(), String> {
    use flow::fresh::{analyze, Environment, Source};
    let abi = &arch_x86::WIN64;
    let function = |text: &str| parse(&format!("fn @local() -> () {{ entry: {text} }}"));
    let program = "write_reg[1, bv64] 32:bv64
        call 0:bv32, 1:bv64, allocated
      allocated:
        %p: bv64 = read_reg[0, bv64]
        write_mem[bv64, le, align=1] %p, 0x4000:bv64
        %secondary: bv64 = add %p, 24:bv64
        write_mem[bv64, le, align=1] %secondary, 0x4100:bv64
        write_reg[1, bv64] %p
        call 0:bv32, 2:bv64, registered
      registered:
        write_reg[0, bv64] 0:bv64
        write_reg[1, bv64] 0:bv64
        call 0:bv32, 3:bv64, done
      done:
        %v: bv64 = read_mem[bv64, le, align=1] %secondary
        ret";
    let caller = local_abi(at(10), program, abi)?.flow.expect("caller");
    let addr = GlobalSpan::ExactRange { start: 0x5000, end: 0x5008 };
    let pool = GlobalFootprint { reads: vec![addr], writes: vec![] };
    let drain = GlobalFootprint { reads: vec![addr], writes: vec![addr] };
    let disjoint = GlobalFootprint { reads: vec![GlobalSpan::ExactRange { start: 0x5100, end: 0x5108 }], writes: vec![] };
    let checked = Some(Preservation::CheckedElementUses);
    for (count, fp, action, expected) in [
        (1, &disjoint, "ret", Some(Preservation::DisjointGlobals)),
        (4, &pool, "%x: bv64 = add %q, 8:bv64\nwrite_mem[bv32, le, align=1] %x, 1:bv32\nret", checked),
        (1, &pool, "write_mem[bv64, le, align=1] %q, 0:bv64\nret", checked),
        (1, &pool, "%x: bv64 = add %q, 25:bv64\nwrite_mem[bv8, le, align=1] %x, 1:bv8\nret", None),
        (1, &pool, "write_reg[1, bv64] %q\ncall 0:bv32, 4:bv64, done\ndone: ret", None),
        (1, &drain, "write_mem[bv64, le, align=1] 0x5000:bv64, 0:bv64\nret", None),
        (1, &GlobalFootprint::unknown(), "ret", None),
        (5, &disjoint, "ret", None),
    ] {
        let mut register = String::from("%p: bv64 = read_reg[1, bv64]\n");
        for n in 0..count {
            register.push_str(&format!("write_mem[bv64, le, align=1] {}:bv64, %p\n", 0x5000 + 8*n));
        }
        register.push_str("ret");
        let registrar = local_abi(at(2), &register, abi)?.flow.expect("registrar");
        let cell = if fp == &disjoint { 0x5100 } else { 0x5000 };
        let use_cell = format!("%q: bv64 = read_mem[bv64, le, align=1] {cell}:bv64\n{action}");
        let helper = local_abi(at(3), &use_cell, abi)?.flow.expect("helper");
        let source = ir_analysis::project::Allocation::Allocate { bytes: 1, count: None, result: 0,
            nullable: false, zeroed: false, exclusive: true };
        let result = analyze(at(10), &function(program)?, &caller, abi, FrameContract::AbiPrivateLocals,
            &Environment { regions: &[GlobalRegion { start: 0x5000, end: 0x6000 }], globals: &|a| (a == at(3)).then_some((fp, false)) },
            |a| (a == at(1)).then_some(Source::Declared(source)), |_, _| false, |a| {
                if a == at(2) { Some((&registrar, function(&register).ok()?)) }
                else if a == at(3) && fp != &disjoint { Some((&helper, function(&use_cell).ok()?)) } else { None }
            });
        let read = result.reads.values().next();
        assert_eq!(read.is_some(), expected.is_some(), "{count} {fp:?} {action}");
        if let Some(obj) = read {
            let cert = obj.origin.fresh_except_escaped_to.as_ref().expect("publication");
            assert_eq!(cert.publications.len(), count);
            assert_eq!(cert.publications[0].writer, at(2).into());
            assert_eq!(Some(cert.calls[0].basis), expected);
            assert!(cert.slots_preserved.contains(&24));
            assert_eq!((obj.stamps[0].0.offset, obj.stamps[0].0.table), (24, 0x4100));
        }
    }
    Ok(())
}

#[test]
fn paired_argument_requires_both_lanes_and_the_forwarded_data() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    for (lane, data, expected) in [
        ("%t: bv64 = read_reg[2, bv64]", "%p", Some(crate::PairSource::Registers { data: 1, table: 2 })),
        ("%v: bv64 = read_reg[2, bv64]\n%sp: bv64 = read_reg[4, bv64]\n%cell: bv64 = sub %sp, 16:bv64\nwrite_mem[bv64, le, align=1] %cell, %v\n%t: bv64 = read_mem[bv64, le, align=1] %cell", "%p", Some(crate::PairSource::Registers { data: 1, table: 2 })),
        ("%d: bv64 = read_mem[bv64, le, align=1] %p\n%next: bv64 = add %p, 8:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %next", "%d", Some(crate::PairSource::Fields { data: 0, table: 8 })),
        ("%d: bv64 = read_mem[bv64, le, align=1] %p\n%next: bv64 = add %p, 16:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %next", "%d", None),
        ("%t: bv64 = read_reg[2, bv64]", "0:bv64", None),
    ] {
        let text = format!("%p: bv64 = read_reg[1, bv64]\n{lane}
            %entry: bv64 = add %t, 24:bv64
            %callee: bv64 = read_mem[bv64, le, align=1] %entry
            write_reg[1, bv64] {data}
            call 0:bv32, %callee, done
          done: ret");
        let body = local_abi(at(0x100), &text, abi)?.flow.expect("pair");
        let proof = pairs::pair(&body, BlockId(0), abi);
        assert_eq!(proof.map(|p| (p.source, p.slot)), expected.map(|e| (e, 24)), "{lane}");
    }
    Ok(())
}

#[test]
fn spilled_table_gets_the_actual_callers_metadata_word_only() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let bytes = [0u64, 32, 8, 0x400, 0x500].map(u64::to_le_bytes).concat();
    let spans = [(0x4000, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let owner = at(0x100);
    let mut reader = collected();
    reader.sources.insert(BlockId(0), owner.into());
    reader.facts.sites.push(IndirectSite { block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None });
    let items = BTreeMap::from([(owner, reader), (at(0x200), collected()), (at(0x400), collected()), (at(0x500), collected())]);
    for overwrite in ["", "write_mem[bv8, le, align=1] %cell, 0:bv8"] {
        let text = format!("%p: bv64 = read_reg[1, bv64]
            %v: bv64 = read_reg[2, bv64]
            %sp: bv64 = read_reg[4, bv64]
            %cell: bv64 = sub %sp, 16:bv64
            write_mem[bv64, le, align=1] %cell, %v
            {overwrite}
            %t: bv64 = read_mem[bv64, le, align=1] %cell
            %entry: bv64 = add %t, 24:bv64
            %callee: bv64 = read_mem[bv64, le, align=1] %entry
            write_reg[1, bv64] %p
            call 0:bv32, %callee, done
          done: ret");
        let catalog = [local_abi(owner, &text, abi)?, local_abi(at(0x200),
            "write_reg[1, bv64] 0x6000:bv64\nwrite_reg[2, bv64] 0x4000:bv64\ncall 0:bv32, 0x100:bv64, done\ndone: ret", abi)?];
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        resolve(&catalog, &items, &mut joined, abi, &image, None, None, &|_| Default::default(), Transport::default());
        let row = &joined.records[&owner][0];
        if overwrite.is_empty() {
            assert_eq!(row.targets, [at(0x400).into()]);
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert_eq!(row.evidence.fat_pointer.expect("pair").slot, 24);
        } else { assert_eq!(row.completeness, Completeness::Open); }
    }
    Ok(())
}

#[test]
fn immutable_requires_opt_in_rtti_and_no_receiver_rebinding() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let owner = at(0x100);
    let ctor = at(0x200);
    let method = at(0x400);
    let text = "%p: bv64 = read_reg[1, bv64]
        call 0:bv32, 0x200:bv64, next
      next:
        write_reg[1, bv64] %p
        call 0:bv32, 0x300:bv64, last
      last:
        %base: bv64 = add %p, 24:bv64
        %v: bv64 = read_mem[bv64, le, align=1] %base
        %ptr: bv64 = read_mem[bv64, le, align=1] %v
        call 0:bv32, %ptr, end
      end: ret";
    for (enabled, clobber) in [(false, false), (true, false), (true, true)] {
        let mut constructor = local_abi(ctor, "%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 24:bv64\nwrite_mem[bv64, le, align=1] %q, 0x4000:bv64\nret", abi)?;
        constructor.wire.receiver_stamps.push(flow::Stamp { returned: false, register: 1, offset: 24, table: 0x4000,
            writer: ctor.into(), store: at(0x202).into(), stack_frame: false, open_call_preservation: false });
        let mut target = local_abi(method, "ret", abi)?;
        target.wire.method_slots.push((0x4000, 0));
        let barrier = if clobber {
            "%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 24:bv64\nwrite_mem[bv8, le, align=1] %q, 0:bv8\nret"
        } else { "ret" };
        let catalog = [local_abi(owner, text, abi)?, constructor, local_abi(at(0x300), barrier, abi)?, target];
        let indices = catalog.iter().enumerate().map(|(i,f)| (Address::from(f.wire.entry),i)).collect();
        let mut call = collected();
        call.sources.insert(BlockId(2), owner.into());
        call.facts.sites.push(IndirectSite { block: BlockId(2), transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        let items = BTreeMap::from([(owner, call)]);
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|_| true, &|_| false, None, &|_| Default::default(), &BTreeMap::new(), None, None);
        immutable::apply(&catalog, &indices, if enabled { &[0x4000] } else { &[] }, &mut joined, &items, abi);
        let row = &joined.records[&owner][0];
        if enabled && !clobber {
            assert_eq!(row.targets, [method.into()]);
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert_eq!(row.evidence.vptr_immutable_post_ctor.expect("premise").installation.offset, 24);
        } else { assert_eq!(row.completeness, Completeness::Open); }
    }
    Ok(())
}

#[test]
fn observed_callback_cap_never_truncates_to_a_plausible_subset() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let image = ReadOnlyImage::new(&[])?;
    let owner = at(0x100);
    for n in [2, MAX_ALTERNATIVES, MAX_ALTERNATIVES + 1] {
        let mut stores = String::new();
        let mut catalog = vec![local(owner, "%t: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64\ncall 0:bv32, %t, done\ndone: ret", &image)?];
        for i in 0..n {
            let pc = 0x200 + i as u64 * 8;
            stores.push_str(&format!("write_mem[bv64, le, align=1] 0x4000:bv64, {pc}:bv64\n"));
            catalog.push(local(at(pc), "ret", &image)?);
        }
        stores.push_str("ret");
        catalog.push(local(at(0x500), &stores, &image)?);
        let mut items: BTreeMap<_, _> = catalog.iter().map(|e| (Address::from(e.wire.entry), collected())).collect();
        let call = items.get_mut(&owner).expect("caller");
        call.sources.insert(BlockId(0), owner.into());
        call.facts.sites.push(IndirectSite { block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: Some(Origin::Field(ir_analysis::codeptr::Location::cell(0x4000, 8, false))) });
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        resolve(&catalog, &items, &mut joined, abi, &image, None, None, &|_| Default::default(),
            Transport { all_image_roots: true, ..Default::default() });
        let site = &joined.records[&owner][0];
        if n <= MAX_ALTERNATIVES {
            assert_eq!(site.completeness, Completeness::Corroborated);
            assert_eq!(site.targets.len(), n);
            assert_eq!(site.evidence.writers.len(), n);
            assert_eq!(site.evidence.writer_accounting.expect("accounting").coverage, crate::WriterCoverage::OpaqueOrExternal);
        } else { assert_eq!(site.completeness, Completeness::Open); assert!(site.targets.is_empty()); }
    }
    Ok(())
}
