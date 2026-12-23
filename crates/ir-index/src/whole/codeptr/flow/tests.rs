use super::*;
use ir_analysis::{codeptr::{flow, Facts, Evaluations}, frame::FrameContract};
use ir_core::{ast::{ContextId, Op}, provenance::{Provenance, Site, SourceInst}, text::parse};

mod fresh;
mod bounded_domain;
mod diagnostics;
mod metamorphic;
mod ownership;
mod oracle;

fn at(pc: u64) -> Address { Address { context: ContextId(0), pc } }

fn local(owner: Address, text: &str, _image: &ReadOnlyImage<'_>) -> Result<JoinedEntry, String> {
    local_abi(owner, text, &arch_common::abi::WIN64)
}

fn local_abi(owner: Address, text: &str, abi: &Abi<'_>) -> Result<JoinedEntry, String> {
    let body = parse(&format!("fn @local() -> () {{ entry: {text} }}"))?;
    Ok(local_function(owner, &body, abi))
}

fn local_function(owner: Address, body: &ir_core::ast::Function, abi: &Abi<'_>) -> JoinedEntry {
    let mut sources = Provenance::new();
    for (i, b) in body.blocks.iter().enumerate() {
        sources.insert(Site::Term(BlockId(i as u32)), vec![SourceInst {
            address: at(owner.pc + b.insts.len() as u64), bytes: Box::default(),
        }].into());
        for (j, op) in b.insts.iter().enumerate() {
            if matches!(op.op, Op::WriteMem(_)) {
                sources.insert(Site::Inst(BlockId(i as u32), j), vec![SourceInst {
                    address: at(owner.pc + j as u64), bytes: Box::default(),
                }].into());
            }
        }
    }
    let mut item = JoinedEntry::fixture(owner, String::new());
    item.set_flow(flow::collect(body, abi, FrameContract::AbiPrivateLocals, &sources, &|_, _| None));
    item
}

fn collected() -> Collected {
    Collected { facts: Facts::default(), sources: BTreeMap::new(), writer_sources: BTreeMap::new(),
        discovery: Default::default(), callbacks: Default::default() }
}

fn callback_site(mut catalog: Vec<JoinedEntry>, image: &ReadOnlyImage<'_>) -> Result<IndirectRecord, String> {
    let owner = at(0x100);
    catalog.insert(0, local(owner, "%t: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64\ncall 0:bv32, %t, done\ndone: ret", image)?);
    let mut items: BTreeMap<_, _> = catalog.iter().map(|e| (Address::from(e.analysis.entry), collected())).collect();
    let call = items.get_mut(&owner).expect("caller");
    call.sources.insert(BlockId(0), owner.into());
    call.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: Some(Origin::Field(ir_analysis::codeptr::Location::cell(0x4000, 8, false))) });
    let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|a| items.contains_key(&a), &|_| false, Some(image), &|_| Default::default(), &BTreeMap::new(), None, None);
    resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, image, None, None, &|_| Default::default(),
        Transport { all_image_roots: true, ..Default::default() });
    Ok(joined.records.remove(&owner).expect("dispatch").remove(0))
}

#[test]
fn receiver_word_uses_abi_geometry_and_immutable_boundaries() -> Result<(), String> {
    for (abi, table, instruction, target, bytes) in [
        (&arch_common::abi::O32, 0xffff_ffff_8000_1000, "write_mem[bv32, be, align=1] %p, 0x80001000:bv32",
            0xffff_ffff_8000_2000, 0x8000_2000u32.to_be_bytes().repeat(2)),
        (&arch_common::abi::WIN64, u64::MAX - 15, "write_mem[bv64, le, align=1] %p, 0xfffffffffffffff0:bv64",
            0x2000, 0x2000u64.to_le_bytes().repeat(2)),
        (&arch_common::abi::WIN64, 0x3000, "write_mem[bv64, le, align=1] %p, 0x3000:bv64",
            0x2000, 0x2000u64.to_le_bytes().repeat(crate::MAX_METHOD_SLOTS + 1)),
    ] {
        let spans = [(table, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let receiver = abi.args[0].0;
        let step = usize::from(abi.pointer_displacement.word_width(abi.pointer_width).bits() / 8);
        let cut = BTreeSet::from([table + step as u64]);
        for boundary in [None, Some(&cut)] {
            let mut item = local_abi(at(0x100), &format!("%p: bv64 = read_reg[{receiver}, bv64]\n{instruction}\nret"), abi)?;
            item.analysis.edit_local().inputs = vec![receiver];
            item.analysis.edit_local().input_types.insert(receiver, crate::PortType { scalar: crate::PortScalar::Pointer,
                shape: Some(crate::ShapeRef(0)), ..Default::default() });
            item.analysis.edit_identity().blocks = 1;
            item.analysis.edit_identity().ops = 2;
            let mut catalog = [item, JoinedEntry::fixture(at(target), "method".into())];
            let mut joined = super::super::join(None, &BTreeMap::new(), &Evaluations::new(&BTreeMap::new(), 0),
                &|_| true, &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
            let options = crate::whole::BuildOptions { object_bases: boundary, ..Default::default() };
            record_layouts(&mut catalog, &mut joined, abi, &image, &options, &BTreeMap::from([(at(target), 1)]));
            if boundary.is_some() {
                assert!(catalog[0].analysis.joined().receiver_stamps.is_empty());
                assert!(catalog[1].analysis.joined().method_slots.is_empty());
            } else {
                assert_eq!(catalog[0].analysis.joined().receiver_stamps[0].table, table);
                let count = bytes.len() / step;
                assert_eq!(catalog[1].analysis.joined().method_slots_truncated, count > crate::MAX_METHOD_SLOTS);
                assert!(catalog[1].analysis.joined().method_slots.iter().copied().eq(
                    (0..count.min(crate::MAX_METHOD_SLOTS)).map(|n| (table, n as u16))));
                catalog[1].analysis.component().validate_fields(catalog[1].analysis.joined(), crate::query::abi_lifter(abi).map(|l| (l, abi)))?;
                if count > crate::MAX_METHOD_SLOTS {
                    let last = (table,(count-1) as u16);
                    let method = at(target);
                    catalog[1] = local(method,"ret",&image)?;
                    let prefixes = BTreeMap::from([(table,leaf::Run::immutable(vec![method;count]))]);
                    let world = test_world(&catalog,&image,&prefixes);
                    let rows = [IndirectRecord {block:Some(1),source:Some(at(0x101).into()),kind:SiteKind::ComputedCall,
                        origin:crate::SiteOrigin::TableRun,location:None,completeness:Completeness::Corroborated,
                        reason:None,targets:vec![method.into()],evidence:Default::default()}];
                    let pins = installed::Pins {rows:&rows,indices:&BTreeMap::from([(BlockId(1),0)])};
                    let load = crate::InstalledLoad {binding:at(0x800).into(),call:0,load:(2,0),displacement:0,
                        evidence:crate::InstalledMode::LiveEpoch { crossings:vec![crate::LiveCall::Virtual {block:1,table,slot:i64::from(last.1)*8,target:method.into()}] }};
                    // All 64 other memberships are mandatory: reject before
                    // publishing a crossing rather than evict another pin.
                    joined.reserved_slots.insert(method,(0..last.1).map(|i| (table,i)).collect());
                    assert!(!installed::reserve_slots(&load,pins,&world,&mut joined.reserved_slots));
                    joined.reserved_slots.clear();
                    assert!(installed::reserve_slots(&load,pins,&world,&mut joined.reserved_slots));
                    record_layouts(&mut catalog,&mut joined,abi,&image,&options,&BTreeMap::from([(method,1)]));
                    let method = &catalog[1].analysis;
                    assert_eq!(method.joined().method_slots.last(),Some(&last));
                    assert_eq!(method.joined().method_slots.len(),crate::MAX_METHOD_SLOTS);
                    assert!(method.joined().method_slots_truncated);
                    method.component().validate_fields(method.joined(), crate::query::abi_lifter(abi).map(|l| (l, abi)))?;
                }
            }
        }
    }
    Ok(())
}

#[test]
fn installed_immutable_prefix_cannot_cross_adjacent_data() -> Result<(), String> {
    let table = 0x3000;
    let bytes = [0x1000u64,0x2000,0x2100].map(u64::to_le_bytes).concat();
    let spans = [(table,bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let access = Access {width:Width::B64,endian:Endian::Little,align:8};
    for (ranges,bases) in [(vec![(table,table+16),(table+16,table+24)],None),
        (vec![],Some(BTreeSet::from([table+16])))] {
        let words = immutable_prefix(table,access,&arch_common::abi::WIN64,&image,&ranges,bases.as_ref(),|_,_| true);
        assert_eq!(words,[at(0x1000),at(0x2000)]);
    }
    Ok(())
}

#[test]
fn overflowing_elf_inventory_never_crosses_an_object_boundary() -> Result<(),String> {
    let owner = at(0x100);
    let target = at(0x200);
    let bytes = [owner.pc,target.pc].map(u64::to_le_bytes).concat();
    let spans = [(0x2000,bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let catalog = [local(owner,"call 0:bv32, 0x300:bv64, born
      born:
        %p: bv64 = read_reg[0, bv64]
        write_mem[bv64, le, align=1] %p, 0x2000:bv64
        %table: bv64 = read_mem[bv64, le, align=1] %p
        %slot: bv64 = add %table, 8:bv64
        %ptr: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %ptr, end
      end: ret",&image)?];
    let mut reader = collected();
    let block = BlockId(1);
    reader.sources.insert(block,owner.into());
    reader.facts.sites.push(IndirectSite { forwarded: false, block,transfer:Some(Transfer::Context(owner.context)),
        conditions:Default::default(),extension:None,origin:None });
    reader.facts.table_stores.extend((0..=crate::dispatch::MAX_TABLES).map(|i|
        (Site::Inst(block,1),0x2000+16*i as u64)));
    let items = BTreeMap::from([(owner,reader),(target,collected())]);
    let boundary = BTreeSet::from([0x2008]);
    for cut in [None,Some(&boundary)] {
        let mut joined = super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
            &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
        resolve(&catalog,&items,&mut joined,&arch_common::abi::WIN64,&image,None,None,&|_| Default::default(),
            Transport {object_bases:cut,..Default::default()});
        let row = &joined.records[&owner][0];
        if cut.is_some() { assert_eq!(row.completeness,Completeness::Open); }
        else { assert_eq!(row.targets,[target.into()]); }
    }
    Ok(())
}

#[test]
fn over_budget_elf_table_must_not_narrow_a_dispatch_family() -> Result<(),String> {
    let (owner,left,right) = (at(0x100),at(0x200),at(0x300));
    let high = 0x2000+16*crate::dispatch::MAX_TABLES as u64;
    let a = [owner.pc,left.pc].map(u64::to_le_bytes).concat();
    let b = [owner.pc,right.pc].map(u64::to_le_bytes).concat();
    let spans = [(0x2000,a.as_slice()),(high,b.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let catalog = [local(owner,&format!("%p: bv64 = read_reg[1, bv64]
        %cond: bv1 = read_reg[8, bv1]
        br_if %cond, left, right
      left:
        write_mem[bv64, le, align=1] %p, 0x2000:bv64
        jump use
      right:
        write_mem[bv64, le, align=1] %p, {high}:bv64
        jump use
      use:
        %table: bv64 = read_mem[bv64, le, align=1] %p
        %slot: bv64 = add %table, 8:bv64
        %ptr: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %ptr, end
      end: ret"),&image)?];
    for overflow in [false,true] {
        let mut reader = collected();
        let block = BlockId(3);
        reader.sources.insert(block,owner.into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block,transfer:Some(Transfer::Context(owner.context)),
            conditions:Default::default(),extension:None,origin:None });
        reader.facts.table_stores.extend([(Site::Inst(BlockId(1),0),0x2000),(Site::Inst(BlockId(2),0),high)]);
        if overflow {
            reader.facts.table_stores.extend((1..crate::dispatch::MAX_TABLES).map(|i|
                (Site::Inst(BlockId(1),0),0x2000+16*i as u64)));
        }
        let items = BTreeMap::from([(owner,reader),(left,collected()),(right,collected())]);
        let mut joined = super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
            &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
        resolve(&catalog,&items,&mut joined,&arch_common::abi::WIN64,&image,None,None,&|_| Default::default(),Transport::default());
        let row = &joined.records[&owner][0];
        if overflow {
            assert_eq!(row.completeness,Completeness::Open);
            assert!(row.targets.is_empty());
        } else { assert_eq!(row.targets,[left.into(),right.into()]); }
    }
    Ok(())
}

#[test]
fn over_budget_elf_members_cannot_narrow_shared_method_dispatch() -> Result<(),String> {
    let (owner,left,right) = (at(0x100),at(0x200),at(0x300));
    let high = 0x2000+16*crate::dispatch::MAX_TABLES as u64;
    let a = [owner.pc,left.pc].map(u64::to_le_bytes).concat();
    let b = [owner.pc,right.pc].map(u64::to_le_bytes).concat();
    let spans = [(0x2000,a.as_slice()),(high,b.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let ctor = |pc,table| local(at(pc),&format!("%p: bv64 = read_reg[1, bv64]
        write_mem[bv64, le, align=1] %p, {table}:bv64
        ret"),&image);
    let catalog = [ctor(1,0x2000)?,ctor(2,high)?,local(owner,"%p: bv64 = read_reg[1, bv64]
        %table: bv64 = read_mem[bv64, le, align=1] %p
        %slot: bv64 = add %table, 8:bv64
        %ptr: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %ptr, end
      end: ret",&image)?];
    for overflow in [false,true] {
        let mut reader = collected();
        let block = BlockId(0);
        reader.sources.insert(block,owner.into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block,transfer:Some(Transfer::Context(owner.context)),
            conditions:Default::default(),extension:None,origin:None });
        let mut items = BTreeMap::from([(owner,reader),(left,collected()),(right,collected())]);
        for (pc,table) in [(1,0x2000),(2,high)] {
            let mut item = collected();
            item.facts.table_stores.push((Site::Inst(block,1),table));
            items.insert(at(pc),item);
        }
        if overflow {
            items.get_mut(&at(1)).expect("constructor").facts.table_stores.extend(
                (1..crate::dispatch::MAX_TABLES).map(|i| (Site::Inst(block,1),0x2000+16*i as u64)));
        }
        let mut joined = super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
            &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
        resolve(&catalog,&items,&mut joined,&arch_common::abi::WIN64,&image,None,None,&|_| Default::default(),Transport::default());
        let row = &joined.records[&owner][0];
        if overflow {
            assert_eq!(row.completeness,Completeness::Open);
            assert!(row.targets.is_empty());
            assert!(row.evidence.scan_incomplete);
            assert_eq!(row.evidence.slot, Some(crate::DispatchSlot { offset: 8, vptr: None }));
        } else { assert_eq!(row.targets,[left.into(),right.into()]); }
    }
    Ok(())
}

#[test]
fn a_member_stamp_does_not_hide_another_constructor_or_a_writerless_provider() -> Result<(), String> {
    let (owner, method) = (at(2), at(3));
    let image = ReadOnlyImage::new(&[])?;
    let head = 0x3000u64.to_le_bytes();
    let spans = [(0x5000, head.as_slice())];
    let initial = ReadOnlyImage::new(&spans)?;
    let ctor = "%p: bv64 = read_reg[1, bv64]\nwrite_mem[bv64, le, align=1] %p, 0x2000:bv64\nret";
    let caller = "write_reg[1, bv64] 0x5000:bv64\ncall 0:bv32, 2:bv64, out\nout: ret";
    for (alternative, competing) in [("ret", false), (ctor, true), (caller, true)] {
        let catalog = [local(at(1), ctor, &image)?, local(at(4), alternative, &image)?,
            local(owner, "%p: bv64 = read_reg[1, bv64]
                %table: bv64 = read_mem[bv64, le, align=1] %p
                %slot: bv64 = add %table, 8:bv64
                %ptr: bv64 = read_mem[bv64, le, align=1] %slot
                call 0:bv32, %ptr, end
              end: ret", &image)?];
        let mut reader = collected();
        reader.sources.insert(BlockId(0), owner.into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        let items = BTreeMap::from([(owner, reader), (method, collected())]);
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        for table in [0x2000, 0x3000] { joined.prefixes.insert(table, leaf::Run::immutable(vec![owner, method])); }
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, Some(&initial), None, &|_| Default::default(), Transport::default());
        let row = &joined.records[&owner][0];
        assert_eq!(row.targets, [method.into()], "{row:?}");
        assert_eq!(row.evidence.writers.len(), 1);
        assert_eq!(row.evidence.conditions.initial_data_section, alternative == caller);
        assert_eq!(row.evidence.installation_witnesses_coalesced, competing, "{row:?}");
        assert_eq!(row.virtual_word(), (!competing).then_some((0x2000, 8, method.into())));
    }
    Ok(())
}

#[test]
fn returned_constructor_replaces_base_and_requires_validated_prefix() -> Result<(), String> {
    let (owner, constructor, wrapper, method) = (at(0x100), at(0x200), at(0x300), at(0x400));
    let bytes = [owner.pc, method.pc].map(u64::to_le_bytes).concat();
    let spans = [(0x2000, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    for (kill, prefix, catalogued, bounded, expected) in [
        ("", true, true, false, true), ("", false, true, false, false),
        ("", true, false, true, true), ("", true, false, false, false), ("", false, false, true, false),
        ("write_mem[bv8, le, align=1] %p, 0:bv8", true, true, false, false)] {
        let catalog = [
            local(constructor, &format!("
                %p: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %p, 0x1000:bv64
                write_mem[bv64, le, align=1] %p, 0x2000:bv64
                {kill}
                write_reg[0, bv64] %p
                ret"), &image)?,
            local(at(0x500), "ret", &image)?,
            local(wrapper, "
                call 0:bv32, 0x200:bv64, save
              save:
                %result: bv64 = read_reg[0, bv64]
                write_reg[3, bv64] %result
                call 0:bv32, 0x500:bv64, done
              done:
                %saved: bv64 = read_reg[3, bv64]
                write_reg[0, bv64] %saved
                ret", &image)?,
            local(owner, "
                call 0:bv32, 0x300:bv64, use
              use:
                %p: bv64 = read_reg[0, bv64]
                %table: bv64 = read_mem[bv64, le, align=1] %p
                %slot: bv64 = add %table, 8:bv64
                %ptr: bv64 = read_mem[bv64, le, align=1] %slot
                call 0:bv32, %ptr, end
              end: ret", &image)?,
        ];
        let block = BlockId(1);
        let mut reader = collected();
        reader.sources.insert(block, owner.into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        let mut stores = collected();
        let site = Site::Inst(BlockId(0), 2);
        stores.facts.table_stores.push((site, 0x2000));
        stores.facts.table_store_offsets.push((site, 0));
        let mut items = BTreeMap::from([(constructor, stores), (owner, reader)]);
        if catalogued { items.insert(method, collected()); }
        let loader = leaf::LeafVtables { word: &|slot| match slot {
            0x2000 if prefix => Some(owner), 0x2008 => Some(method), _ => None,
        }, leaf_end: &|a| (bounded && a == method).then_some(method.pc + 1) };
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(),
            &BTreeMap::new(), Some(loader), None);
        if expected && catalogued {
            // reserve_with_pending rejected a nonempty ordinary set. Keep
            // the slot even when only the body identifies the double load.
            let slot = Origin::Slot { offset: 8, access: Access { width: Width::B64,
                endian: Endian::Little, align: 1 }, vptr: Some(0), linked_table: None };
            for origin in [None, Some(slot)] {
                let mut capped = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
                    &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(),
                    &BTreeMap::new(), Some(loader), None);
                items.get_mut(&owner).expect("reader").facts.sites[0].origin = origin;
                let row = &mut capped.records.get_mut(&owner).expect("open site")[0];
                row.reason = Some(IndirectReason::TargetBudgetCapped);
                row.evidence.target_set_incomplete = true;
                resolve(&catalog, &items, &mut capped, &arch_common::abi::WIN64, &image, None, Some(loader), &|_| Default::default(), Transport::default());
                let row = &capped.records[&owner][0];
                assert_eq!(capped.profile.uncorroborated, 0);
                assert_eq!(row.completeness, Completeness::Open);
                assert!(row.targets.is_empty());
                assert_eq!(FlowLoss::for_site(row, &capped.losses[&owner]).expect("target cap").budget, Some(BudgetKind::TargetEdgeCap));
                assert_eq!(row.evidence.slot, Some(crate::DispatchSlot { offset: 8, vptr: None }));
            }
            items.get_mut(&owner).expect("reader").facts.sites[0].origin = None;
        }
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, Some(loader), &|_| Default::default(), Transport::default());
        let row = &joined.records[&owner][0];
        assert_eq!(joined.leaf_vtables.contains_key(&method), expected && !catalogued);
        if expected {
            assert_eq!(row.targets, [method.into()]);
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert!(row.evidence.conditions.open_call_preservation);
            assert_eq!(row.evidence.writers[0].base, 0x2008);
        } else {
            assert_eq!(row.completeness, Completeness::Open);
            assert_eq!(joined.profile.flow_prefix_blocked, usize::from(!prefix || (!catalogued && !bounded)));
        }
        if expected && !catalogued {
            record_layouts(&mut [], &mut joined, &arch_common::abi::WIN64, &image,
                &crate::whole::BuildOptions { leaf_vtables: Some(loader), ..Default::default() }, &BTreeMap::new());
            assert!(joined.leaf_vtables[&method].method_slots.is_empty(),
                "conditional return-flow evidence alone does not admit a structural prefix");
        }
    }
    Ok(())
}

#[test]
fn collapsing_installations_by_table_or_by_target_never_certifies_one_writer() -> Result<(), String> {
    let owner = at(0x100);
    let method = at(0x400);
    let words = [owner.pc, method.pc].map(u64::to_le_bytes).concat();
    let spans = [(0x2000, words.as_slice()), (0x3000, words.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    for alternate in [0x2000, 0x3000] {
        let catalog = [local(owner, &format!("
            %p: bv64 = read_reg[1, bv64]
            %cond: bv1 = read_reg[8, bv1]
            br_if %cond, left, right
          left:
            write_mem[bv64, le, align=1] %p, 0x2000:bv64
            jump use
          right:
            write_mem[bv64, le, align=1] %p, {alternate}:bv64
            jump use
          use:
            %table: bv64 = read_mem[bv64, le, align=1] %p
            %slot: bv64 = add %table, 8:bv64
            %ptr: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %ptr, end
          end: ret"), &image)?];
        let mut reader = collected();
        for (block, table) in [(1, 0x2000), (2, alternate)] {
            let at = Site::Inst(BlockId(block), 0);
            reader.facts.table_stores.push((at, table));
            reader.facts.table_store_offsets.push((at, 0));
        }
        let block = BlockId(3);
        reader.sources.insert(block, owner.into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        let items = BTreeMap::from([(owner, reader), (method, collected())]);
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(), Transport::default());
        let row = &joined.records[&owner][0];
        assert_eq!(row.targets, [method.into()], "{row:?}");
        assert_eq!(row.evidence.installation_witnesses_coalesced, alternate == 0x2000, "{row:?}");
        assert_eq!(row.evidence.writers.len(), if alternate == 0x2000 { 1 } else { 2 });
        assert_eq!(row.evidence.slot, Some(crate::DispatchSlot { offset: 8, vptr: None }));
        assert_eq!(row.virtual_word(), None);
        assert_eq!(row.evidence.placement_witnesses_omitted, 0);
    }
    Ok(())
}

#[test]
fn linked_installations_preserve_distinct_tables_without_certifying_a_unique_pin() -> Result<(), String> {
    let (owner, method) = (at(1), at(4));
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(owner, "call 0:bv32, 2:bv64, after
      after:
        %q: bv64 = read_reg[0, bv64]
        %table: bv64 = read_mem[bv64, le, align=1] %q
        %slot: bv64 = add %table, 8:bv64
        %ptr: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %ptr, end
      end: ret", &image)?];
    let mut reader = collected();
    let block = BlockId(1);
    reader.sources.insert(block, owner.into());
    reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None });
    let items = BTreeMap::from([(owner, reader), (method, collected())]);
    let tables = [0x2000, 0x3000].map(|base| (base, crate::DispatchTable { base, bits: 64, big_endian: false,
        targets: vec![owner.into(), method.into()] })).into_iter().collect();
    for alternate in [0x2000, 0x3000] {
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        let mut transport = Transport::default();
        transport.links.tables = Some(&tables);
        transport.links.stamps.insert(at(2), [0x2000, alternate].into_iter().enumerate().map(|(i, table)| crate::LinkedStamp {
            binding: at(2).into(), entry: at(8).into(), stamp: flow::Stamp { register: 0, returned: true, offset: 0, table,
                writer: at(8).into(), store: at(9 + i as u64).into(), stack_frame: false, open_call_preservation: false }
        }).collect());
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(), transport);
        let row = &joined.records[&owner][0];
        assert_eq!(row.targets, [method.into()], "{row:?}");
        assert_eq!(row.evidence.linked_exports.len(), if alternate == 0x2000 { 1 } else { 2 });
        assert_eq!(row.evidence.installation_witnesses_coalesced, alternate == 0x2000);
        assert_eq!(row.virtual_word(), None);
    }
    Ok(())
}

#[test]
fn registration_cell_is_bound_to_the_actual_not_another_global() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [
        local(at(1), "write_mem[bv64, le, align=1] 0x2000:bv64, 0x4000:bv64
                      write_mem[bv64, le, align=1] 0x2008:bv64, 0x5000:bv64
                      ret", &image)?,
        local(at(2), "%arg: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                      write_reg[1, bv64] %arg
                      call 0:bv32, 3:bv64, done
                      done: ret", &image)?,
        local(at(3), "ret", &image)?,
    ];
    let bodies = catalog.iter().map(|item| (Address::from(item.analysis.entry), (item.flow.as_ref().expect("L1 slice"), &item.analysis))).collect();
    let mut world = World { bodies, callers: BTreeMap::new(), members: BTreeMap::new(), publications: BTreeMap::new(),
        links: Default::default(), args:arch_common::abi::WIN64.args,
        anchors: BTreeMap::new(), rebound: BTreeSet::new(), heap: heap::Heap::default(),
        writes: BTreeMap::new(),
        prefixes: &BTreeMap::new(), tables: BTreeSet::new(), image: &image, initial: None, loader: None,
        premises: &|_| Default::default(), this: RegId(1), width: Width::B64 };
    world.index(&catalog, false, &BTreeSet::new());
    let mut work = Work::new(MAX_SITE_WORK);
    let query = Demand::new(at(3), At::end(BlockId(0)), Path::new(Base::Entry(RegId(1))));
    world.providers(query, &mut work).expect("bounded call and publication");
    assert_eq!(work.tables.keys().copied().collect::<Vec<_>>(), [0x4000]);
    Ok(())
}

#[test]
fn sibling_fields_remain_separate_and_an_unknown_child_does_not_inherit_the_parent() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [
        local(at(1), "
            %parent: bv64 = read_reg[1, bv64]
            write_mem[bv64, le, align=1] %parent, 0x4000:bv64
            write_reg[1, bv64] 0x8000:bv64
            call 0:bv32, 2:bv64, first
          first:
            %child: bv64 = read_reg[0, bv64]
            %left: bv64 = add %parent, 8:bv64
            write_mem[bv64, le, align=1] %left, %child
            write_reg[1, bv64] 0x9000:bv64
            call 0:bv32, 3:bv64, second
          second:
            %other: bv64 = read_reg[0, bv64]
            %right: bv64 = add %parent, 16:bv64
            write_mem[bv64, le, align=1] %right, %other
            ret", &image)?,
        local(at(2), "%p: bv64 = read_reg[1, bv64]
                      write_mem[bv64, le, align=1] %p, 0x5000:bv64
                      write_reg[0, bv64] %p
                      ret", &image)?,
        local(at(3), "%p: bv64 = read_reg[1, bv64]
                      write_mem[bv64, le, align=1] %p, 0x6000:bv64
                      write_reg[0, bv64] %p
                      ret", &image)?,
        local(at(4), "ret", &image)?,
    ];
    let bodies = catalog.iter().map(|item| (Address::from(item.analysis.entry), (item.flow.as_ref().expect("L1 slice"), &item.analysis))).collect();
    let mut world = World { bodies, callers: BTreeMap::new(), members: BTreeMap::new(), publications: BTreeMap::new(),
        links: Default::default(), args:arch_common::abi::WIN64.args,
        anchors: BTreeMap::new(), rebound: BTreeSet::new(), heap: heap::Heap::default(),
        writes: BTreeMap::new(),
        prefixes: &BTreeMap::new(), tables: BTreeSet::new(), image: &image, initial: None, loader: None,
        premises: &|_| Default::default(), this: RegId(1), width: Width::B64 };
    world.index(&catalog, false, &BTreeSet::new());
    let body = world.bodies[&at(1)].0;
    let writer = Writer::new(at(1), BlockId(0), &body.blocks[0].stores[0]).expect("parent store");
    let object = Path::new(Base::Entry(RegId(1)));
    let stamp = Anchor { object, table: 0x4000, writer, conditions: CodePtrConditions::default(), coalesced: false };
    world.members.insert(at(4), Some(vec![stamp]));
    world.anchors.insert(stamp.table, Some(vec![stamp]));
    for (offset, expected) in [(8, vec![0x5000]), (16, vec![0x6000]), (24, vec![])] {
        let query = Demand::new(at(4), At::end(BlockId(0)), object).prepend(0)
            .and_then(|d| d.prepend(offset)).expect("two loads");
        let mut work = Work::new(MAX_SITE_WORK);
        world.providers(query, &mut work).expect("bounded field lookup");
        assert_eq!(work.tables.keys().copied().collect::<Vec<_>>(), expected);
        work.remaining = 1;
        assert!(world.providers(query, &mut work).is_none());
    }
    Ok(())
}

fn test_world<'a, 'i>(catalog: &'a [JoinedEntry], image: &'a ReadOnlyImage<'i>,
    prefixes: &'a BTreeMap<u64, leaf::Run>) -> World<'a, 'i, 'i> {
    test_world_width(catalog, image, prefixes, Width::B64)
}

fn test_world_width<'a, 'i>(catalog: &'a [JoinedEntry], image: &'a ReadOnlyImage<'i>,
    prefixes: &'a BTreeMap<u64, leaf::Run>, width: Width) -> World<'a, 'i, 'i> {
    let bodies = catalog.iter().filter_map(|item| Some((Address::from(item.analysis.entry), (item.flow.as_ref()?, &item.analysis)))).collect();
    let mut world = World { bodies, callers: BTreeMap::new(), members: BTreeMap::new(), publications: BTreeMap::new(),
        links: Default::default(), args:arch_common::abi::WIN64.args,
        anchors: BTreeMap::new(), rebound: BTreeSet::new(), heap: heap::Heap::default(), writes: BTreeMap::new(),
        prefixes, tables: BTreeSet::new(), image, initial: None, loader: None,
        premises: &|_| Default::default(), this: RegId(1), width };
    world.index(catalog, false, &BTreeSet::new());
    world
}

fn returned(world: &World<'_, '_, '_>, owner: Address) -> BTreeMap<u64, Evidence> {
    let &(block, _, value) = world.bodies[&owner].0.results.first().expect("returned pointer");
    let mut work = Work::new(MAX_SITE_WORK);
    world.providers(Demand::new(owner, At::end(block), value), &mut work).expect("bounded");
    work.tables
}

#[test]
fn signed_intrusive_link_adjustment_must_cancel_and_direct_partial_overwrites_kill() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (delta, kill, expected) in [(24, false, vec![0x4000]), (16, false, vec![]), (24, true, vec![])] {
        let callee = if kill { "%p: bv64 = read_reg[1, bv64]
            write_mem[bv8, le, align=1] %p, 0:bv8" } else { "" };
        let catalog = [
            local(at(1), &format!("
                %p: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %p, 0x4000:bv64
                %link: bv64 = add %p, 24:bv64
                write_mem[bv64, le, align=1] 0x3000:bv64, %link
                call 0:bv32, 2:bv64, done
              done:
                %node: bv64 = read_mem[bv64, le, align=1] 0x3000:bv64
                %base: bv64 = sub %node, {delta}:bv64
                %vptr: bv64 = read_mem[bv64, le, align=1] %base
                write_reg[0, bv64] %vptr
                ret"), &image)?,
            local(at(2), &format!("{callee}\nret"), &image)?,
        ];
        let prefixes = BTreeMap::new();
        let world = test_world(&catalog, &image, &prefixes);
        assert_eq!(returned(&world, at(1)).into_keys().collect::<Vec<_>>(), expected);
    }
    Ok(())
}

#[test]
fn mutable_siblings_and_containers_are_qualified_by_member_table_and_field() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let mut catalog = vec![local(at(1), "%p: bv64 = read_reg[1, bv64]
        write_mem[bv64, le, align=1] %p, 0x4000:bv64
        ret", &image)?,
        local(at(2), "%p: bv64 = read_reg[1, bv64]
        write_mem[bv64, le, align=1] %p, 0x5000:bv64
        ret", &image)?];
    for (id, field, slot, table) in [(3, 8, 0, 0x6000), (4, 8, 8, 0x7000), (5, 16, 0, 0x8000),
        (6, 8, 0, 0x9000), (7, 8, 16, 0xa000), (8, 24, 0, 0xb000)] {
        let put = if field == 24 {
            "%after: bv64 = add %end, 8:bv64
             write_mem[bv64, le, align=1] %field, %after"
        } else { "" };
        catalog.push(local(at(id), &format!("
            %obj: bv64 = read_reg[1, bv64]
            %field: bv64 = add %obj, {field}:bv64
            %end: bv64 = read_mem[bv64, le, align=1] %field
            %slot: bv64 = add %end, {slot}:bv64
            %child: bv64 = read_reg[2, bv64]
            write_mem[bv64, le, align=1] %child, {table}:bv64
            write_mem[bv64, le, align=1] %slot, %child
            {put}
            ret"), &image)?);
    }
    for (id, field) in [(10, 8), (11, 16), (12, 8), (13, 24), (14, 32)] {
        let get = if field >= 24 {
            "%slot: bv64 = sub %end, 8:bv64"
        } else {
            "%index: bv64 = read_reg[2, bv64]
             %bit: bv64 = and %index, 1:bv64
             %scaled: bv64 = mul %bit, 8:bv64
             %slot: bv64 = add %end, %scaled"
        };
        let pop = if field >= 24 { "write_mem[bv64, le, align=1] %field, %slot" } else { "" };
        catalog.push(local(at(id), &format!("
            %obj: bv64 = read_reg[1, bv64]
            %field: bv64 = add %obj, {field}:bv64
            %end: bv64 = read_mem[bv64, le, align=1] %field
            {get}
            %child: bv64 = read_mem[bv64, le, align=1] %slot
            {pop}
            %vptr: bv64 = read_mem[bv64, le, align=1] %child
            write_reg[0, bv64] %vptr
            ret"), &image)?);
    }
    // Only method 15 needs the helper's private frame and saved receiver
    // address to exclude a vptr rebind after publishing its child.
    catalog.push(local(at(18), "%sp: bv64 = read_reg[4, bv64]
        %slot: bv64 = sub %sp, 8:bv64
        write_mem[bv64, le, align=1] %slot, 0:bv64
        %self: bv64 = read_reg[1, bv64]
        write_reg[3, bv64] %self
        call 0:bv32, 19:bv64, done
      done:
        %saved: bv64 = read_reg[3, bv64]
        %other: bv64 = add %saved, 16:bv64
        write_mem[bv64, le, align=1] %other, 0:bv64
        ret", &image)?);
    catalog.push(local(at(19), "ret", &image)?);
    for (id, field, table) in [(15, 40, 0xc000), (16, 48, 0xd000), (17, 40, 0xe000)] {
        let after = if id == 15 { "call 0:bv32, 18:bv64, done\ndone:" } else { "" };
        catalog.push(local(at(id), &format!("
            %obj: bv64 = read_reg[1, bv64]
            %field: bv64 = add %obj, {field}:bv64
            %child: bv64 = read_reg[2, bv64]
            write_mem[bv64, le, align=1] %child, {table}:bv64
            write_mem[bv64, le, align=1] %field, %child
            {after}
            ret"), &image)?);
    }
    let prefixes = BTreeMap::new();
    let mut world = test_world(&catalog, &image, &prefixes);
    for (ctor, table, methods) in [(1, 0x4000, vec![3,4,5,7,8,10,11,13,14,15,16]), (2, 0x5000, vec![6,12,17])] {
        let store = &world.bodies[&at(ctor)].0.blocks[0].stores[0];
        let writer = Writer::new(at(ctor), BlockId(0), store).expect("stamp");
        let stamp = Anchor { object: store.address.expect("receiver"), table, writer, conditions: Default::default(), coalesced: false };
        for id in methods { world.members.insert(at(id), Some(vec![stamp])); }
    }
    world.index_heap();
    for (id, expected) in [(10, vec![0x6000, 0x7000]), (11, vec![0x8000]), (12, vec![0x9000]), (13, vec![0xb000]), (14, vec![])] {
        let found = returned(&world, at(id));
        assert!(found.values().all(|proof| proof.container.is_some()));
        assert_eq!(found.into_keys().collect::<Vec<_>>(), expected, "get {id}");
    }
    for (id, field, expected) in [(10, 40, 0xc000), (10, 48, 0xd000), (12, 40, 0xe000)] {
        let query = Demand::new(at(id), At::end(BlockId(0)), Path::new(Base::Entry(RegId(1)))).prepend(0)
            .and_then(|d| d.prepend(field)).expect("child vptr");
        let mut work = Work::new(MAX_SITE_WORK);
        world.providers(query, &mut work).expect("bounded");
        let conditions = work.tables[&expected].conditions;
        assert_eq!(conditions.stack_frame, expected == 0xc000);
        assert_eq!(conditions.open_call_preservation, expected == 0xc000);
        assert_eq!(work.tables.into_keys().collect::<Vec<_>>(), vec![expected]);
    }
    Ok(())
}

#[test]
fn repeated_registration_of_one_table_unions_every_path_premise() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let mut catalog = vec![local(at(1), "%p: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
        write_reg[0, bv64] %p
        ret", &image)?];
    for id in 2..40 {
        catalog.push(local(at(id), "write_mem[bv64, le, align=1] 0x2000:bv64, 0x3000:bv64
            ret", &image)?);
    }
    let prefixes = BTreeMap::new();
    let mut world = test_world(&catalog, &image, &prefixes);
    world.premises = &|a| CodePtrConditions { declared_body: a.pc == 2, proved_receipt: a.pc == 39, ..Default::default() };
    let results = returned(&world, at(1));
    let proof = results[&0x3000];
    assert!(proof.conditions.declared_body && proof.conditions.proved_receipt);
    Ok(())
}

#[test]
fn each_dereference_observes_its_own_latest_overwrite() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let prefixes = BTreeMap::new();
    for (definition, destination) in [
        ("call 0:bv32, 2:bv64, save
          save: %p: bv64 = read_reg[0, bv64]", "0x2000:bv64"),
        ("%p: bv64 = read_reg[1, bv64]
          write_mem[bv64, le, align=1] %p, 0x4000:bv64", "0x2000:bv64"),
        ("%p: bv64 = read_mem[bv64, le, align=1] 0x2010:bv64
          write_mem[bv64, le, align=1] %p, 0x4000:bv64
          %n: bv64 = read_reg[2, bv64]
          %i: bv64 = and %n, 1:bv64
          %scaled: bv64 = mul %i, 8:bv64
          %address: bv64 = add 0x2000:bv64, %scaled", "%address"),
    ] {
        let catalog = [
            local(at(1), &format!("
                {definition}
                write_mem[bv64, le, align=1] {destination}, %p
                jump next
              next:
                %q: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                write_mem[bv64, le, align=1] %p, 0x5000:bv64
                %table: bv64 = read_mem[bv64, le, align=1] %q
                write_mem[bv64, le, align=1] %p, 0x6000:bv64
                write_reg[0, bv64] %table
                ret"), &image)?,
            local(at(2), "%p: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %p, 0x4000:bv64
                write_reg[0, bv64] %p
                ret", &image)?,
        ];
        let world = test_world(&catalog, &image, &prefixes);
        assert_eq!(returned(&world, at(1)).into_keys().collect::<Vec<_>>(), [0x5000], "{definition}");
    }
    Ok(())
}

#[test]
fn a_loop_load_is_not_the_previous_iterations_node() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(at(1), "
        jump again
      again:
        %p: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
        %v: bv64 = read_mem[bv64, le, align=1] %p
        write_mem[bv64, le, align=1] %p, 0x4000:bv64
        %next: bv64 = read_reg[2, bv64]
        write_mem[bv64, le, align=1] 0x2000:bv64, %next
        %b: bv1 = read_reg[8, bv1]
        br_if %b, again, exit
      exit:
        write_reg[0, bv64] %v
        ret", &image)?];
    assert!(returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1)).is_empty());
    Ok(())
}

#[test]
fn publication_retains_address_preservation_and_publisher_frame() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [
        local(at(1), "write_reg[3, bv64] 0x2000:bv64
            %sp: bv64 = read_reg[4, bv64]
            %local: bv64 = sub %sp, 8:bv64
            write_mem[bv64, le, align=1] %local, 0:bv64
            call 0:bv32, 3:bv64, done
          done:
            %g: bv64 = read_reg[3, bv64]
            write_mem[bv64, le, align=1] %g, 0x4000:bv64
            ret", &image)?,
        local(at(2), "%p: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
            write_reg[0, bv64] %p
            ret", &image)?,
    ];
    let proof = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(2))[&0x4000];
    assert!(proof.conditions.open_call_preservation && proof.conditions.stack_frame);
    Ok(())
}

#[test]
fn only_proved_local_and_whole_home_slots_can_be_skipped() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (sp, displacement, private) in [
        ("%allocated", 8, true), ("%allocated", 48, true), ("%allocated", 52, false),
        ("%allocated", 56, false), ("%pivot", 8, false),
    ] {
        let catalog = [local(at(1), &format!("
            %p: bv64 = read_reg[1, bv64]
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            %entry: bv64 = read_reg[4, bv64]
            %allocated: bv64 = sub %entry, 16:bv64
            %pivot: bv64 = read_reg[2, bv64]
            jump commit
          commit:
            write_reg[4, bv64] {sp}
            jump next
          next:
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = add %sp, {displacement}:bv64
            write_mem[bv64, le, align=1] %slot, 0:bv64
            %v: bv64 = read_mem[bv64, le, align=1] %p
            write_reg[0, bv64] %v
            ret"), &image)?];
        let tables = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(tables.contains_key(&0x4000), private, "{sp} + {displacement}");
        if private { assert!(tables[&0x4000].conditions.stack_frame); }
    }
    Ok(())
}

#[test]
fn conflicting_stack_heights_do_not_prove_a_local_slot() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(at(1), "
        %p: bv64 = read_reg[1, bv64]
        write_mem[bv64, le, align=1] %p, 0x4000:bv64
        %entry: bv64 = read_reg[4, bv64]
        %allocated: bv64 = sub %entry, 64:bv64
        %cond: bv1 = read_reg[2, bv1]
        br_if %cond, commit, next
      commit:
        write_reg[4, bv64] %allocated
        jump next
      next:
        %sp: bv64 = read_reg[4, bv64]
        %slot: bv64 = add %sp, 40:bv64
        write_mem[bv64, le, align=1] %slot, 0:bv64
        %v: bv64 = read_mem[bv64, le, align=1] %p
        write_reg[0, bv64] %v
        ret", &image)?];
    assert!(returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1)).is_empty());
    Ok(())
}

#[test]
fn nullable_block_parameter_ignores_the_untaken_argument() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for taken in [0, 1] {
        let item = local(at(1), &format!("
            br_if {taken}:bv1, out(0:bv64), out(0x4000:bv64)
          out(%p: bv64):
            write_reg[0, bv64] %p
            ret"), &image)?;
        let results = item.flow.expect("slice").results;
        assert_eq!(results.iter().any(|r| r.2.base == Base::Static(0x4000)), taken == 0);
    }
    Ok(())
}

#[test]
fn pop_needs_the_same_push_capture_not_a_reload_or_scalar_publication() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (capture, expected) in [("%old", vec![0x4000]), ("%reload", vec![])] {
        let catalog = [
            local(at(1), &format!("
                %child: bv64 = read_reg[2, bv64]
                write_mem[bv64, le, align=1] %child, 0x4000:bv64
                %old: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                write_mem[bv64, le, align=1] 0x2000:bv64, 0x3010:bv64
                write_mem[bv64, le, align=1] %old, %child
                %reload: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                %inc: bv64 = add {capture}, 8:bv64
                write_mem[bv64, le, align=1] 0x2000:bv64, %inc
                ret"), &image)?,
            local(at(2), "
                %end: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                %slot: bv64 = sub %end, 8:bv64
                %child: bv64 = read_mem[bv64, le, align=1] %slot
                write_mem[bv64, le, align=1] 0x2000:bv64, %slot
                %v: bv64 = read_mem[bv64, le, align=1] %child
                write_reg[0, bv64] %v
                ret", &image)?,
            local(at(3), "
                write_mem[bv64, le, align=1] 0x3100:bv64, 0x5000:bv64
                write_mem[bv64, le, align=1] 0x3008:bv64, 0x3100:bv64
                write_mem[bv64, le, align=1] 0x2000:bv64, 0x3010:bv64
                ret", &image)?,
        ];
        let found = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(2));
        assert_eq!(found.into_keys().collect::<Vec<_>>(), expected);
    }
    Ok(())
}

#[test]
fn summary_and_sourced_paths_keep_the_concrete_leaf_installation_in_either_order() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(at(1), "%p: bv64 = read_reg[1, bv64]
        write_mem[bv64, le, align=1] %p, 0x4000:bv64
        ret", &image)?];
    let prefixes = BTreeMap::new();
    let world = test_world(&catalog, &image, &prefixes);
    let store = &world.bodies[&at(1)].0.blocks[0].stores[0];
    let mut summary = Demand::new(at(1), At::end(BlockId(0)), Path::new(Base::Static(0x4000)));
    summary.proof.postcondition = true;
    summary.proof.returned = Some(at(1));
    let mut concrete = summary;
    concrete.proof.postcondition = false;
    concrete.proof.writer = Writer::new(at(1), BlockId(0), store);
    for (first, last) in [(summary, concrete), (concrete, summary)] {
        let mut work = Work::new(MAX_SITE_WORK);
        work.push(last).expect("space");
        world.providers(first, &mut work).expect("bounded");
        let witness = work.tables[&0x4000];
        assert!(witness.installation && witness.postcondition);
        assert_eq!(witness.writer.expect("installation").source, at(2));
    }
    Ok(())
}

#[test]
fn nonterminal_outwrite_reenters_setter_and_supersedes_constructor_child() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let mut catalog = [
        local(at(1), "
            %parent: bv64 = read_reg[1, bv64]
            write_mem[bv64, le, align=1] %parent, 0x4000:bv64
            %field: bv64 = add %parent, 8:bv64
            %old: bv64 = read_reg[8, bv64]
            write_mem[bv64, le, align=1] %old, 0x5000:bv64
            write_mem[bv64, le, align=1] %field, %old
            %new: bv64 = read_reg[2, bv64]
            write_mem[bv64, le, align=1] %new, 0x6000:bv64
            call 0:bv32, 2:bv64, done
          done:
            %child: bv64 = read_mem[bv64, le, align=1] %field
            %v: bv64 = read_mem[bv64, le, align=1] %child
            write_reg[0, bv64] %v
            ret", &image)?,
        local(at(2), "
            %object: bv64 = read_reg[1, bv64]
            %field: bv64 = add %object, 8:bv64
            %child: bv64 = read_reg[2, bv64]
            write_mem[bv64, le, align=1] %field, %child
            ret", &image)?,
        local(at(3), "ret", &image)?,
    ];
    catalog[1].analysis.edit_out_writes().push(crate::OutWrite { register: 1, return_min_bytes: None, offset: 8,
        bits: 64, big_endian: false, value: None, places: vec![], dispatch_table: None });
    let prefixes = BTreeMap::new();
    let mut world = test_world(&catalog, &image, &prefixes);
    let found = returned(&world, at(1));
    assert_eq!(found.keys().copied().collect::<Vec<_>>(), [0x6000]);
    assert!(found[&0x6000].caller.is_none());
    let store = &world.bodies[&at(1)].0.blocks[0].stores[0];
    let writer = Writer::new(at(1), BlockId(0), store).expect("stamp");
    let stamp = Anchor { object: store.address.expect("receiver"), table: 0x4000, writer, conditions: Default::default(), coalesced: false };
    world.members.insert(at(3), Some(vec![stamp]));
    world.anchors.insert(stamp.table, Some(vec![stamp]));
    let d = Demand::new(at(3), At::end(BlockId(0)), stamp.object).prepend(0)
        .and_then(|d| d.prepend(8)).expect("child vptr");
    let mut work = Work::new(MAX_SITE_WORK);
    world.providers(d, &mut work).expect("bounded");
    assert_eq!(work.tables.into_keys().collect::<Vec<_>>(), [0x6000]);
    Ok(())
}

#[test]
fn initialized_pointer_chain_is_attributed_but_a_constant_alone_is_not() -> Result<(), String> {
    let head = 0x3000u64.to_le_bytes();
    let table = 0x4000u64.to_le_bytes();
    let data = [(0x2000, head.as_slice())];
    let ro = [(0x3000, table.as_slice())];
    let image = ReadOnlyImage::new(&ro)?;
    let initial = ReadOnlyImage::new(&data)?;
    let catalog = [
        local(at(1), "%p: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
            %v: bv64 = read_mem[bv64, le, align=1] %p
            write_reg[0, bv64] %v
            ret", &image)?,
        local(at(2), "write_reg[0, bv64] 0x4000:bv64
            ret", &image)?,
    ];
    let prefixes = BTreeMap::new();
    let mut world = test_world(&catalog, &image, &prefixes);
    world.initial = Some(&initial);
    let chain = returned(&world, at(1))[&0x4000];
    assert!(chain.attributed() && chain.conditions.initial_data_section && chain.writer.is_none());
    assert!(!returned(&world, at(2))[&0x4000].attributed());
    Ok(())
}

#[test]
fn setter_payload_is_dereferenced_after_return_not_inside_the_setter() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (p, payload, expected) in [
        ("%p", "%arg", vec![0x5000]),
        ("0x3000:bv64", "0x3000:bv64", vec![0x5000]),
        ("%p", "%local", vec![]),
    ] {
        let catalog = [
            local(at(1), &format!("
                %parent: bv64 = read_reg[1, bv64]
                %p: bv64 = read_reg[2, bv64]
                %field: bv64 = add %parent, 8:bv64
                call 0:bv32, 2:bv64, next
              next:
                write_mem[bv64, le, align=1] {p}, 0x5000:bv64
                %q: bv64 = read_mem[bv64, le, align=1] %field
                %vptr: bv64 = read_mem[bv64, le, align=1] %q
                write_reg[0, bv64] %vptr
                ret"), &image)?,
            local(at(2), &format!("
                %o: bv64 = read_reg[1, bv64]
                %arg: bv64 = read_reg[2, bv64]
                %local: bv64 = read_mem[bv64, le, align=1] 0x3100:bv64
                write_mem[bv64, le, align=1] {payload}, 0x4000:bv64
                %field: bv64 = add %o, 8:bv64
                write_mem[bv64, le, align=1] %field, {payload}
                ret"), &image)?,
        ];
        let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(got.into_keys().collect::<Vec<_>>(), expected, "{payload}");
    }
    Ok(())
}

#[test]
fn shared_constructor_exit_does_not_mix_child_and_stamp_from_opposite_arms() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (end, suffix, expected) in [("ret", "", vec![0x5000]),
        ("jump exit", "exit: ret", vec![]),
        ("jump exit", "exit: write_mem[bv8, le, align=1] %p, 0:bv8\nret", vec![])] {
        let catalog = [
            local(at(1), &format!("
                %o: bv64 = read_reg[1, bv64]
                %p: bv64 = read_reg[2, bv64]
                %q: bv64 = read_reg[8, bv64]
                %flag: bv1 = read_reg[9, bv1]
                write_mem[bv64, le, align=1] %o, 0x4000:bv64
                %child: bv64 = add %o, 8:bv64
                br_if %flag, left, right
              left:
                write_mem[bv64, le, align=1] %p, 0x5000:bv64
                write_mem[bv64, le, align=1] %child, %p
                {end}
              right:
                write_mem[bv64, le, align=1] %p, 0x6000:bv64
                write_mem[bv64, le, align=1] %q, 0x5000:bv64
                write_mem[bv64, le, align=1] %child, %q
                {end}
                {suffix}"), &image)?,
            local(at(2), "ret", &image)?,
        ];
        let prefixes = BTreeMap::new();
        let mut world = test_world(&catalog, &image, &prefixes);
        let store = &world.bodies[&at(1)].0.blocks[0].stores[0];
        let writer = Writer::new(at(1), BlockId(0), store).expect("stamp");
        let stamp = Anchor { object: store.address.expect("receiver"), table: 0x4000, writer, conditions: Default::default(), coalesced: false };
        world.members.insert(at(2), Some(vec![stamp]));
        world.anchors.insert(stamp.table, Some(vec![stamp]));
        let d = Demand::new(at(2), At::end(BlockId(0)), stamp.object)
            .prepend(0).and_then(|d| d.prepend(8)).expect("child vptr");
        let mut work = Work::new(MAX_SITE_WORK);
        world.providers(d, &mut work).expect("bounded");
        assert_eq!(work.tables.into_keys().collect::<Vec<_>>(), expected);
    }
    Ok(())
}

#[test]
fn indexed_end_publication_cannot_supply_a_cursor_pop_without_a_push() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(at(1), "
        %i: bv64 = read_reg[2, bv64]
        %bit: bv64 = and %i, 1:bv64
        %stride: bv64 = mul %bit, 8:bv64
        %cell: bv64 = add 0x2000:bv64, %stride
        write_mem[bv64, le, align=1] 0x3100:bv64, 0x5000:bv64
        write_mem[bv64, le, align=1] 0x3008:bv64, 0x3100:bv64
        write_mem[bv64, le, align=1] %cell, 0x3010:bv64
        %end: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
        %slot: bv64 = sub %end, 8:bv64
        %item: bv64 = read_mem[bv64, le, align=1] %slot
        write_mem[bv64, le, align=1] 0x2000:bv64, %slot
        %vptr: bv64 = read_mem[bv64, le, align=1] %item
        write_reg[0, bv64] %vptr
        ret", &image)?];
    assert!(returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1)).is_empty());
    Ok(())
}

#[test]
fn deferred_dereference_cannot_rebind_a_previous_iterations_capture() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for split in ["", "jump publish\npublish:"] {
        let catalog = [local(at(1), &format!("
            jump again
          again:
            %q: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
            %p: bv64 = read_mem[bv64, le, align=1] 0x2010:bv64
            write_mem[bv64, le, align=1] %p, 0x5000:bv64
            {split}
            write_mem[bv64, le, align=1] 0x2000:bv64, %p
            %next: bv64 = read_mem[bv64, le, align=1] 0x2020:bv64
            write_mem[bv64, le, align=1] 0x2010:bv64, %next
            %v: bv64 = read_mem[bv64, le, align=1] %q
            write_mem[bv64, le, align=1] %p, 0x6000:bv64
            %cond: bv1 = read_reg[8, bv1]
            br_if %cond, again, exit
          exit:
            write_reg[0, bv64] %v
            ret"), &image)?];
        let found = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert!(!found.contains_key(&0x5000));
    }
    Ok(())
}

#[test]
fn escaped_stack_slot_may_alias_a_returned_object() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for exposure in ["write_reg[1, bv64] %slot",
        "write_mem[bv64, le, align=1] 0x3000:bv64, %slot",
        "jump publish(%slot)\npublish(%arg: bv64): write_reg[1, bv64] %arg"] {
        let catalog = [local(at(1), &format!("
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %sp, 16:bv64
            {exposure}
            call 0:bv32, 2:bv64, after
          after:
            %p: bv64 = read_reg[0, bv64]
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            write_mem[bv64, le, align=1] %slot, 0x5000:bv64
            %v: bv64 = read_mem[bv64, le, align=1] %p
            write_reg[0, bv64] %v
            ret"), &image)?];
        assert!(returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1)).is_empty());
    }
    Ok(())
}

#[test]
fn direct_global_overwrite_supersedes_writable_initial_contents() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let bytes = 0x4000u64.to_le_bytes();
    let spans = [(0x2000, bytes.as_slice())];
    let data = ReadOnlyImage::new(&spans)?;
    for (store, expected) in [
        ("write_mem[bv64, le, align=1] 0x2000:bv64, 0x5000:bv64", vec![0x5000]),
        ("write_mem[bv8, le, align=1] 0x2007:bv64, 0:bv8", vec![]),
        ("write_mem[bv8, le, align=1] 0x2008:bv64, 0:bv8", vec![0x4000]),
    ] {
        let catalog = [
            local(at(1), "call 0:bv32, 2:bv64, next
              next:
                %v: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                write_reg[0, bv64] %v
                ret", &image)?,
            local(at(2), &format!("{store}\nret"), &image)?,
        ];
        let prefixes = BTreeMap::new();
        let mut world = test_world(&catalog, &image, &prefixes);
        world.initial = Some(&data);
        assert_eq!(returned(&world, at(1)).into_keys().collect::<Vec<_>>(), expected);
    }
    Ok(())
}

#[test]
fn shared_child_store_cannot_mix_distinct_parent_stamps() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(at(1), "
        %o: bv64 = read_reg[1, bv64]
        %p: bv64 = read_reg[2, bv64]
        %flag: bv1 = read_reg[9, bv1]
        br_if %flag, left, right
      left:
        write_mem[bv64, le, align=1] %o, 0x4000:bv64
        write_mem[bv64, le, align=1] %p, 0x5000:bv64
        jump publish
      right:
        write_mem[bv64, le, align=1] %o, 0x6000:bv64
        write_mem[bv64, le, align=1] %p, 0x7000:bv64
        jump publish
      publish:
        %child: bv64 = add %o, 8:bv64
        write_mem[bv64, le, align=1] %child, %p
        ret", &image)?, local(at(2), "ret", &image)?];
    let prefixes = BTreeMap::new();
    let mut world = test_world(&catalog, &image, &prefixes);
    let store = &world.bodies[&at(1)].0.blocks[1].stores[0];
    let writer = Writer::new(at(1), BlockId(1), store).expect("left stamp");
    let stamp = Anchor { object: store.address.expect("receiver"), table: 0x4000, writer, conditions: Default::default(), coalesced: false };
    world.members.insert(at(2), Some(vec![stamp]));
    world.anchors.insert(stamp.table, Some(vec![stamp]));
    let d = Demand::new(at(2), At::end(BlockId(0)), stamp.object)
        .prepend(0).and_then(|d| d.prepend(8)).expect("child vptr");
    let mut work = Work::new(MAX_SITE_WORK);
    world.providers(d, &mut work).expect("bounded");
    assert!(work.tables.is_empty());
    Ok(())
}

#[test]
fn aliased_static_and_argument_writes_cannot_be_probed_independently() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (arg, expected) in [(0x2000, vec![]), (0x1ffc, vec![]), (0x2008, vec![0x4000])] {
        let catalog = [
            local(at(1), &format!("write_reg[1, bv64] {arg}:bv64
                call 0:bv32, 2:bv64, after
              after:
                %v: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                write_reg[0, bv64] %v
                ret"), &image)?,
            local(at(2), "%p: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] 0x2000:bv64, 0x4000:bv64
                write_mem[bv64, le, align=1] %p, 0x5000:bv64
                ret", &image)?,
        ];
        let found = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(found.into_keys().collect::<Vec<_>>(), expected, "arg={arg:#x}");
    }
    Ok(())
}

#[test]
fn previous_iterations_setter_cannot_replay_with_current_payload() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for cell in ["%o", "0x2000:bv64"] {
        let catalog = [
            local(at(1), &format!("
                %o: bv64 = read_reg[1, bv64]
                jump again
              again:
                %q: bv64 = read_mem[bv64, le, align=1] {cell}
                %p: bv64 = read_mem[bv64, le, align=1] 0x3000:bv64
                write_reg[1, bv64] %o
                write_reg[2, bv64] %p
                call 0:bv32, 2:bv64, after
              after:
                write_mem[bv64, le, align=1] %p, 0x4000:bv64
                %v: bv64 = read_mem[bv64, le, align=1] %q
                write_mem[bv64, le, align=1] %p, 0x5000:bv64
                %cond: bv1 = read_reg[8, bv1]
                br_if %cond, again, exit
              exit:
                write_reg[0, bv64] %v
                ret"), &image)?,
            local(at(2), &format!("
                %o: bv64 = read_reg[1, bv64]
                %p: bv64 = read_reg[2, bv64]
                write_mem[bv64, le, align=1] {cell}, %p
                ret"), &image)?,
        ];
        let found = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert!(!found.contains_key(&0x4000), "{cell}");
    }
    Ok(())
}

#[test]
fn multi_exit_setter_cannot_replay_the_other_return_arm() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [
        local(at(1), "%o: bv64 = read_reg[1, bv64]
            call 0:bv32, 2:bv64, after
          after:
            %child: bv64 = read_mem[bv64, le, align=1] %o
            %v: bv64 = read_mem[bv64, le, align=1] %child
            write_reg[0, bv64] %v
            ret", &image)?,
        local(at(2), "%o: bv64 = read_reg[1, bv64]
            %p: bv64 = read_reg[2, bv64]
            %q: bv64 = read_reg[8, bv64]
            %cond: bv1 = read_reg[9, bv1]
            br_if %cond, left, right
          left:
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            write_mem[bv64, le, align=1] %q, 0x5000:bv64
            write_mem[bv64, le, align=1] %o, %p
            ret
          right:
            write_mem[bv64, le, align=1] %p, 0x5000:bv64
            write_mem[bv64, le, align=1] %q, 0x4000:bv64
            write_mem[bv64, le, align=1] %o, %q
            ret", &image)?,
    ];
    assert!(returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1)).is_empty());
    Ok(())
}

#[test]
fn outgoing_home_can_alias_a_returned_pointer_without_explicit_escape() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    // Call SP = -72; after return adjustment the exposed interval is [-64,-32).
    for (distance, private) in [(72, true), (68, false), (64, false), (36, false), (32, true)] {
        let catalog = [local(at(1), &format!("
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %sp, {distance}:bv64
            %callsp: bv64 = sub %sp, 72:bv64
            write_reg[4, bv64] %callsp
            call 0:bv32, 2:bv64, after
          after:
            %p: bv64 = read_reg[0, bv64]
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            write_mem[bv64, le, align=1] %slot, 0x5000:bv64
            %v: bv64 = read_mem[bv64, le, align=1] %p
            write_reg[0, bv64] %v
            ret"), &image)?];
        let found = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(found.contains_key(&0x4000), private, "distance={distance}");
    }
    Ok(())
}

#[test]
fn wrapper_cannot_hide_a_global_overwrite_from_initialized_data() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let bytes = 0x4000u64.to_le_bytes();
    let spans = [(0x2000, bytes.as_slice())];
    let data = ReadOnlyImage::new(&spans)?;
    for (store, expected) in [
        ("write_mem[bv64, le, align=1] 0x2000:bv64, 0x5000:bv64", vec![0x5000]),
        ("write_mem[bv8, le, align=1] 0x2007:bv64, 0:bv8", vec![]),
        ("write_mem[bv8, le, align=1] 0x2008:bv64, 0:bv8", vec![0x4000]),
        ("call 0:bv32, 4:bv64, done\ndone:", vec![]),
        ("%arg: bv64 = read_reg[1, bv64]\nwrite_mem[bv64, le, align=1] %arg, 0x5000:bv64", vec![0x5000]),
    ] {
        let catalog = [
            local(at(1), "call 0:bv32, 2:bv64, after
              after:
                %v: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                write_reg[0, bv64] %v
                ret", &image)?,
            local(at(2), "write_reg[1, bv64] 0x2000:bv64\ncall 0:bv32, 3:bv64, done\ndone: ret", &image)?,
            local(at(3), &format!("{store}\nret"), &image)?,
        ];
        let prefixes = BTreeMap::new();
        let mut world = test_world(&catalog, &image, &prefixes);
        world.initial = Some(&data);
        assert_eq!(returned(&world, at(1)).into_keys().collect::<Vec<_>>(), expected);
    }
    Ok(())
}

#[test]
fn returned_argument_cannot_ignore_an_aliasing_writer() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (other, expected) in [("0x2000:bv64", vec![]), ("%q", vec![]), ("0x2008:bv64", vec![0x4000])] {
        let mut catalog = [
            local(at(1), "write_reg[1, bv64] 0x2000:bv64
                write_reg[2, bv64] 0x2000:bv64
                call 0:bv32, 2:bv64, after
              after:
                %p: bv64 = read_reg[0, bv64]
                %v: bv64 = read_mem[bv64, le, align=1] %p
                write_reg[0, bv64] %v
                ret", &image)?,
            local(at(2), &format!("%p: bv64 = read_reg[1, bv64]
                %q: bv64 = read_reg[2, bv64]
                write_mem[bv64, le, align=1] %p, 0x4000:bv64
                write_mem[bv64, le, align=1] {other}, 0x5000:bv64
                write_reg[0, bv64] %p
                ret"), &image)?,
        ];
        for summarized in [false, true] {
            if summarized {
                returns_first_argument(&mut catalog[1]);
            }
            let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
            assert_eq!(got.into_keys().collect::<Vec<_>>(), expected, "{other}, summary={summarized}");
        }
    }
    Ok(())
}

#[test]
fn constructor_setter_with_two_writing_arguments_cannot_select_the_first() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [
        local(at(1), "%o: bv64 = read_reg[1, bv64]
            %x: bv64 = read_reg[8, bv64]
            write_mem[bv64, le, align=1] %o, 0x4000:bv64
            write_mem[bv64, le, align=1] %x, 0x5000:bv64
            write_reg[2, bv64] %o
            call 0:bv32, 2:bv64, after
          after: ret", &image)?,
        local(at(2), "%a: bv64 = read_reg[1, bv64]
            %b: bv64 = read_reg[2, bv64]
            %x: bv64 = read_reg[8, bv64]
            %y: bv64 = read_reg[9, bv64]
            %left: bv64 = add %a, 8:bv64
            %right: bv64 = add %b, 8:bv64
            write_mem[bv64, le, align=1] %left, %x
            write_mem[bv64, le, align=1] %right, %y
            ret", &image)?,
        local(at(3), "ret", &image)?,
    ];
    let prefixes = BTreeMap::new();
    let mut world = test_world(&catalog, &image, &prefixes);
    let store = &world.bodies[&at(1)].0.blocks[0].stores[0];
    let writer = Writer::new(at(1), BlockId(0), store).expect("stamp");
    let stamp = Anchor { object: store.address.expect("receiver"), table: 0x4000, writer, conditions: Default::default(), coalesced: false };
    world.members.insert(at(3), Some(vec![stamp]));
    world.anchors.insert(stamp.table, Some(vec![stamp]));
    let d = Demand::new(at(3), At::end(BlockId(0)), stamp.object)
        .prepend(0).and_then(|d| d.prepend(8)).expect("child vptr");
    let mut work = Work::new(MAX_SITE_WORK);
    world.providers(d, &mut work).expect("bounded");
    assert!(work.tables.is_empty());
    Ok(())
}

fn after_global_wrapper(wrapper: &str, mut catalog: Vec<JoinedEntry>, cell: u64) -> Result<Vec<u64>, String> {
    let image = ReadOnlyImage::new(&[])?;
    let bytes = 0x4000u64.to_le_bytes();
    let spans = [(cell, bytes.as_slice())];
    let data = ReadOnlyImage::new(&spans)?;
    catalog.push(local(at(1), &format!("call 0:bv32, 2:bv64, after
          after:
            %v: bv64 = read_mem[bv64, le, align=1] {cell}:bv64
            write_reg[0, bv64] %v
            ret"), &image)?);
    catalog.push(local(at(2), wrapper, &image)?);
    let prefixes = BTreeMap::new();
    let mut world = test_world(&catalog, &image, &prefixes);
    world.initial = Some(&data);
    Ok(returned(&world, at(1)).into_keys().collect())
}

#[test]
fn forwarded_argument_write_binds_to_the_outer_static_actual() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let wrapper = "write_reg[1, bv64] 0x2000:bv64\ncall 0:bv32, 3:bv64, done\ndone: ret";
    for (store, expected) in [("write_mem[bv128, le, align=1] %arg, 0:bv128", vec![]),
        ("write_mem[bv64, le, align=1] %arg, 0x5000:bv64", vec![0x5000])] {
        let providers = vec![
            local(at(3), "%p: bv64 = read_reg[1, bv64]
                %field: bv64 = add %p, 8:bv64
                write_reg[2, bv64] %field
                call 0:bv32, 4:bv64, done
              done: ret", &image)?,
            local(at(4), &format!("%arg: bv64 = read_reg[2, bv64]\n{store}\nret"), &image)?,
        ];
        assert_eq!(after_global_wrapper(wrapper, providers, 0x2008)?, expected);
    }
    Ok(())
}

#[test]
fn indexed_static_store_exposes_the_last_element_but_not_its_neighbor() -> Result<(), String> {
    let wrapper = "%i: bv64 = read_reg[2, bv64]
        %bit: bv64 = and %i, 1:bv64
        %stride: bv64 = mul %bit, 8:bv64
        %cell: bv64 = add 0x2000:bv64, %stride
        write_mem[bv64, le, align=1] %cell, 0x5000:bv64
        ret";
    assert!(after_global_wrapper(wrapper, vec![], 0x2008)?.is_empty());
    assert_eq!(after_global_wrapper(wrapper, vec![], 0x2010)?, [0x4000]);
    Ok(())
}

fn returns_first_argument(item: &mut JoinedEntry) {
    item.analysis.edit_transfers().return_origins.push(crate::ReturnOrigin { register: 0, places: vec![crate::ReturnPlace {
        root: PlaceRoot::EntryRegister, register: 1, offset: 0, base: 0, word: 0, stride: 0,
        loaded_bits: 0, through: None, inner: vec![], bounds: None,
    }] });
}

#[test]
fn static_return_normalization_includes_every_exit_premise() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let direct = "write_reg[0, bv64] 0x2000:bv64";
    let saved = "%saved: bv64 = read_reg[3, bv64]\nwrite_reg[0, bv64] %saved";
    for (first, second, conditional) in [(direct, direct, false), (direct, saved, true), (saved, direct, true)] {
        let catalog = [
            local(at(1), "call 0:bv32, 2:bv64, after
              after:
                %q: bv64 = read_reg[0, bv64]
                write_mem[bv64, le, align=1] 0x2000:bv64, 0x4000:bv64
                %v: bv64 = read_mem[bv64, le, align=1] %q
                write_reg[0, bv64] %v
                ret", &image)?,
            local(at(2), &format!("write_reg[3, bv64] 0x2000:bv64
                call 0:bv32, 3:bv64, choose
              choose:
                %cond: bv1 = read_reg[19, bv1]
                br_if %cond, first, second
              first: {first}
                ret
              second: {second}
                ret"), &image)?,
        ];
        let proof = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1))[&0x4000];
        assert_eq!(proof.conditions.open_call_preservation, conditional, "{first}; {second}");
    }
    Ok(())
}

#[test]
fn returned_static_address_cannot_hide_a_write_through_an_argument() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (arg, overwrite, expected) in [(0x2000, "", vec![]), (0x2008, "", vec![0x4000]),
        (0x2008, "write_mem[bv64, le, align=1] 0x2000:bv64, 0x6000:bv64", vec![0x6000]),
        (0x2008, "write_mem[bv8, le, align=1] 0x2007:bv64, 0:bv8", vec![])] {
        let catalog = [
            local(at(1), &format!("write_reg[1, bv64] {arg}:bv64
                call 0:bv32, 2:bv64, after
              after:
                %q: bv64 = read_reg[0, bv64]
                {overwrite}
                %v: bv64 = read_mem[bv64, le, align=1] %q
                write_reg[0, bv64] %v
                ret"), &image)?,
            local(at(2), "%p: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] 0x2000:bv64, 0x4000:bv64
                write_mem[bv64, le, align=1] %p, 0x5000:bv64
                write_reg[0, bv64] 0x2000:bv64
                ret", &image)?,
        ];
        let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(got.into_keys().collect::<Vec<_>>(), expected);
    }
    Ok(())
}

#[test]
fn wrapping_static_actual_is_unknown_on_32_bit_direct_and_forwarded_edges() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [
        local(at(1), "write_reg[1, bv64] 0xf2000000:bv64\ncall 0:bv32, 2:bv64, done\ndone: ret", &image)?,
        local(at(2), "%p: bv64 = read_reg[1, bv64]
            %slot: bv64 = add %p, 0x10000000:bv64
            write_mem[bv32, le, align=1] %slot, 0:bv32
            ret", &image)?,
    ];
    let prefixes = BTreeMap::new();
    let mut world = test_world(&catalog, &image, &prefixes);
    let call = &world.bodies[&at(1)].0.blocks[0];
    let actual = call.argument(RegId(1)).expect("static actual");
    let span = Span::scalar(0x10000000, 32);
    for width in [Width::B32, Width::B64] {
        world.width = width;
        let (_, bound) = bind_span(span, actual, width).expect("static binding");
        assert_eq!(bound.is_none(), width == Width::B32);
        let probe = world.coordinate(call, Base::Static(0x02000000), 0, &mut Work::new(MAX_SITE_WORK));
        assert!(matches!((width, probe), (Width::B32, Some(Probe::Conflict)) | (Width::B64, Some(Probe::Clear))));
    }
    Ok(())
}

#[test]
fn exact_return_alias_observes_caller_writes_after_the_setter() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (later, expected) in [("", vec![0x4000]),
        ("write_mem[bv64, le, align=1] %p, 0x5000:bv64", vec![0x5000]),
        ("write_mem[bv8, le, align=1] %p, 0:bv8", vec![])] {
        let mut catalog = [
            local(at(1), &format!("%p: bv64 = read_reg[1, bv64]
                call 0:bv32, 2:bv64, after
              after:
                %q: bv64 = read_reg[0, bv64]
                {later}
                %v: bv64 = read_mem[bv64, le, align=1] %q
                write_reg[0, bv64] %v
                ret"), &image)?,
            local(at(2), "%arg: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %arg, 0x4000:bv64
                write_reg[0, bv64] %arg
                ret", &image)?,
        ];
        returns_first_argument(&mut catalog[1]);
        let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(got.into_keys().collect::<Vec<_>>(), expected, "{later}");
    }
    Ok(())
}

#[test]
fn wide_constructor_does_not_self_conflict_past_write_cap() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let mut fields = String::new();
    for i in 1..=40 {
        let off = i * 8;
        fields.push_str(&format!("%f{i}: bv64 = add %arg, {off}:bv64\nwrite_mem[bv64, le, align=1] %f{i}, 0:bv64\n"));
    }
    let catalog = [
        local(at(1), "%p: bv64 = read_reg[1, bv64]
            write_reg[1, bv64] %p
            call 0:bv32, 2:bv64, after
          after:
            %q: bv64 = read_reg[0, bv64]
            %v: bv64 = read_mem[bv64, le, align=1] %q
            write_reg[0, bv64] %v
            ret", &image)?,
        local(at(2), &format!("%arg: bv64 = read_reg[1, bv64]
            write_mem[bv64, le, align=1] %arg, 0x4000:bv64
            {fields}
            write_reg[0, bv64] %arg
            ret"), &image)?,
    ];
    let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
    assert_eq!(got.into_keys().collect::<Vec<_>>(), vec![0x4000]);
    Ok(())
}

#[test]
fn affine_frame_after_call_corroborates_dispatch_only_with_preservation() -> Result<(), String> {
    let owner = at(0x100);
    let target = at(0x200);
    let bytes = target.pc.to_le_bytes().repeat(2);
    let spans = [(0x4000, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    for (receiver, extra, guarded) in [
        ("%p", "", false),
        ("%restored", "", true),
        ("%p", "write_mem[bv64, le, align=1] %fp, 0:bv64", true),
    ] {
        let catalog = [local(owner, &format!("
            %p: bv64 = read_reg[1, bv64]
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %sp, 16:bv64
            %push: bv64 = sub %sp, 80:bv64
            write_reg[4, bv64] %push
            write_reg[5, bv64] %slot
            write_mem[bv64, le, align=1] %slot, %p
            call 0:bv32, 0x300:bv64, after
          after:
            %fp: bv64 = read_reg[5, bv64]
            %restored: bv64 = read_mem[bv64, le, align=1] %fp
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            {extra}
            %table: bv64 = read_mem[bv64, le, align=1] {receiver}
            %method: bv64 = read_mem[bv64, le, align=1] %table
            call 0:bv32, %method, done
          done: ret"), &image)?];
        let mut reader = collected();
        let id = BlockId(1);
        reader.sources.insert(id, owner.into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block: id, transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        reader.facts.table_stores.push((Site::Inst(id, 2), 0x4000));
        let items = BTreeMap::from([(owner, reader), (target, collected())]);
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None,
            &|_| Default::default(), Transport::default());
        let row = &joined.records[&owner][0];
        assert_eq!(row.completeness, Completeness::Corroborated);
        assert_eq!(row.targets, [target.into()]);
        assert!(row.evidence.conditions.stack_frame);
        assert_eq!(row.evidence.conditions.open_call_preservation, guarded);
    }
    Ok(())
}

#[test]
fn private_reload_requires_an_intact_word_before_escape() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (write, ok) in [
        ("write_mem[bv32, le, align=1] %other, 0:bv32", true),
        ("write_mem[bv8, le, align=1] %edge, 0:bv8", false),
        ("write_mem[bv128, le, align=1] %wide, 0:bv128", false),
        ("write_reg[1, bv64] %other\ncall 0:bv32, 99:bv64, next\nnext:", false),
    ] {
        let item = local(at(1), &format!("
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = add %sp, 16:bv64
            %other: bv64 = sub %sp, 16:bv64
            %wide: bv64 = add %sp, 8:bv64
            %edge: bv64 = add %sp, 23:bv64
            %call: bv64 = sub %sp, 72:bv64
            write_reg[4, bv64] %call
            write_mem[bv64, le, align=1] %slot, 0x4000:bv64
            jump relay(%slot)
          relay(%copy: bv64):
            {write}
            %p: bv64 = read_mem[bv64, le, align=1] %copy
            write_reg[0, bv64] %p
            write_reg[1, bv64] %other
            ret"), &image)?;
        let result = item.flow.as_ref().expect("slice").results.iter().find(|(_, r, _)| *r == RegId(0));
        assert_eq!(result.map(|(_, _, v)| (v.base, v.conditions.stack_frame)), ok.then_some((Base::Static(0x4000), true)), "{write}");
    }
    Ok(())
}

#[test]
fn loop_cursor_keeps_all_published_elements_of_the_same_stride() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (op, clear, expected) in [
        ("add", 128, vec![0x4000, 0x5000]),
        ("sub", 128, vec![0x4000, 0x6000]),
        ("add", 16, vec![]),
        ("sub", -8, vec![]),
        ("add", 7, vec![]),
        ("sub", -1, vec![]),
    ] {
        let catalog = [
            local(at(1), "
                %p: bv64 = read_reg[1, bv64]
                %q: bv64 = read_reg[2, bv64]
                %base: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                %slot: bv64 = add %base, 16:bv64
                write_mem[bv64, le, align=1] %p, 0x4000:bv64
                write_mem[bv64, le, align=1] %base, %p
                write_mem[bv64, le, align=1] %q, 0x5000:bv64
                write_mem[bv64, le, align=1] %slot, %q
                %r: bv64 = read_reg[8, bv64]
                %prior: bv64 = sub %base, 8:bv64
                write_mem[bv64, le, align=1] %r, 0x6000:bv64
                write_mem[bv64, le, align=1] %prior, %r
                ret", &image)?,
            local(at(2), &format!("
                %start: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                {local_write}
                write_reg[1, bv64] %start
                call 0:bv32, 3:bv64, begin
              begin:
                jump scan(%start)
              scan(%p: bv64):
                %element: bv64 = read_mem[bv64, le, align=1] %p
                %table: bv64 = read_mem[bv64, le, align=1] %element
                %advance: bv64 = {op} %p, 8:bv64
                %again: bv1 = read_reg[8, bv1]
                br_if %again, scan(%advance), done
              done:
                write_reg[0, bv64] %table
                ret", local_write = match clear {
                    7 => "%edge: bv64 = add %start, 7:bv64\nwrite_mem[bv8, le, align=1] %edge, 0:bv8",
                    -1 => "%edge: bv64 = sub %start, 1:bv64\nwrite_mem[bv8, le, align=1] %edge, 0:bv8",
                    _ => "",
                }), &image)?,
            local(at(3), &format!("
                %p: bv64 = read_reg[1, bv64]
                %slot: bv64 = add %p, {}:bv64
                write_mem[bv64, le, align=1] %slot, 0:bv64
                ret", if matches!(clear, 7 | -1) { 128 } else { clear as i64 as u64 }), &image)?,
        ];
        let found = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(2));
        assert_eq!(found.into_keys().collect::<Vec<_>>(), expected, "{op} clear {clear}");
    }
    Ok(())
}

#[test]
fn registered_descriptor_lookup_requires_the_same_cell() -> Result<(), String> {
    let words = [0u64, 0x100].map(u64::to_le_bytes).concat();
    let spans = [(0x4000, words.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let alternative = "%flag: bv1 = read_reg[9, bv1]
                br_if %flag, install, registered
              install:
                %receiver: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %receiver, 0x4000:bv64
                %other: bv64 = read_mem[bv64, le, align=1] %receiver
                write_reg[0, bv64] %other
                ret
              registered:";
    let cases = [
        (0x2000, "", "", "", true),
        (0x2010, "", "", "", false),
        (0x2000, alternative, "", "", true),
        (0x2010, alternative, "", "", false),
        (0x2000, "", "write_mem[bv64, le, align=1] %address, 0:bv64", "", false),
        (0x2000, "", "write_mem[bv8, le, align=1] 0x400f:bv64, 0:bv8", "", false),
        (0x2000, "", "write_mem[bv8, le, align=1] 0x4010:bv64, 0:bv8", "", true),
        (0x2000, "", "", "write_mem[bv64, le, align=1] %address, 0:bv64", true),
    ];
    for (destination, (cell, branch, before, after, expected)) in ["0x2000:bv64", "%registry"]
        .into_iter().flat_map(|destination| cases.map(|case| (destination, case))) {
        let catalog = [
            local(at(1), &format!("
                %unrelated: bv64 = read_reg[8, bv64]
                write_reg[1, bv64] 0x4000:bv64
                write_reg[2, bv64] 0x2000:bv64
                call 0:bv32, 2:bv64, lookup
              lookup:
                write_reg[1, bv64] %unrelated
                call 0:bv32, 3:bv64, use
              use:
                %desc: bv64 = read_reg[0, bv64]
                %address: bv64 = add %desc, 8:bv64
                {before}
                %callback: bv64 = read_mem[bv64, le, align=1] %address
                {after}
                call 0:bv32, %callback, done
              done: ret"), &image)?,
            local(at(2), &format!("%p: bv64 = read_reg[1, bv64]
                %registry: bv64 = read_reg[2, bv64]
                write_mem[bv64, le, align=1] {destination}, %p
                ret"), &image)?,
            local(at(3), &format!("{branch}
                %p: bv64 = read_mem[bv64, le, align=1] {cell}:bv64
                write_reg[0, bv64] %p
                ret"), &image)?,
        ];
        let mut reader = collected();
        let block = BlockId(2);
        reader.sources.insert(block, at(1).into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(ContextId(0))),
            conditions: Default::default(), extension: None, origin: None });
        let items = BTreeMap::from([(at(1), reader), (at(0x100), collected())]);
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(), Transport::default());
        let row = &joined.records[&at(1)][0];
        if expected {
            assert_eq!(row.completeness, Completeness::Corroborated, "{branch} {before} {after}");
            assert_eq!(row.targets, [at(0x100).into()]);
        } else {
            assert_eq!(row.completeness, Completeness::Open, "{branch} {before} {after}");
            assert!(row.targets.is_empty());
            if !before.is_empty() {
                let loss = FlowLoss::for_site(row, &joined.losses[&at(1)]).expect("overwrite diagnostic");
                assert_eq!(loss.blocker, Blocker::CallbackSlotOverwrite);
                assert_eq!(loss.field, Some(8));
                assert!(loss.publications > 0 && loss.store.is_some());
            }
        }
    }
    Ok(())
}

#[test]
fn result_publication_before_a_shared_exit_keeps_sibling_fields_distinct() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let indirect = "%callback: bv64 = read_reg[9, bv64]\ncall 0:bv32, %callback, next\nnext:";
    let unavailable = "call 0:bv32, 77:bv64, next\nnext:";
    for (field, offset, displacement, prefix, payload, suffix, expected) in [
        (8, 16, 0, "", "%p", "", vec![0x5000]),
        (8, 15, 0, "", "%p", "", vec![]),
        (8, 16, 16, "", "%p", "", vec![0x6000]),
        (8, 16, 16, "", "%p", "%v: bv64 = add %p, 16:bv64\nwrite_mem[bv8, le, align=1] %v, 0:bv8", vec![]),
        (8, 16, 0, "", "%p", indirect, vec![]),
        (8, 16, 0, "", "%p", unavailable, vec![]),
        (8, 16, 0, indirect, "%p", "", vec![]),
        (8, 16, 0, unavailable, "%p", "", vec![]),
        (4, 16, 0, "", "%p", "", vec![]),
        (8, 16, 8, "", "%parent", "", vec![]),
    ] {
        let catalog = [
            local(at(1), &format!("
                call 0:bv32, 99:bv64, stamp
              stamp:
                %parent: bv64 = read_reg[0, bv64]
                write_mem[bv64, le, align=1] %parent, 0x4000:bv64
                %flag: bv1 = read_reg[9, bv1]
                br_if %flag, make, exit
              make:
                write_reg[1, bv64] 0x8000:bv64
                call 0:bv32, 3:bv64, publish
              publish:
                %p: bv64 = read_reg[0, bv64]
                {prefix}
                %child: bv64 = add %parent, {field}:bv64
                %prior: bv64 = add %parent, 8:bv64
                write_mem[bv64, le, align=1] %prior, 0x7000:bv64
                write_mem[bv64, le, align=1] %child, {payload}
                %other: bv64 = add %parent, {offset}:bv64
                write_mem[bv8, le, align=1] %other, 0:bv8
                {suffix}
                jump exit
              exit: ret"), &image)?,
            local(at(2), "ret", &image)?,
            local(at(3), "%p: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %p, 0x5000:bv64
                %vptr: bv64 = add %p, 16:bv64
                write_mem[bv64, le, align=1] %vptr, 0x6000:bv64
                write_reg[0, bv64] %p
                ret", &image)?,
        ];
        let prefixes = BTreeMap::new();
        let mut world = test_world(&catalog, &image, &prefixes);
        let store = &world.bodies[&at(1)].0.blocks[1].stores[0];
        let writer = Writer::new(at(1), BlockId(1), store).expect("stamp");
        let stamp = Anchor { object: store.address.expect("receiver"), table: 0x4000, writer, conditions: Default::default(), coalesced: false };
        world.members.insert(at(2), Some(vec![stamp]));
        world.anchors.insert(stamp.table, Some(vec![stamp]));
        let d = Demand::new(at(2), At::end(BlockId(0)), Path::new(Base::Entry(world.this)))
            .prepend(displacement).and_then(|d| d.prepend(field)).expect("child vptr");
        let mut work = Work::new(MAX_SITE_WORK);
        world.providers(d, &mut work).expect("bounded");
        if expected.is_empty() {
            assert_eq!(work.stop.expect("join frontier").field, Some(field));
        }
        assert_eq!(work.tables.into_keys().collect::<Vec<_>>(), expected, "{field} {prefix} {payload} {suffix}");
    }
    Ok(())
}

#[test]
fn return_cell_needs_both_call_provenance_and_exact_frame_floor() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (distance, value, same, admitted) in [(72, 0x105, true, true),
        (80, 0x105, true, false), (72, 0x106, true, false), (72, 0x105, false, false)] {
        let body = parse(&format!("fn @local() -> () {{ entry:
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %sp, 16:bv64
            %callsp: bv64 = sub %sp, 72:bv64
            %dest: bv64 = sub %sp, {distance}:bv64
            write_reg[1, bv64] %slot
            write_reg[4, bv64] %callsp
            call 0:bv32, 99:bv64, after
          after:
            %p: bv64 = read_reg[0, bv64]
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            write_mem[bv64, le, align=1] %dest, {value}:bv64
            write_reg[4, bv64] %callsp
            call 0:bv32, 98:bv64, exit
          exit:
            %v: bv64 = read_mem[bv64, le, align=1] %p
            write_reg[0, bv64] %v
            ret }}"))?;
        let mut sources = Provenance::new();
        let id = BlockId(1);
        for (site, pc) in [(Site::Inst(id, 1), 0x90), (Site::Inst(id, 2), if same { 0x100 } else { 0x95 }),
            (Site::Term(id), 0x100)] {
            sources.insert(site, vec![SourceInst { address: at(pc), bytes: Box::new([0; 5]) }].into());
        }
        let mut item = JoinedEntry::fixture(at(1), String::new());
        item.set_flow(flow::collect(&body, &arch_common::abi::WIN64, FrameContract::AbiPrivateLocals, &sources, &|_, _| None));
        let catalog = [item, local(at(98), "ret", &image)?];
        let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(got.contains_key(&0x4000), admitted, "{distance} {value} {same}");
    }
    Ok(())
}

#[test]
fn wrapped_native_registration_write_supersedes_low_address() -> Result<(), String> {
    let abi = Abi { pointer_width: Width::B32, ..arch_common::abi::WIN64 };
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local_abi(at(1), "
        write_mem[bv32, le, align=1] 0x20:bv32, 0x4000:bv32
        %alias: bv32 = add 0xfffffff0:bv32, 0x30:bv32
        write_mem[bv32, le, align=1] %alias, 0x5000:bv32
        %cell: bv32 = read_mem[bv32, le, align=1] 0x20:bv32
        write_reg[0, bv32] %cell
        ret", &abi)?];
    let prefixes = BTreeMap::new();
    let mut world = test_world(&catalog, &image, &prefixes);
    world.width = Width::B32;
    assert_eq!(returned(&world, at(1)).into_keys().collect::<Vec<_>>(), [0x5000]);
    Ok(())
}

#[test]
fn wrapped_native_floor_cannot_preserve_a_spill() -> Result<(), String> {
    let abi = Abi { pointer_width: Width::B32, call_return_stack_adjust: 0, call_stack_home: 0, ..arch_common::abi::WIN64 };
    for (step, intact) in [(0xfffffff0_u32, true), (0x80000000, false)] {
        let item = local_abi(at(1), &format!("
            %sp: bv32 = read_reg[4, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_mem[bv32, le, align=1] %slot, 0x4000:bv32
            %half: bv32 = add %sp, {step}:bv32
            %floor: bv32 = add %half, {step}:bv32
            write_reg[4, bv32] %floor
            call 0:bv32, 2:bv32, after
          after:
            %v: bv32 = read_mem[bv32, le, align=1] %slot
            write_reg[0, bv32] %v
            ret"), &abi)?;
        assert_eq!(item.flow.expect("slice").results.iter().any(|(_, _, v)| v.base == Base::Static(0x4000)), intact);
    }
    Ok(())
}

#[test]
fn reconstructed_stack_bits_escape_as_a_pointer() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let mut assemble = String::from("%p1: bv1 = extract[0, bv1] %slot\n");
    for n in 1..64 {
        let next = n + 1;
        assemble.push_str(&format!("%b{n}: bv1 = extract[{n}, bv1] %slot\n%p{next}: bv{next} = concat %b{n}, %p{n}\n"));
    }
    let item = local(at(1), &format!("
        %sp: bv64 = read_reg[4, bv64]
        %slot: bv64 = sub %sp, 16:bv64
        %floor: bv64 = sub %sp, 72:bv64
        write_mem[bv64, le, align=1] %slot, 0x4000:bv64
        {assemble}
        write_reg[1, bv64] %p64
        write_reg[4, bv64] %floor
        call 0:bv32, 2:bv64, after
      after:
        %v: bv64 = read_mem[bv64, le, align=1] %slot
        write_reg[0, bv64] %v
        ret"), &image)?;
    assert!(!item.flow.expect("slice").results.iter().any(|(_, _, v)| v.base == Base::Static(0x4000)));
    Ok(())
}

#[test]
fn only_intervening_calls_expose_a_reload_to_home_writes() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (path, intact) in [
        ("jump use", true),
        ("br_if %cond, use, invoke", true),
        ("jump invoke", false),
    ] {
        let item = local(at(1), &format!("
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %sp, 48:bv64
            %floor: bv64 = sub %sp, 72:bv64
            %cond: bv1 = read_reg[8, bv1]
            write_mem[bv64, le, align=1] %slot, 0x4000:bv64
            {path}
          invoke:
            write_reg[4, bv64] %floor
            call 0:bv32, 2:bv64, other
          other:
            %late: bv64 = read_mem[bv64, le, align=1] %slot
            write_reg[0, bv64] %late
            ret
          use:
            %v: bv64 = read_mem[bv64, le, align=1] %slot
            write_reg[4, bv64] %floor
            call 0:bv32, 2:bv64, after
          after:
            write_reg[0, bv64] %v
            ret"), &image)?;
        assert_eq!(item.flow.expect("slice").results.iter().any(|(_, _, v)| v.base == Base::Static(0x4000)), intact);
    }
    Ok(())
}

#[test]
fn partial_stack_overwrite_reports_the_private_store_interval() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(at(1), "
        %sp: bv64 = read_reg[4, bv64]
        %slot: bv64 = sub %sp, 16:bv64
        %edge: bv64 = sub %sp, 9:bv64
        write_mem[bv64, le, align=1] %slot, 0x4000:bv64
        write_mem[bv8, le, align=1] %edge, 0:bv8
        %v: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %v, done
      done: ret", &image)?];
    let mut reader = collected();
    let block = BlockId(0);
    reader.sources.insert(block, at(1).into());
    reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(ContextId(0))),
        conditions: Default::default(), extension: None, origin: None });
    let items = BTreeMap::from([(at(1), reader)]);
    let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
    resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(), Transport::default());
    let loss = FlowLoss::for_site(&joined.records[&at(1)][0], &joined.losses[&at(1)]).expect("frontier");
    assert_eq!(loss.blocker, Blocker::PartialStackOverwrite);
    assert_eq!(loss.stack_interval, Some((-9, -8)));
    assert_eq!(loss.store, Some(at(5).into()));
    Ok(())
}

#[test]
fn earlier_home_alias_survives_a_deeper_call() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (distance, intact) in [(48, false), (32, true)] {
        let item = local(at(1), &format!("
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %sp, {distance}:bv64
            %first: bv64 = sub %sp, 72:bv64
            %deep: bv64 = sub %sp, 136:bv64
            write_reg[4, bv64] %first
            call 0:bv32, 2:bv64, save
          save:
            %alias: bv64 = read_reg[0, bv64]
            write_mem[bv64, le, align=1] %slot, 0x4000:bv64
            write_reg[1, bv64] %alias
            write_reg[4, bv64] %deep
            call 0:bv32, 3:bv64, done
          done:
            %v: bv64 = read_mem[bv64, le, align=1] %slot
            write_reg[0, bv64] %v
            ret"), &image)?;
        assert_eq!(item.flow.expect("slice").results.iter().any(|(_, _, v)| v.base == Base::Static(0x4000)), intact);
    }
    Ok(())
}

#[test]
fn getter_and_wrapped_effects_must_preserve_the_callback() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (effect, intact) in [
        ("", true),
        ("%field: bv64 = add %p, 8:bv64\nwrite_mem[bv64, le, align=1] %field, 0x5000:bv64", false),
        ("%u: bv64 = xor %p, 8:bv64\nwrite_mem[bv8, le, align=1] %u, 0:bv8", false),
        ("call 0:bv32, 4:bv64, after\nafter:\n%q: bv64 = read_reg[0, bv64]\nwrite_mem[bv8, le, align=1] %q, 0:bv8", false),
        ("write_reg[1, bv64] %p\ncall 0:bv32, 5:bv64, after\nafter:", false),
        ("call 0:bv32, %p, after\nafter:", false),
        ("call 0:bv32, 77:bv64, after\nafter:", false),
    ] {
        let catalog = [
            local(at(1), "write_mem[bv64, le, align=1] 0x2000:bv64, 0x4000:bv64
                call 0:bv32, 2:bv64, done
              done:
                %desc: bv64 = read_reg[0, bv64]
                %slot: bv64 = add %desc, 8:bv64
                %target: bv64 = read_mem[bv64, le, align=1] %slot
                call 0:bv32, %target, exit
              exit: ret", &image)?,
            local(at(2), &format!("%p: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                {effect}
                write_reg[0, bv64] %p
                ret"), &image)?,
            local(at(4), "write_reg[0, bv64] 0x4008:bv64\nret", &image)?,
            local(at(5), "%arg: bv64 = read_reg[1, bv64]
                %field: bv64 = add %arg, 8:bv64
                write_mem[bv8, le, align=1] %field, 0:bv8
                ret", &image)?,
        ];
        let prefixes = BTreeMap::new();
        let world = test_world(&catalog, &image, &prefixes);
        let site = IndirectSite { forwarded: false, block: BlockId(1), transfer: Some(Transfer::Context(ContextId(0))),
            conditions: Default::default(), extension: None, origin: None };
        let query = world.query(at(1), &site, &super::fresh::Facts::default()).expect("callback");
        let mut work = Work::new(MAX_SITE_WORK);
        work.lookup = Some(query.offset);
        world.providers(query.start, &mut work).expect("bounded");
        assert_eq!(work.tables.contains_key(&0x4000), intact, "{effect}");
        if !intact { assert_eq!(work.stop.expect("effect frontier").blocker, Blocker::InterveningCallClobber); }
    }
    Ok(())
}

#[test]
fn entry_relative_write_wraps_on_native_direct_and_forwarded_edges() -> Result<(), String> {
    let abi = Abi { pointer_width: Width::B32, ..arch_common::abi::WIN64 };
    let image = ReadOnlyImage::new(&[])?;
    for target in [2, 3] {
        for (extra, expected) in [(0, vec![]), (4, vec![0x4000])] {
            let catalog = [
                local_abi(at(1), &format!("%p: bv32 = read_reg[1, bv32]
                    write_mem[bv32, le, align=1] %p, 0x4000:bv32
                    %arg: bv32 = add %p, 0x80000000:bv32
                    write_reg[1, bv32] %arg
                    call 0:bv32, {target}:bv32, after
                  after:
                    %v: bv32 = read_mem[bv32, le, align=1] %p
                    write_reg[0, bv32] %v
                    ret"), &abi)?,
                local_abi(at(2), &format!("%arg: bv32 = read_reg[1, bv32]
                    %address: bv32 = add %arg, {}:bv32
                    write_mem[bv8, le, align=1] %address, 0:bv8
                    ret", 0x80000000_u32 + extra), &abi)?,
                local_abi(at(3), "call 0:bv32, 2:bv32, done\ndone: ret", &abi)?,
            ];
            let prefixes = BTreeMap::new();
            let world = test_world_width(&catalog, &image, &prefixes, Width::B32);
            assert_eq!(returned(&world, at(1)).into_keys().collect::<Vec<_>>(), expected, "{target} {extra}");
        }
    }
    Ok(())
}

#[test]
fn linked_overwrite_of_second_indexed_element_blocks_every_receiver_root() -> Result<(),String> {
    use ir_analysis::effects::{Effects,ExportSummary,OutWrite};
    let abi = &arch_common::abi::WIN64;
    let (_,scheme) = ExportSummary::opaque_declared(abi).import(&[])?;
    let image = ReadOnlyImage::new(&[])?;
    let reader = |owner,birth| local(at(owner),&format!("{birth}
        %second: bv64 = add %p, 8:bv64
        write_mem[bv64, le, align=1] %p, 0x4000:bv64
        write_mem[bv64, le, align=1] %second, 0x5000:bv64
        write_reg[1, bv64] %p
        call 0:bv32, 3:bv64, read
      read:
        %i: bv64 = read_reg[2, bv64]
        %bit: bv64 = and %i, 1:bv64
        %stride: bv64 = mul %bit, 8:bv64
        %slot: bv64 = add %p, %stride
        %v: bv64 = read_mem[bv64, le, align=1] %slot
        write_reg[0, bv64] %v
        ret"),&image);
    let catalog = [
        reader(1,"call 0:bv32, 2:bv64, born\nborn: %p: bv64 = read_reg[0, bv64]")?,
        reader(4,"%p: bv64 = read_reg[1, bv64]")?,
        reader(5,"%a: bv64 = read_reg[1, bv64]\n%p: bv64 = read_mem[bv64, le, align=1] %a")?,
    ];
    let prefixes = BTreeMap::new();
    for (offset,expected) in [(16,vec![0x4000,0x5000]),(8,vec![]),(15,vec![])] {
        let mut effects = Effects::default();
        effects.out_writes.push(OutWrite {register:abi.args[0],offset,return_min_bytes:None,
            access:Access {width:Width::B8,endian:Endian::Little,align:1},value:None,origins:Vec::new(),dispatch_table:None});
        let imports = BTreeMap::from([(at(3),(ExportSummary::new(&effects,&scheme),Vec::new()))]);
        let mut world = test_world(&catalog,&image,&prefixes);
        world.links.effects = Some(&imports);
        for owner in [1,4,5] {
            assert_eq!(returned(&world,at(owner)).into_keys().collect::<Vec<_>>(),expected,"owner {owner}, offset {offset}");
        }
    }
    Ok(())
}

#[test]
fn indexed_read_uses_the_last_scalar_definition_on_each_path() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (edge, expected) in [("jump replace", vec![0x5000]), ("br_if %cond, replace, read", vec![0x4000, 0x5000])] {
        let catalog = [local(at(1), &format!("
            %a: bv64 = read_reg[1, bv64]
            %next: bv64 = add %a, 8:bv64
            write_mem[bv64, le, align=1] %a, 0x4000:bv64
            %cond: bv1 = read_reg[9, bv1]
            {edge}
          replace:
            write_mem[bv64, le, align=1] %a, 0x5000:bv64
            jump read
          read:
            write_mem[bv64, le, align=1] %next, 0x5000:bv64
            %i: bv64 = read_reg[2, bv64]
            %bit: bv64 = and %i, 1:bv64
            %stride: bv64 = mul %bit, 8:bv64
            %cell: bv64 = add %a, %stride
            %v: bv64 = read_mem[bv64, le, align=1] %cell
            write_reg[0, bv64] %v
            ret"), &image)?];
        let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(got.into_keys().collect::<Vec<_>>(), expected);
    }
    Ok(())
}

#[test]
fn only_nonstatic_returns_can_assume_preservation_across_opaque_effects() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let call = "call 0:bv32, 99:bv64, next\nnext:";
    let store = "%alias: bv64 = read_mem[bv64, le, align=1] 0x3000:bv64\nwrite_mem[bv8, le, align=1] %alias, 0:bv8";
    let indirect = "call 0:bv32, %p, next\nnext:";
    let kill = "write_mem[bv8, le, align=1] %p, 0:bv8";
    for (binding, before, after, intact) in [
        ("", call, "", true), ("", "", call, true), ("", "", indirect, true),
        ("", store, "", true), ("", "", store, true), ("", call, kill, false),
        ("write_reg[1, bv64] 0x2000:bv64", "", call, false),
        ("write_reg[1, bv64] 0x2000:bv64", "", indirect, false),
        ("write_reg[1, bv64] 0x2000:bv64", "", store, false),
    ] {
        let catalog = [
            local(at(1), &format!("{binding}
                call 0:bv32, 2:bv64, use
              use:
                %p: bv64 = read_reg[0, bv64]
                %v: bv64 = read_mem[bv64, le, align=1] %p
                write_reg[0, bv64] %v
                ret"), &image)?,
            local(at(2), &format!("%p: bv64 = read_reg[1, bv64]
                {before}
                write_mem[bv64, le, align=1] %p, 0x4000:bv64
                {after}
                write_reg[0, bv64] %p
                ret"), &image)?,
        ];
        let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(got.contains_key(&0x4000), intact, "{binding} {before} {after}");
        if intact { assert_eq!(got[&0x4000].reason(true), IndirectReason::ReturnedStampAssumingFieldsUnchanged); }
    }
    Ok(())
}

#[test]
fn returned_out_write_remains_live_after_an_opaque_prefix() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let mut catalog = [
        local(at(1), "call 0:bv32, 2:bv64, use
          use:
            %p: bv64 = read_reg[0, bv64]
            %v: bv64 = read_mem[bv64, le, align=1] %p
            write_reg[0, bv64] %v
            ret", &image)?,
        local(at(2), "call 0:bv32, 99:bv64, done
          done:
            %p: bv64 = read_reg[0, bv64]
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            write_reg[0, bv64] %p
            ret", &image)?,
    ];
    catalog[1].analysis.edit_machine().declared = true;
    let value = crate::RegisterFact { register: 0, bits: 64, unsigned: (0x4000, 0x4000),
        signed: (0x4000, 0x4000), known_zero: !0x4000, known_one: 0x4000 };
    catalog[1].analysis.edit_out_writes().push(crate::OutWrite { register: 0, return_min_bytes: Some(8), offset: 0,
        bits: 64, big_endian: false, value: Some(value), places: vec![], dispatch_table: None });
    let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
    assert!(got[&0x4000].postcondition);
    Ok(())
}

#[test]
fn bounded_leaf_is_independent_of_conditional_heap_admission() -> Result<(), String> {
    check_leaf_after_call("", Completeness::Corroborated)?;
    check_leaf_after_call("write_mem[bv8, le, align=1] %p, 0:bv8", Completeness::Open)
}

fn check_leaf_after_call(overwrite: &str, expected: Completeness) -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let owner = at(1);
    let catalog = [local(owner, &format!("call 0:bv32, 99:bv64, stamp
      stamp:
        %p: bv64 = read_reg[0, bv64]
        write_mem[bv64, le, align=1] %p, 0x4000:bv64
        call 0:bv32, 98:bv64, use
      use:
        {overwrite}
        %table: bv64 = read_mem[bv64, le, align=1] %p
        %slot: bv64 = add %table, 8:bv64
        %target: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %target, done
      done: ret"), &image)?];
    let mut reader = collected();
    let block = BlockId(2);
    reader.sources.insert(block, owner.into());
    reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None });
    let stamp = Site::Inst(BlockId(1), 1);
    reader.facts.table_stores.push((stamp, 0x4000));
    reader.facts.table_store_offsets.push((stamp, 0));
    let items = BTreeMap::from([(owner, reader)]);
    let loader = leaf::LeafVtables { word: &|slot| match slot {
        0x4000 => Some(owner), 0x4008 => Some(at(2)), _ => None,
    }, leaf_end: &|a| (a == at(2)).then_some(3) };
    let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
    resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, Some(loader), &|_| Default::default(), Transport::default());
    let row = &joined.records[&owner][0];
    assert_eq!(row.completeness, expected);
    if expected == Completeness::Open {
        assert!(row.targets.is_empty() && !joined.targets.contains(&at(2)));
    } else {
        assert_eq!(row.targets, [at(2).into()]);
        assert!(row.evidence.conditions.open_call_preservation);
        assert!(row.evidence.writers[0].conditions.open_call_preservation);
        assert_eq!(joined.edges[&owner][0].kind, EdgeKind::IndirectAbi);
        assert_eq!(row.reason, Some(IndirectReason::LocalStampAssumingFieldsUnchanged));
    }
    assert_eq!(joined.leaf_vtables[&at(2)].writer.base, 0x4008);
    Ok(())
}

#[test]
fn conditional_call_still_checks_modeled_effects_alongside_opaque_effects() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (offset, expected) in [(7, vec![]), (8, vec![0x4000])] {
        let catalog = [
            local(at(1), "%p: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %p, 0x4000:bv64
                call 0:bv32, 2:bv64, use
              use:
                %v: bv64 = read_mem[bv64, le, align=1] %p
                write_reg[0, bv64] %v
                ret", &image)?,
            local(at(2), &format!("%p: bv64 = read_reg[1, bv64]
                call 0:bv32, 99:bv64, write
              write:
                %addr: bv64 = add %p, {offset}:bv64
                write_mem[bv8, le, align=1] %addr, 0:bv8
                ret"), &image)?,
        ];
        let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(got.into_keys().collect::<Vec<_>>(), expected);
    }
    Ok(())
}

#[test]
fn missing_setter_binding_requires_open_call_preservation() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [
        local(at(1), "%p: bv64 = read_reg[1, bv64]
            %q: bv64 = read_reg[2, bv64]
            %flag: bv1 = eq %q, 0:bv64
            %arg: bv64 = select %flag, %p, %q
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            write_reg[1, bv64] %arg
            call 0:bv32, 2:bv64, out
          out:
            %table: bv64 = read_mem[bv64, le, align=1] %p
            write_reg[0, bv64] %table
            ret", &image)?,
        local(at(2), "%arg: bv64 = read_reg[1, bv64]
            write_mem[bv64, le, align=1] %arg, 0:bv64
            ret", &image)?,
    ];
    let tables = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
    assert!(tables[&0x4000].conditions.open_call_preservation);
    Ok(())
}

#[test]
fn disjoint_callback_and_wrapper_writes_keep_address_premises() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let tables = BTreeMap::new();
    // Both paths use a saved address across a modeled no-op, so the
    // preservation premise comes solely from the address derivation.
    for action in [
        "write_mem[bv64, le, align=1] %saved, 0:bv64\nret",
        "write_reg[1, bv64] %saved\ncall 0:bv32, 3:bv64, done\ndone: ret",
    ] {
        let catalog = [
            local(at(1), "call 0:bv32, 2:bv64, done\ndone: ret", &image)?,
            local(at(2), &format!("write_reg[3, bv64] 0x4000:bv64
                call 0:bv32, 4:bv64, write
              write:
                %saved: bv64 = read_reg[3, bv64]
                {action}"), &image)?,
            local(at(3), "%q: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %q, 0:bv64
                ret", &image)?,
            local(at(4), "ret", &image)?,
        ];
        let world = test_world(&catalog, &image, &tables);
        let mut work = Work::new(MAX_SITE_WORK);
        let call = &world.bodies[&at(1)].0.blocks[0];
        let result = world.coordinate(call, Base::Entry(RegId(1)), 0, &mut work).expect("bounded");
        assert!(matches!(result, Probe::Clear));
        assert!(work.conditions.open_call_preservation);
        let mut work = Work::new(MAX_SITE_WORK);
        let demand = Demand::new(at(2), At::end(BlockId(1)), Path::new(Base::Static(0x4000)));
        if action.starts_with("write_mem") {
            assert_eq!(world.initial_callback(demand, 0x4000, 8, &mut work), Some(true));
            assert!(work.conditions.open_call_preservation);
        }
    }
    Ok(())
}

#[test]
fn independent_publisher_must_preserve_the_initialized_callback() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let mut descriptor = [0; 16];
    descriptor[8..].copy_from_slice(&0x100u64.to_le_bytes());
    let spans = [(0x4000, descriptor.as_slice())];
    let initial = ReadOnlyImage::new(&spans)?;
    for (address, expected) in [(0x4000, true), (0x4008, false)] {
        let catalog = [
            local(at(1), "%p: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                %field: bv64 = add %p, 8:bv64
                %cb: bv64 = read_mem[bv64, le, align=1] %field
                call 0:bv32, %cb, done
              done: ret", &image)?,
            local(at(2), &format!("write_mem[bv64, le, align=1] {address}:bv64, 0x200:bv64
                write_mem[bv64, le, align=1] 0x2000:bv64, 0x4000:bv64
                ret"), &image)?,
            // No static span survives, but excluding this write relies on
            // the private frame contract even outside the reader's path.
            local(at(3), "%sp: bv64 = read_reg[4, bv64]
                %slot: bv64 = sub %sp, 8:bv64
                write_mem[bv64, le, align=1] %slot, 0:bv64
                ret", &image)?,
        ];
        let mut reader = collected();
        let block = BlockId(0);
        reader.sources.insert(block, at(1).into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(ContextId(0))),
            conditions: Default::default(), extension: None, origin: None });
        let items = BTreeMap::from([(at(1), reader), (at(0x100), collected())]);
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, Some(&initial), None, &|_| Default::default(), Transport::default());
        let row = &joined.records[&at(1)][0];
        if expected {
            assert_eq!(row.targets, [at(0x100).into()]);
            assert!(row.evidence.conditions.initial_data_section);
            assert!(row.evidence.conditions.stack_frame);
        } else {
            assert!(row.targets.is_empty());
            let loss = FlowLoss::for_site(row, &joined.losses[&at(1)]).expect("publisher store");
            assert_eq!((loss.owner, loss.blocker), (at(2).into(), Blocker::CallbackSlotOverwrite));
        }
    }
    Ok(())
}

#[test]
fn indexed_parent_overwrite_blocks_the_ordinary_child_walk() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (kill, intact) in [("", true), ("write_mem[bv64, le, align=1] %slot, 0:bv64", false)] {
        let catalog = [
            local(at(1), &format!("%parent: bv64 = read_reg[1, bv64]
                %child: bv64 = read_reg[2, bv64]
                write_mem[bv64, le, align=1] %parent, 0x4000:bv64
                write_mem[bv64, le, align=1] %child, 0x5000:bv64
                %field: bv64 = add %parent, 16:bv64
                write_mem[bv64, le, align=1] %field, %child
                %start: bv64 = add %parent, 8:bv64
                %i: bv64 = read_reg[8, bv64]
                %bit: bv64 = and %i, 1:bv64
                %scaled: bv64 = mul %bit, 8:bv64
                %slot: bv64 = add %start, %scaled
                {kill}
                ret"), &image)?,
            local(at(2), "ret", &image)?,
        ];
        let prefixes = BTreeMap::new();
        let mut world = test_world(&catalog, &image, &prefixes);
        let store = &world.bodies[&at(1)].0.blocks[0].stores[0];
        let writer = Writer::new(at(1), BlockId(0), store).expect("stamp");
        let stamp = Anchor { object: store.address.expect("receiver"), table: 0x4000, writer, conditions: Default::default(), coalesced: false };
        world.members.insert(at(2), Some(vec![stamp]));
        world.anchors.insert(stamp.table, Some(vec![stamp]));
        let d = Demand::new(at(2), At::end(BlockId(0)), stamp.object).prepend(0)
            .and_then(|d| d.prepend(16)).expect("child vptr");
        let mut work = Work::new(MAX_SITE_WORK);
        world.providers(d, &mut work).expect("bounded");
        assert_eq!(work.tables.contains_key(&0x5000), intact);
    }
    Ok(())
}

#[test]
fn identical_indexed_address_kills_only_its_own_previous_definition() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (second, read, expected) in [
        ("%slot", "%slot", vec![0x5000]), ("%same", "%slot", vec![0x5000]),
        ("%other", "%slot", vec![0x4000, 0x5000]), ("%slot", "%other", vec![0x5000]),
    ] {
        let catalog = [local(at(1), &format!("%a: bv64 = read_reg[1, bv64]
            %i: bv64 = read_reg[2, bv64]
            %j: bv64 = read_reg[8, bv64]
            %x: bv64 = and %i, 1:bv64
            %y: bv64 = and %j, 1:bv64
            %s: bv64 = mul %x, 8:bv64
            %t: bv64 = mul %y, 8:bv64
            %slot: bv64 = add %a, %s
            %same: bv64 = add %s, %a
            %other: bv64 = add %a, %t
            write_mem[bv64, le, align=1] %slot, 0x4000:bv64
            write_mem[bv64, le, align=1] {second}, 0x5000:bv64
            %v: bv64 = read_mem[bv64, le, align=1] {read}
            write_reg[0, bv64] %v
            ret"), &image)?];
        let got = returned(&test_world(&catalog, &image, &BTreeMap::new()), at(1));
        assert_eq!(got.into_keys().collect::<Vec<_>>(), expected, "{second} {read}");
    }
    Ok(())
}

#[test]
fn rejected_sourced_tail_is_not_a_write_free_return() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let target = at(2);
    let body = parse("fn @tail() -> () { entry:
        %q: bv64 = read_reg[2, bv64]
        indirect_jump 0:bv32, %q
    }")?;
    let mut sources = Provenance::new();
    sources.insert(Site::Term(BlockId(0)), vec![SourceInst { address: target, bytes: Box::default() }].into());
    for verified in [false, true] {
        let mut helper = JoinedEntry::fixture(target, String::new());
        helper.set_flow(flow::collect(&body, &arch_common::abi::WIN64, FrameContract::AbiPrivateLocals, &sources, &|_, _| None));
        if verified { helper.analysis.edit_local().machine_return_sites.push(target.into()); }
        helper.verify_flow_exits();
        let catalog = [local(at(1), "call 0:bv32, 2:bv64, out\nout: ret", &image)?, helper];
        let tables = BTreeMap::new();
        let world = test_world(&catalog, &image, &tables);
        let call = &world.bodies[&at(1)].0.blocks[0];
        let mut work = Work::new(MAX_SITE_WORK);
        let probe = world.coordinate(call, Base::Static(0x4000), 0, &mut work).expect("bounded");
        assert_eq!(matches!(probe, Probe::Clear), verified);
    }
    Ok(())
}

#[test]
fn exporting_a_stamp_requires_preservation_inside_the_exporter() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let mut stores = collected();
    let site = Site::Inst(BlockId(0), 1);
    stores.facts.table_stores.push((site, 0x4000));
    stores.facts.table_store_offsets.push((site, 0));
    let items = BTreeMap::from([(at(2), stores)]);
    let loader = leaf::LeafVtables { word: &|slot| (slot == 0x4000).then_some(at(2)), leaf_end: &|_| None };
    let runs = leaf::Runs::recover(loader, &items, &|_| true, &|_| Default::default(), None);
    for through_wrapper in [false, true] {
        let callee = if through_wrapper { 3 } else { 2 };
        let owner = || local(at(1), &format!("%p: bv64 = read_reg[1, bv64]
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            call 0:bv32, {callee}:bv64, out
          out: write_reg[0, bv64] %p
            ret"), &image);
        for (helper, private) in [
            ("%sp: bv64 = read_reg[4, bv64]
              %slot: bv64 = sub %sp, 8:bv64
              write_mem[bv64, le, align=1] %slot, 0:bv64
              ret", true),
            ("jump entry", false),
            ("%q: bv64 = read_mem[bv64, le, align=1] 0x8000:bv64
              write_mem[bv64, le, align=1] %q, 0:bv64
              ret", false),
        ] {
            let catalog = [owner()?, local(at(2), helper, &image)?,
                local(at(3), "call 0:bv32, 2:bv64, out\nout: ret", &image)?];
            assert_eq!(catalog[1].flow.is_none(), helper == "jump entry");
            let world = test_world(&catalog, &image, &runs.tables);
            let body = world.bodies[&at(1)].0;
            let mut budget = MAX_IMAGE_WORK;
            let stamps = world.stamps(at(1), body, &mut budget).expect("bounded");
            if private {
                assert!(stamps.iter().any(|s| s.returned && s.table == 0x4000));
                assert!(stamps.iter().all(|s| s.stack_frame && !s.open_call_preservation));
            } else {
                assert!(stamps.is_empty(), "{helper}: {stamps:?}");
                let mut work = Work::new(MAX_SITE_WORK);
                let demand = Demand::new(at(1), At::end(BlockId(1)), Path::new(Base::Entry(RegId(1))))
                    .prepend(0).expect("field");
                world.providers(demand, &mut work).expect("bounded");
                assert!(work.tables[&0x4000].conditions.open_call_preservation, "{helper}");
                let mut strict = Work::new(MAX_SITE_WORK);
                let probe = world.coordinate(&body.blocks[0], Base::Entry(RegId(1)), 0, &mut strict).expect("bounded");
                assert!(matches!(probe, Probe::Conflict));
            }
        }
    }
    // Keep %p live in SSA, not a saved register: only the probe can
    // supply the open-call premise. Check both direct and nested effects.
    for (callee, helper, expected) in [
        ("99:bv64", "ret", Some(true)),
        ("%p", "ret", Some(true)),
        ("2:bv64", "ret", Some(false)),
        ("2:bv64", "call 0:bv32, 99:bv64, out\nout: ret", Some(true)),
        ("2:bv64", "%q: bv64 = read_reg[2, bv64]
            call 0:bv32, 99:bv64, out
          out: write_mem[bv64, le, align=1] %q, 0:bv64
            ret", None),
        ("2:bv64", "call 0:bv32, 99:bv64, out
          out: write_mem[bv64, le, align=1] 0x8000:bv64, 0:bv64
            ret", None),
        ("2:bv64", "%q: bv64 = read_mem[bv64, le, align=1] 0x8000:bv64
            write_mem[bv64, le, align=1] %q, 0:bv64
            ret", None),
        ("2:bv64", "%p: bv64 = read_reg[1, bv64]
            %slot: bv64 = add %p, 8:bv64
            %q: bv64 = read_mem[bv64, le, align=1] %slot
            write_mem[bv64, le, align=1] %q, 0:bv64
            ret", None),
        // A projected setter loses its coordinate at an intermediate binding.
        ("2:bv64", "%q: bv64 = read_mem[bv64, le, align=1] 0x8000:bv64
            write_reg[1, bv64] %q
            call 0:bv32, 3:bv64, out
          out: ret", None),
    ] {
        let catalog = [
            local(at(1), &format!("%p: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %p, 0x4000:bv64
                call 0:bv32, {callee}, after
              after: write_reg[0, bv64] %p
                ret"), &image)?,
            local(at(2), helper, &image)?,
            local(at(3), "%q: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %q, 0:bv64
                ret", &image)?,
        ];
        let world = test_world(&catalog, &image, &runs.tables);
        let mut budget = MAX_IMAGE_WORK;
        let stamps = world.stamps(at(1), world.bodies[&at(1)].0, &mut budget).expect("bounded");
        if let Some(open) = expected {
            for returned in [false, true] {
                assert!(stamps.iter().any(|s| s.returned == returned && s.table == 0x4000), "{callee} {helper}: {stamps:?}");
            }
            assert!(stamps.iter().all(|s| s.open_call_preservation == open), "{callee} {helper}: {stamps:?}");
        } else {
            assert!(stamps.is_empty(), "{helper}: {stamps:?}");
        }
    }
    // Saving the pointer across a call *before* installation requires
    // preservation only for the later disjoint address, not the stamp.
    for write in ["write_mem[bv64, le, align=1] %slot, 0:bv64",
        "write_reg[1, bv64] %slot\ncall 0:bv32, 2:bv64, out\nout:"] {
        let catalog = [
            local(at(1), &format!("%p: bv64 = read_reg[1, bv64]
                write_reg[3, bv64] %p
                call 0:bv32, 99:bv64, install
              install:
                write_mem[bv64, le, align=1] %p, 0x4000:bv64
                %saved: bv64 = read_reg[3, bv64]
                %slot: bv64 = add %saved, 8:bv64
                {write}
                write_reg[0, bv64] %p
                ret"), &image)?,
            local(at(2), "%q: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %q, 0:bv64
                ret", &image)?,
        ];
        let world = test_world(&catalog, &image, &runs.tables);
        let mut budget = MAX_IMAGE_WORK;
        let stamps = world.stamps(at(1), world.bodies[&at(1)].0, &mut budget).expect("bounded");
        assert!(stamps.iter().any(|s| s.returned && s.table == 0x4000), "{write}: {stamps:?}");
        assert!(stamps.iter().all(|s| s.open_call_preservation), "{write}: {stamps:?}");
    }
    for (wrapper, overwrite, expected) in [
        (true, "", true),
        (true, "write_mem[bv64, le, align=1] %p, 0x5000:bv64", false),
        (false, "%q: bv64 = read_reg[2, bv64]\nwrite_mem[bv64, le, align=1] %q, 0:bv64", false),
        (false, "%q: bv64 = add %p, 8:bv64\nwrite_mem[bv64, le, align=1] %q, 0:bv64", true),
        (false, "%i: bv64 = read_reg[2, bv64]
            %x: bv64 = and %i, 1:bv64
            %s: bv64 = mul %x, 8:bv64
            %slot: bv64 = add %p, %s
            write_mem[bv64, le, align=1] %slot, 0:bv64", false),
    ] {
        let maker = "write_mem[bv64, le, align=1] %p, 0x4000:bv64";
        let (install, result) = if wrapper {
            ("call 0:bv32, 2:bv64, after\nafter:\n%saved: bv64 = read_reg[0, bv64]", "%saved")
        } else { (maker, "%p") };
        let catalog = [
            local(at(1), &format!("%p: bv64 = read_reg[1, bv64]
                {install}
                {overwrite}
                write_reg[0, bv64] {result}
                ret"), &image)?,
            local(at(2), &format!("%p: bv64 = read_reg[1, bv64]
                {maker}
                write_reg[0, bv64] %p
                ret"), &image)?,
        ];
        let world = test_world(&catalog, &image, &runs.tables);
        let mut budget = MAX_IMAGE_WORK;
        let stamps = world.stamps(at(1), world.bodies[&at(1)].0, &mut budget).expect("bounded");
        assert_eq!(stamps.iter().any(|s| s.returned && s.table == 0x4000), expected, "{overwrite}");
        if !expected { assert!(stamps.is_empty(), "{stamps:?}"); }
    }
    Ok(())
}

#[test]
fn later_numbered_virtual_call_pins_a_word_but_never_overrides_bound_effects() -> Result<(),String> {
    use ir_analysis::codeptr::flow::{Generation,InstalledReturn,ReturnArm,Stamp};
    use ir_analysis::effects::{Effects,ExportSummary,MemoryRegion,Placement,RegionBase};
    let abi = &arch_common::abi::WIN64;
    let owner = at(0x100);
    let factory = at(0x600);
    let method = at(0x620);
    let target = at(0x2300);
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(owner,"call 0:bv32, 0x600:bv64, again
      again:
        %obj: bv64 = read_reg[0, bv64]
        call 0:bv32, 0x600:bv64, prior
      consumer:
        %vt: bv64 = read_mem[bv64, le, align=1] %obj
        %word: bv64 = add %vt, 8:bv64
        %next: bv64 = read_mem[bv64, le, align=1] %word
        write_reg[1, bv64] %obj
        call 0:bv32, %next, done
      prior:
        %other: bv64 = read_reg[0, bv64]
        %table: bv64 = read_mem[bv64, le, align=1] %other
        %where: bv64 = add %table, 8:bv64
        %callee: bv64 = read_mem[bv64, le, align=1] %where
        write_reg[1, bv64] %other
        call 0:bv32, %callee, consumer
      done: ret",&image)?];
    let mut item = collected();
    for block in [BlockId(2),BlockId(3)] {
        item.sources.insert(block,at(owner.pc+u64::from(block.0)).into());
        item.facts.sites.push(IndirectSite { forwarded: false, block,transfer:Some(Transfer::Context(owner.context)),
            conditions:Default::default(),extension:None,origin:None });
    }
    let items = BTreeMap::from([(owner,item)]);
    let entry = crate::Pc(0,0x2100);
    let stamp = Stamp {writer:entry,store:entry,table:0x2400,offset:0,register:0,returned:true,
        stack_frame:false,open_call_preservation:false};
    let producer = crate::InstalledProducer::new(InstalledReturn {
        chain:vec![ReturnArm {owner:entry,route:vec![1,0],source:entry,tail:false,null:vec![],
            alternatives:vec![],reloads:vec![],cleanup_slots:vec![]}],
        generation:Generation {block:0,source:entry,publication:None},constructor:None,
    },vec![stamp],vec![]);
    let tables = BTreeMap::from([(stamp.table,crate::DispatchTable {base:stamp.table,bits:64,big_endian:false,
        targets:vec![target.into(),target.into()]})]);
    let sources = BTreeMap::from([(method,"b".repeat(40))]);
    let entries = BTreeMap::from([(method,at(0x1300))]);
    let (_,scheme) = ExportSummary::opaque_declared(abi).import(&[])?;
    for (direct,retire,write) in [true,false].into_iter().flat_map(|direct|
        [(direct,false,false),(direct,true,false),(direct,false,true)]) {
        let mut imports = BTreeSet::from([factory]);
        if direct { imports.insert(method); }
        let mut effects = Effects {may_retire:retire,..Default::default()};
        if write {
            effects.memory_writes.insert(MemoryRegion {base:RegionBase::Register(abi.args[0]),offset:0,
                arithmetic:ir_analysis::stride::AddressArithmetic::Native,address_width:Width::B64,width:Width::B64,stride:None});
        }
        let summary = ExportSummary::new(&effects,&scheme);
        assert!(summary.flow.is_none());
        let mut effects = BTreeMap::new();
        let mut methods = Vec::new();
        if direct {
            effects.insert(method,(summary,vec![Placement {start:0x1000,end:0x2000,window:0x2000}]));
        } else {
            methods.push((target,summary));
        }
        let mut transport = Transport {imports:Some(&effects),sources:direct.then_some(&sources),entries:direct.then_some(&entries),
            methods:&methods,
            tables:Some(&tables),observed_vptr_stability:Some(&imports),..Default::default()};
        transport.links = transport.bind(abi);
        transport.links.installed.insert(factory,producer.clone());
        let mut joined = super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),&|_| false,&|_| false,
            Some(&image),&|_| Default::default(),&tables,None,None);
        resolve(&catalog,&items,&mut joined,abi,&image,None,None,&|_| Default::default(),transport);
        let rows = &joined.records[&owner];
        assert_eq!(rows[1].targets,[target.into()]);
        if retire || write {
            assert_eq!(rows[0].completeness,Completeness::Open);
        } else {
            assert_eq!(rows[0].targets,[target.into()]);
            let load = rows[0].evidence.installed.as_ref().expect("installed");
            assert_eq!(load.live_crossings(),[crate::LiveCall::Virtual {block:3,table:stamp.table,slot:8,target:target.into()},
                crate::LiveCall::Import {block:1,target:factory.into()}]);
        }
    }
    Ok(())
}

#[test]
fn linked_result_across_method_needs_every_write_bound_and_disjoint() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let prefixes = BTreeMap::new();
    for (reg, delta, expected) in [(1, 8, true), (1, 7, false), (2, 8, false)] {
        let catalog = [
            local(at(1), "call 0:bv32, 2:bv64, after
              after:
                %q: bv64 = read_reg[0, bv64]
                write_reg[1, bv64] %q
                call 0:bv32, 3:bv64, dispatch
              dispatch:
                %table: bv64 = read_mem[bv64, le, align=1] %q
                write_reg[0, bv64] %table
                ret", &image)?,
            local(at(3), "call 0:bv32, 4:bv64, out\nout: ret", &image)?,
            local(at(4), &format!("%p: bv64 = read_reg[{reg}, bv64]\n%field: bv64 = add %p, {delta}:bv64
                write_mem[bv8, le, align=1] %field, 7:bv8\nret"), &image)?,
        ];
        let mut world = test_world(&catalog, &image, &prefixes);
        world.links.stamps.insert(at(2), vec![crate::LinkedStamp { binding: at(2).into(), entry: at(8).into(),
            stamp: flow::Stamp { register: 0, returned: true, offset: 0, table: 0x2000, writer: at(8).into(),
                store: at(9).into(), stack_frame: false, open_call_preservation: false } }]);
        assert_eq!(returned(&world, at(1)).contains_key(&0x2000), expected, "{reg} {delta}");
    }
    Ok(())
}

#[test]
fn linked_return_may_alias_argument_overwritten_before_dereference() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let prefixes = BTreeMap::new();
    for arg in ["0x4000:bv64", "%p"] {
        for overwritten in [false, true] {
            let kill = if overwritten { format!("write_mem[bv8, le, align=1] {arg}, 0:bv8") } else { String::new() };
            let catalog = [local(at(1), &format!("%p: bv64 = read_reg[1, bv64]
                write_reg[1, bv64] {arg}
                call 0:bv32, 2:bv64, after
              after:
                %q: bv64 = read_reg[0, bv64]
                {kill}
                %table: bv64 = read_mem[bv64, le, align=1] %q
                write_reg[0, bv64] %table
                ret"), &image)?];
            let mut world = test_world(&catalog, &image, &prefixes);
            world.links.stamps.insert(at(2), vec![crate::LinkedStamp { binding: at(2).into(), entry: at(3).into(),
                stamp: flow::Stamp { register: 0, returned: true, offset: 0, table: 0x2000, writer: at(3).into(),
                    store: at(4).into(), stack_frame: false, open_call_preservation: false } }]);
            assert_eq!(returned(&world, at(1)).contains_key(&0x2000), !overwritten, "{arg} {kill}");
        }
    }
    Ok(())
}

#[test]
fn bounded_argument_isolates_only_siblings_after_alias_kill() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    let leaf = local_abi(at(2), "%p: bv64 = read_reg[1, bv64]
        write_mem[bv32, le, align=1] %p, 1:bv32
        %y: bv64 = add %p, 4:bv64
        write_mem[bv32, le, align=1] %y, 2:bv32
        write_reg[0, bv64] %p
        ret", abi)?.flow.expect("leaf slice");
    let [extent] = leaf.extents.as_slice() else { panic!("no unique extent") };
    assert_eq!((extent.register, extent.bytes, extent.alias), (1, 8, Some(0)));
    let observe = "%r: bv32, %f: bv5 = fsqrt[f32, ieee] 0:bv32, 0:bv3";
    for (delta, kill, trap, expected) in [(24, true, false, true), (20, true, false, false),
        (24, false, false, false), (24, true, true, false)] {
        let before_kill = if trap { observe } else { "" };
        let reset = if kill { "write_reg[0, bv64] 0:bv64" } else { "" };
        let body = parse(&format!("fn @borrow() -> () {{ entry:
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %sp, 16:bv64
            %tmp: bv64 = sub %sp, {delta}:bv64
            %floor: bv64 = sub %sp, 72:bv64
            write_mem[bv64, le, align=1] %slot, 0x4000:bv64
            write_reg[1, bv64] %tmp
            write_reg[4, bv64] %floor
            call 0:bv32, 2:bv64, after
          after:
            write_reg[1, bv64] 0:bv64
            {before_kill}
            {reset}
            %callback: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %callback, done
          done: ret }}"))?;
        let body = flow::collect(&body, abi, FrameContract::AbiPrivateLocals, &Provenance::new(),
            &|a, r| (a == at(2) && r == RegId(1)).then_some(*extent)).expect("caller slice");
        assert_eq!(body.blocks[1].target.map(|p| p.base), expected.then_some(Base::Static(0x4000)), "{delta} {kill}");
    }
    for escape in [observe, "write_mem[bv64, le, align=1] 0x5000:bv64, %p",
        "%q: bv64 = sub %p, 1:bv64\nwrite_mem[bv32, le, align=1] %q, 0:bv32",
        "write_reg[3, bv64] %p", "call 0:bv32, %p, done\ndone:"] {
        let body = local_abi(at(2), &format!("%p: bv64 = read_reg[1, bv64]
            write_mem[bv32, le, align=1] %p, 1:bv32
            {escape}
            ret"), abi)?.flow.expect("escape slice");
        assert!(body.extents.is_empty(), "{escape}");
    }
    Ok(())
}

#[test]
fn singleton_copy_requires_all_writes_and_all_targets() -> Result<(), String> {
    let source = 0x200u64.to_le_bytes();
    let image = ReadOnlyImage::new(&[])?;
    let cells = [(0x4000, &[0; 8][..]), (0x5000, source.as_slice())];
    let initial = ReadOnlyImage::new(&cells)?;
    for (extra, allowed) in [("", true), ("write_mem[bv8, le, align=1] 0x4008:bv64, 0:bv8", true),
        ("write_mem[bv8, le, align=1] 0x4007:bv64, 0:bv8", false),
        ("write_mem[bv8, le, align=1] 0x5001:bv64, 0:bv8", false),
        ("write_mem[bv64, le, align=1] 0x4000:bv64, 0x900:bv64", false),
        ("%p: bv64 = read_reg[1, bv64]\nwrite_mem[bv64, le, align=1] %p, 0:bv64", false)] {
        let catalog = [
            local(at(0x100), "%t: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64
                call 0:bv32, %t, done
              done: ret", &image)?,
            local(at(0x200), "ret", &image)?,
            local(at(0x300), &format!("%t: bv64 = read_mem[bv64, le, align=1] 0x5000:bv64
                write_mem[bv64, le, align=1] 0x4000:bv64, %t
                {extra}
                ret"), &image)?,
        ];
        let mut reader = collected();
        reader.sources.insert(BlockId(0), at(0x100).into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(ContextId(0))),
            conditions: Default::default(), extension: None,
            origin: Some(Origin::Field(ir_analysis::codeptr::Location::cell(0x4000, 8, false))) });
        let items = BTreeMap::from([(at(0x100), reader), (at(0x200), collected()), (at(0x300), collected())]);
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, Some(&initial));
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, Some(&initial), None, &|_| Default::default(),
            Transport { all_image_roots: true, ..Default::default() });
        let site = &joined.records[&at(0x100)][0];
        assert_eq!(site.completeness, if allowed { Completeness::Corroborated } else { Completeness::Open }, "{extra}");
        if allowed {
            assert_eq!(site.targets, [crate::Pc(0, 0x200)]);
            assert_eq!(site.evidence.writers[0].function, crate::Pc(0, 0x300));
        }
    }
    Ok(())
}

#[test]
fn registry_checks_follow_final_sites_not_predecessor_order() -> Result<(),String> {
    let image = ReadOnlyImage::new(&[])?;
    let bytes = [0x200u64, 0x300].map(u64::to_le_bytes).concat();
    let cells = [(0x4000,bytes.as_slice())];
    let initial = ReadOnlyImage::new(&cells)?;
    let owner = at(0x100);
    let catalog = [local(owner,"jump first
      second:
        %a: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64
        call 0:bv32, %a, done
      first:
        %b: bv64 = read_mem[bv64, le, align=1] 0x4008:bv64
        call 0:bv32, %b, second
      done: ret",&image)?,local(at(0x200),"ret",&image)?,local(at(0x300),"ret",&image)?];
    let mut items: BTreeMap<_,_> = catalog.iter().map(|e| (Address::from(e.analysis.entry),collected())).collect();
    let reader = items.get_mut(&owner).expect("caller");
    for (block,cell) in [(BlockId(1),0x4000),(BlockId(2),0x4008)] {
        reader.sources.insert(block,at(owner.pc+u64::from(block.0)).into());
        reader.facts.sites.push(IndirectSite {block,forwarded:false,transfer:Some(Transfer::Context(owner.context)),
            conditions:Default::default(),extension:None,origin:Some(Origin::Field(ir_analysis::codeptr::Location::cell(cell,8,false)))});
    }
    let mut joined = super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
        &|a| items.contains_key(&a),&|pc| items.contains_key(&at(pc)),Some(&image),&|_| Default::default(),
        &BTreeMap::new(),None,Some(&initial));
    assert_eq!(epoch_order(catalog[0].flow.as_ref().expect("flow"),&joined.records[&owner]),Some(vec![1,0]));
    resolve(&catalog,&items,&mut joined,&arch_common::abi::WIN64,&image,Some(&initial),None,&|_| Default::default(),
        Transport {all_image_roots:true,observed_vptr_stability:Some(&BTreeSet::new()),..Default::default()});
    let sites = joined.records.remove(&owner).expect("caller");
    assert_eq!(sites[0].targets,[at(0x200).into()]);
    assert_eq!(sites[1].targets,[at(0x300).into()]);
    {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_joined().indirect_sites = Some(sites);
        fixture.edit_joined().registry_checks = joined.registry_checks.remove(&owner).expect("closed");
        fixture.edit_joined().registry_catalog = crate::ownership::catalog_digest(catalog.iter().map(|f| &f.analysis)).map(Box::new);
        fixture
    }.validate_registries()
}

#[test]
fn singleton_closure_preempts_partial_field_joins_and_checks_every_transfer() -> Result<(), String> {
    use ir_analysis::codeptr::Location;
    let image = ReadOnlyImage::new(&[])?;
    let bytes = [0x200u64, 0x300].map(u64::to_le_bytes).concat();
    let cells = [(0x4000, bytes.as_slice())];
    let initial = ReadOnlyImage::new(&cells)?;
    let normal = Some(Transfer::Context(ContextId(0)));
    for (extra, transfer, all_image_roots, valid) in [
        ("", normal, true, true), ("", normal, false, false), ("", None, true, false),
        ("", Some(Transfer::Context(ContextId(1))), true, false),
        ("write_mem[bv8, le, align=1] 0x4001:bv64, 0:bv8", normal, true, false),
        ("%addr: bv64 = read_reg[1, bv64]\nwrite_mem[bv64, le, align=1] %addr, 0:bv64", normal, true, false),
    ] {
        let read = "%t: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64\ncall 0:bv32, %t, done\ndone: ret";
        let mut catalog = [
            local(at(0x100), read, &image)?, local(at(0x110), read, &image)?,
            local(at(0x200), "ret", &image)?, local(at(0x300), "ret", &image)?,
            local(at(0x400), &format!("write_mem[bv64, le, align=1] 0x4000:bv64, 0x200:bv64
                %copy: bv64 = read_mem[bv64, le, align=1] 0x4008:bv64
                write_mem[bv64, le, align=1] 0x4000:bv64, %copy
                {extra}
                ret"), &image)?,
            local(at(0x500), "write_mem[bv8, le, align=1] 0x5000:bv64, 1:bv8\nret", &image)?,
        ];
        let disjoint = catalog[5].flow.as_mut().expect("disjoint write");
        disjoint.frame_conditions.stack_frame = true;
        disjoint.blocks[0].stores[0].address.as_mut().expect("address").conditions.open_call_preservation = true;
        let location = Location::cell(0x4000, 8, false);
        let mut items: BTreeMap<_, _> = catalog.iter().map(|e| (Address::from(e.analysis.entry), collected())).collect();
        for (addr, transfer) in [(at(0x100), normal), (at(0x110), transfer)] {
            let reader = items.get_mut(&addr).expect("reader");
            reader.sources.insert(BlockId(0), addr.into());
            reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer, conditions: Default::default(),
                extension: None, origin: Some(Origin::Field(location)) });
        }
        let writer = items.get_mut(&at(0x400)).expect("writer");
        let point = Site::Inst(BlockId(0), 0);
        writer.facts.stores.push((point, location, 0x200));
        writer.writer_sources.insert(point, at(0x400).into());
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|pc| items.contains_key(&at(pc)), Some(&image), &|_| Default::default(),
            &BTreeMap::new(), None, Some(&initial));
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, Some(&initial), None, &|_| Default::default(),
            Transport { all_image_roots, ..Default::default() });
        let site = &joined.records[&at(0x100)][0];
        if valid {
            assert_eq!(site.completeness, Completeness::Corroborated);
            assert_eq!(site.targets, [at(0x200).into(), at(0x300).into()]);
            assert_eq!(site.reason, Some(IndirectReason::SingletonGlobalAssumingNoExternalRuntimeRegistrationOverride));
            assert!(site.evidence.conditions.stack_frame && site.evidence.conditions.open_call_preservation);
            let edges = &joined.edges[&at(0x100)];
            assert_eq!(edges[0].kind, EdgeKind::IndirectAbi);
            assert_eq!(edges[1].kind, EdgeKind::IndirectInitialData);
            assert_eq!(site.evidence.writer_accounting.expect("closed").coverage,
                crate::WriterCoverage::ClosedImageObserved { initializer: Some(at(0x200).into()) });
            let header = crate::Header { semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()),
                ..Default::default() };
            site.validate_ownership(&header)?;
            let mut reader = {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_joined().indirect_sites = Some(vec![site.clone()]);
                fixture
            };
            assert!(reader.validate_registries().is_err());
            reader.edit_joined().registry_checks.clone_from(&joined.registry_checks[&at(0x100)]);
            reader.edit_joined().registry_catalog = crate::ownership::catalog_digest(catalog.iter().map(|f| &f.analysis)).map(Box::new);
            reader.validate_registries()?;
            catalog[0].analysis.edit_joined().registry_checks = std::mem::take(&mut reader.edit_joined().registry_checks);
            catalog[0].analysis.edit_joined().registry_catalog = reader.edit_joined().registry_catalog.take();
            crate::ownership::validate_catalog(catalog.iter().map(|f| &f.analysis))?;
            assert!(crate::ownership::validate_catalog(catalog[..5].iter().map(|f| &f.analysis)).is_err());
            catalog[5].analysis.edit_local().unmodeled_here = true;
            assert!(crate::ownership::validate_catalog(catalog.iter().map(|f| &f.analysis)).is_err());
            for mutation in 0..5 {
                let mut altered = site.clone();
                let a = altered.evidence.writer_accounting.as_mut().expect("closed");
                match mutation {
                    0 => a.field.base = crate::FieldBase::Object(at(0x100).into()),
                    1 => a.field.base = crate::FieldBase::Vtable(0x4000),
                    2 => altered.location = Some(0x4008),
                    3 => altered.targets.push(at(0x500).into()),
                    _ => {
                        altered.evidence.writers.clear();
                        a.coverage = crate::WriterCoverage::ClosedImageObserved { initializer: None };
                    }
                }
                assert!(altered.validate_ownership(&header).is_err(), "{mutation}");
            }
        } else if all_image_roots {
            assert_eq!(site.completeness, Completeness::Corroborated);
            assert_eq!(site.targets, [at(0x200).into()]);
            assert_eq!(site.evidence.writer_accounting.expect("observed").coverage, crate::WriterCoverage::OpaqueOrExternal);
            if transfer != normal { assert_eq!(joined.records[&at(0x110)][0].completeness, Completeness::Open); }
        } else {
            assert_eq!(site.completeness, Completeness::Open, "{extra} {transfer:?}");
            assert!(site.targets.is_empty() && site.evidence.writers.is_empty());
        }
    }
    Ok(())
}

#[test]
fn auxiliary_phase1_scan_incomplete_does_not_block_independent_flow_proof() -> Result<(), String> {
    let (owner, method) = (at(0x100), at(0x200));
    let table = [owner.pc, method.pc].map(u64::to_le_bytes).concat();
    let spans = [(0x2000, table.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let stamped = "%p: bv64 = read_reg[1, bv64]
        write_mem[bv64, le, align=1] %p, 0x2000:bv64
        %v: bv64 = read_mem[bv64, le, align=1] %p
        %slot: bv64 = add %v, 8:bv64
        %fn: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %fn, done
      done: ret";
    let unstamped = "%p: bv64 = read_reg[1, bv64]
        %v: bv64 = read_mem[bv64, le, align=1] %p
        %slot: bv64 = add %v, 8:bv64
        %fn: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %fn, done
      done: ret";
    for (body, reason, expected_corroborated) in [
        (stamped, IndirectReason::NoTableStoredAtTheVptrOffsetReachesTheSlot, true),
        (unstamped, IndirectReason::NoTableStoredAtTheVptrOffsetReachesTheSlot, false),
        (stamped, IndirectReason::JoinBudgetCapped, false),
    ] {
        let catalog = [local(owner, body, &image)?, local(method, "ret", &image)?];
        let mut reader = collected();
        reader.sources.insert(BlockId(0), owner.into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0),
            transfer: Some(Transfer::Context(owner.context)), conditions: Default::default(), extension: None,
            origin: Some(Origin::Slot { offset: 8, access: Access { width: Width::B64, endian: Endian::Little, align: 1 },
                vptr: Some(0), linked_table: None }) });
        let items = BTreeMap::from([(owner, reader), (method, collected())]);
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        joined.prefixes.insert(0x2000, leaf::Run::immutable(vec![owner, method]));
        let row = &mut joined.records.get_mut(&owner).expect("owner")[0];
        row.reason = Some(reason);
        row.evidence.scan_incomplete = true;
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(), Transport::default());
        let row = &joined.records[&owner][0];
        if expected_corroborated {
            assert_eq!(row.completeness, Completeness::Corroborated, "{row:?} losses={:?}", joined.losses.get(&owner));
            assert_eq!(row.targets, [method.into()]);
            assert!(!row.evidence.scan_incomplete, "{row:?}");
            assert_eq!(row.virtual_word(), Some((0x2000, 8, method.into())));
        } else {
            assert_eq!(row.completeness, Completeness::Open, "{row:?}");
            assert!(row.targets.is_empty());
            assert!(row.evidence.scan_incomplete, "{row:?}");
            let loss = FlowLoss::for_site(row, &joined.losses[&owner]).expect("loss");
            if reason == IndirectReason::JoinBudgetCapped {
                assert_eq!((loss.blocker, loss.budget), (Blocker::BudgetExhausted, Some(BudgetKind::JoinWork)));
            } else {
                assert_ne!(loss.budget, Some(BudgetKind::JoinWork));
            }
        }
    }
    Ok(())
}

#[test]
fn pe_incomplete_membership_blocks_member_stamp_without_blocking_local_installation() -> Result<(), String> {
    let (ctor_short, ctor_competing, member, local_owner, target_short, target_long, unsupported) =
        (at(0x100), at(0x110), at(0x120), at(0x130), at(0x200), at(0x210), at(0x220));
    let long_words = super::super::MAX_DISPATCH_WORDS as usize + 2;
    let (short_table, local_table, long_table, trunc_table, short_trunc_table) =
        (0x2000u64, 0x3000u64, 0x10000u64, 0x20000u64, 0x30000u64);
    let short_entries = vec![member, target_short];
    let local_entries = vec![local_owner, target_short];
    let mut long_entries = vec![target_long; long_words];
    long_entries[long_words - 1] = member;
    let trunc_entries = vec![unsupported, target_long, member];
    let short_trunc_entries = vec![member, unsupported];
    let tables = BTreeMap::from([
        (short_table, short_entries),
        (local_table, local_entries),
        (long_table, long_entries),
        (trunc_table, trunc_entries),
        (short_trunc_table, short_trunc_entries),
    ]);
    let table_bytes: Vec<(u64, Vec<u8>)> = tables.iter()
        .map(|(&base, entries)| (base, entries.iter().flat_map(|a| a.pc.to_le_bytes()).collect()))
        .collect();
    let spans: Vec<(u64, &[u8])> = table_bytes.iter().map(|(base, b)| (*base, b.as_slice())).collect();
    let image = ReadOnlyImage::new(&spans)?;
    let word = |slot: u64| -> Option<Address> {
        let (&base, entries) = tables.range(..=slot).next_back()?;
        let delta = slot - base;
        delta.is_multiple_of(8).then(|| entries.get((delta / 8) as usize).copied()).flatten()
    };
    let loader = leaf::LeafVtables {
        word: &word,
        leaf_end: &|entry| matches!(entry, e if e == target_short || e == target_long).then_some(entry.pc + 4),
    };
    let ctor_ir = |table| format!("%p: bv64 = read_reg[1, bv64]\nwrite_mem[bv64, le, align=1] %p, {table:#x}:bv64\nret");
    let member_ir = "%p: bv64 = read_reg[1, bv64]
        %v: bv64 = read_mem[bv64, le, align=1] %p
        %slot: bv64 = add %v, 8:bv64
        %fn: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %fn, done
      done: ret";
    let local_ir = format!("%p: bv64 = read_reg[1, bv64]
        write_mem[bv64, le, align=1] %p, {local_table:#x}:bv64
        %v: bv64 = read_mem[bv64, le, align=1] %p
        %slot: bv64 = add %v, 8:bv64
        %fn: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %fn, done
      done: ret");
    let make_ctor = |owner: Address, table: u64| {
        let mut c = collected();
        c.facts.table_stores.push((Site::Inst(BlockId(0), 1), table));
        c.facts.table_store_offsets.push((Site::Inst(BlockId(0), 1), 0));
        c.facts.receiver_table_stores.push((Site::Inst(BlockId(0), 1), Default::default()));
        c.writer_sources.insert(Site::Inst(BlockId(0), 1), owner.into());
        c
    };
    let make_local = || {
        let mut c = collected();
        c.sources.insert(BlockId(0), local_owner.into());
        c.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0),
            transfer: Some(Transfer::Context(local_owner.context)), conditions: Default::default(), extension: None,
            origin: Some(Origin::Slot { offset: 8, access: Access { width: Width::B64, endian: Endian::Little, align: 1 },
                vptr: Some(0), linked_table: None }) });
        c.facts.table_stores.push((Site::Inst(BlockId(0), 1), local_table));
        c.facts.table_store_offsets.push((Site::Inst(BlockId(0), 1), 0));
        c.writer_sources.insert(Site::Inst(BlockId(0), 1), local_owner.into());
        c
    };
    // Member has no Phase 1 dispatch_receivers so Phase 2 World.members alone decides its pin.
    let make_member = || {
        let mut r = collected();
        r.sources.insert(BlockId(0), member.into());
        r.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0),
            transfer: Some(Transfer::Context(member.context)), conditions: Default::default(), extension: None,
            origin: Some(Origin::Slot { offset: 8, access: Access { width: Width::B64, endian: Endian::Little, align: 1 },
                vptr: Some(0), linked_table: None }) });
        r
    };
    let run_case = |competing_table: Option<u64>| -> Result<super::super::Joined, String> {
        let mut catalog = vec![
            local(ctor_short, &ctor_ir(short_table), &image)?,
            local(member, member_ir, &image)?,
            local(local_owner, &local_ir, &image)?,
        ];
        let mut items = BTreeMap::from([
            (ctor_short, make_ctor(ctor_short, short_table)),
            (member, make_member()),
            (local_owner, make_local()),
        ]);
        if let Some(table) = competing_table {
            catalog.push(local(ctor_competing, &ctor_ir(table), &image)?);
            items.insert(ctor_competing, make_ctor(ctor_competing, table));
        }
        let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, Some(loader), &|_| Default::default(), Transport::default());
        Ok(joined)
    };
    // 1. Complete-membership control: single constructor for short_table proves the unique member pin.
    let control = run_case(None)?;
    assert!(!control.membership_incomplete && !control.omitted_members.contains(&member));
    let ctrl_member = &control.records[&member][0];
    assert_eq!(ctrl_member.completeness, Completeness::Corroborated, "{ctrl_member:?}");
    assert_eq!(ctrl_member.targets, [target_short.into()]);
    assert_eq!(ctrl_member.virtual_word(), Some((short_table, 8, target_short.into())));
    // 2. Three competing-table truncations (over-length, unsupported prefix, short truncated):
    //    member pin is withheld, while independent local_owner on distinct local_table still resolves.
    for (competing, expect_incomplete, expect_omitted) in [
        (long_table, true, false),
        (trunc_table, false, true),
        (short_trunc_table, false, true),
    ] {
        let joined = run_case(Some(competing))?;
        assert_eq!(joined.membership_incomplete, expect_incomplete, "table={competing:#x}");
        assert_eq!(joined.omitted_members.contains(&member), expect_omitted, "table={competing:#x}");
        let member_row = &joined.records[&member][0];
        assert_eq!(member_row.completeness, Completeness::Open, "table={competing:#x} {member_row:?}");
        assert!(member_row.targets.is_empty(), "table={competing:#x}");
        assert_eq!(member_row.virtual_word(), None, "table={competing:#x}");
        let local_row = &joined.records[&local_owner][0];
        assert_eq!(local_row.completeness, Completeness::Corroborated, "table={competing:#x} {local_row:?}");
        assert_eq!(local_row.targets, [target_short.into()], "table={competing:#x}");
        assert!(!local_row.evidence.scan_incomplete, "table={competing:#x} {local_row:?}");
        assert_eq!(local_row.virtual_word(), Some((local_table, 8, target_short.into())), "table={competing:#x}");
    }
    Ok(())
}

#[test]
fn capped_parameter_table_scan_preserves_join_refusal_through_flow_resolve() -> Result<(), String> {
    let (caller, burner, victim, target) = (at(0x100), at(0x200), at(0x300), at(0x400));
    let (burn_table, victim_table) = (0x10000u64, 0x30000u64);
    let burn_bases = 1024usize;
    let burn_words = 2048usize;
    let burn_bytes = vec![0u8; (burn_bases + burn_words) * 8];
    let victim_bytes = [target.pc, target.pc].map(u64::to_le_bytes).concat();
    let spans = [(burn_table, burn_bytes.as_slice()), (victim_table, victim_bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let caller_ir = format!("
        write_reg[1, bv64] {victim_table:#x}:bv64
        call 0:bv32, {victim_pc:#x}:bv64, done
      done: ret", victim_pc = victim.pc);
    let victim_ir = "%base: bv64 = read_reg[1, bv64]
        %fn: bv64 = read_mem[bv64, le, align=1] %base
        call 0:bv32, %fn, done
      done: ret";
    let catalog = [
        local(caller, &caller_ir, &image)?,
        local(victim, victim_ir, &image)?,
        local(target, "ret", &image)?,
    ];
    let mut caller_c = collected();
    for b in 0..burn_bases {
        caller_c.facts.table_arguments.push((burner, RegId(1), burn_table + (b as u64) * 8));
    }
    caller_c.facts.table_arguments.push((victim, RegId(1), victim_table));
    let mut burner_c = collected();
    let burn_param = ir_analysis::codeptr::ParameterTable {
        register: RegId(1), offset: 0, stride: 8,
        access: Access { width: Width::B64, endian: Endian::Little, align: 1 },
        address_width: Width::B64,
        bounds: Some((0, (burn_words - 1) as u64)),
        base_extension: None,
        arithmetic: ir_analysis::stride::AddressArithmetic::Native,
    };
    for i in 0..5u32 {
        burner_c.facts.sites.push(IndirectSite {
            forwarded: false, block: BlockId(i),
            transfer: Some(Transfer::Context(burner.context)), conditions: Default::default(), extension: None,
            origin: Some(Origin::ParameterTable(burn_param)),
        });
    }
    let mut victim_c = collected();
    victim_c.sources.insert(BlockId(0), victim.into());
    victim_c.facts.sites.push(IndirectSite {
        forwarded: false, block: BlockId(0),
        transfer: Some(Transfer::Context(victim.context)), conditions: Default::default(), extension: None,
        origin: Some(Origin::ParameterTable(ir_analysis::codeptr::ParameterTable {
            register: RegId(1), offset: 0, stride: 8,
            access: Access { width: Width::B64, endian: Endian::Little, align: 1 },
            address_width: Width::B64,
            bounds: None,
            base_extension: None,
            arithmetic: ir_analysis::stride::AddressArithmetic::Native,
        })),
    });
    let items = BTreeMap::from([
        (caller, caller_c),
        (burner, burner_c),
        (victim, victim_c),
        (target, collected()),
    ]);
    let mut joined = super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
    let pre = &joined.records[&victim][0];
    assert_eq!(pre.completeness, Completeness::Open, "{pre:?}");
    assert!(pre.evidence.scan_incomplete, "{pre:?}");
    assert_eq!(pre.reason, Some(IndirectReason::JoinBudgetCapped), "{pre:?}");
    assert!(joined.profile.join_limited > 0, "{:?}", joined.profile);
    resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(), Transport::default());
    let post = &joined.records[&victim][0];
    assert_eq!(post.completeness, Completeness::Open, "{post:?}");
    assert!(post.targets.is_empty(), "{post:?}");
    assert!(post.evidence.scan_incomplete, "{post:?}");
    assert_eq!(post.reason, Some(IndirectReason::JoinBudgetCapped), "{post:?}");
    let loss = FlowLoss::for_site(post, &joined.losses[&victim]).expect("join_work loss");
    assert_eq!((loss.blocker, loss.budget), (Blocker::BudgetExhausted, Some(BudgetKind::JoinWork)));
    Ok(())
}
