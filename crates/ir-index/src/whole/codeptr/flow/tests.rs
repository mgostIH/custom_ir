use super::*;
use ir_analysis::{codeptr::{flow, Facts, Evaluations}, frame::FrameContract};
use ir_core::{ast::{ContextId, Op}, provenance::{Provenance, Site, SourceInst}, text::parse};

fn at(pc: u64) -> Address { Address { context: ContextId(0), pc } }

fn local(owner: Address, text: &str, image: &ReadOnlyImage<'_>) -> Result<CatalogEntry, String> {
    let body = parse(&format!("fn @local() -> () {{ entry: {text} }}"))?;
    let mut sources = Provenance::new();
    for (i, b) in body.blocks.iter().enumerate() {
        for (j, op) in b.insts.iter().enumerate() {
            if matches!(op.op, Op::WriteMem(_)) {
                sources.insert(Site::Inst(BlockId(i as u32), j), vec![SourceInst {
                    address: at(owner.pc + j as u64), bytes: Box::default(),
                }].into());
            }
        }
    }
    let mut item = CatalogEntry::new(owner, String::new());
    item.flow = flow::collect(&body, owner, &arch_x86::WIN64, image, FrameContract::AbiPrivateLocals, &sources);
    Ok(item)
}

fn collected() -> Collected {
    Collected { facts: Facts::default(), sources: BTreeMap::new(), writer_sources: BTreeMap::new(),
        discovery: Default::default(), callbacks: Default::default() }
}

#[test]
fn returned_constructor_replaces_base_and_requires_validated_prefix() -> Result<(), String> {
    let (owner, constructor, wrapper, method) = (at(0x100), at(0x200), at(0x300), at(0x400));
    let bytes = [owner.pc, method.pc].map(u64::to_le_bytes).concat();
    let spans = [(0x2000, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    for (kill, prefix, expected) in [("", true, true), ("", false, false),
        ("write_mem[bv8, le, align=1] %p, 0:bv8", true, false)] {
        let catalog = [
            local(constructor, &format!("
                %p: bv64 = read_reg[1, bv64]
                write_mem[bv64, le, align=1] %p, 0x1000:bv64
                write_mem[bv64, le, align=1] %p, 0x2000:bv64
                {kill}
                write_reg[0, bv64] %p
                ret"), &image)?,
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
        reader.facts.sites.push(IndirectSite { block, transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        let mut stores = collected();
        let site = Site::Inst(BlockId(0), 2);
        stores.facts.table_stores.push((site, 0x2000));
        stores.facts.table_store_offsets.push((site, 0));
        let items = BTreeMap::from([(constructor, stores), (owner, reader), (method, collected())]);
        let loader = leaf::LeafVtables { word: &|slot| match slot {
            0x2000 if prefix => Some(owner), 0x2008 => Some(method), _ => None,
        }, leaf_end: &|_| None };
        let mut joined = super::super::join(&items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(),
            &BTreeMap::new(), Some(loader), None);
        resolve(&catalog, &items, &mut joined, &arch_x86::WIN64, &image, None, Some(loader), &|_| Default::default());
        let row = &joined.records[&owner][0];
        if expected {
            assert_eq!(row.targets, [method.into()]);
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert!(row.evidence.conditions.open_call_preservation);
            assert_eq!(row.evidence.writers[0].base, 0x2008);
        } else {
            assert_eq!(row.completeness, Completeness::Open);
            assert_eq!(joined.profile.flow_prefix_blocked, usize::from(!prefix));
        }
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
    let bodies = catalog.iter().map(|item| (Address::from(item.wire.entry), (item.flow.as_ref().expect("L1 slice"), &item.wire))).collect();
    let mut world = World { bodies, callers: BTreeMap::new(), members: BTreeMap::new(), publications: BTreeMap::new(),
        prefixes: &BTreeMap::new(), tables: BTreeSet::new(), image: &image, initial: None, loader: None,
        premises: &|_| Default::default(), this: RegId(1), width: Width::B64 };
    world.index();
    let mut work = Work { remaining: MAX_SITE_WORK, pending: Vec::new(), tables: BTreeMap::new() };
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
            call 0:bv32, 2:bv64, first
          first:
            %child: bv64 = read_reg[0, bv64]
            %left: bv64 = add %parent, 8:bv64
            write_mem[bv64, le, align=1] %left, %child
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
    let bodies = catalog.iter().map(|item| (Address::from(item.wire.entry), (item.flow.as_ref().expect("L1 slice"), &item.wire))).collect();
    let mut world = World { bodies, callers: BTreeMap::new(), members: BTreeMap::new(), publications: BTreeMap::new(),
        prefixes: &BTreeMap::new(), tables: BTreeSet::new(), image: &image, initial: None, loader: None,
        premises: &|_| Default::default(), this: RegId(1), width: Width::B64 };
    let body = world.bodies[&at(1)].0;
    let writer = Writer::new(at(1), BlockId(0), &body.blocks[0].stores[0]).expect("parent store");
    let object = Path::new(Base::Entry(RegId(1)));
    world.members.insert(at(4), vec![Anchor { object, table: 0x4000, writer }]);
    for (offset, expected) in [(8, vec![0x5000]), (16, vec![0x6000]), (24, vec![])] {
        let query = Demand::new(at(4), At::end(BlockId(0)), object).prepend(0)
            .and_then(|d| d.prepend(offset)).expect("two loads");
        let mut work = Work { remaining: MAX_SITE_WORK, pending: Vec::new(), tables: BTreeMap::new() };
        world.providers(query, &mut work).expect("bounded field lookup");
        assert_eq!(work.tables.keys().copied().collect::<Vec<_>>(), expected);
        work.remaining = 1;
        assert!(world.providers(query, &mut work).is_none());
    }
    Ok(())
}
