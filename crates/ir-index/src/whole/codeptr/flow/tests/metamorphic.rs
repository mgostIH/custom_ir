//! Same dispatch through a private spill, an arena field or an indexed pool.
//! Use the actual join: a recovered definition is never an exhaustive target set.
use super::*;

#[test]
fn abstention_callback_catalog_order_and_conflicting_writer() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let writer = |owner, target| local(at(owner),
        &format!("write_mem[bv64, le, align=1] 0x4000:bv64, {target}:bv64\nret"), &image);
    for conflict in [false, true] {
        let dispatch = |reverse| {
            let mut catalog = vec![local(at(512), "ret", &image)?, local(at(520), "ret", &image)?, writer(768,512)?];
            if conflict { catalog.push(writer(776,520)?); }
            if reverse { catalog.reverse(); }
            callback_site(catalog, &image)
        };
        let site = dispatch(false)?;
        assert_eq!(site, dispatch(true)?);
        assert_eq!(site.completeness, Completeness::Corroborated);
        assert_eq!(site.evidence.writer_accounting.expect("writers").coverage, crate::WriterCoverage::OpaqueOrExternal);
        let all = [at(512).into(), at(520).into()];
        assert_eq!(site.targets, all[..1+usize::from(conflict)]);
    }
    Ok(())
}

#[test]
fn spill_and_object_layouts_preserve_only_intact_dispatch_evidence() -> Result<(), String> {
    let (owner, method) = (at(0x100), at(0x200));
    for abi in [&arch_common::abi::AAPCS, &arch_common::abi::WIN64] {
        let bits = abi.pointer_width.bits();
        let w = format!("bv{bits}");
        let bytes = usize::from(bits / 8);
        let table: Vec<_> = [owner.pc, method.pc].into_iter().flat_map(|x| x.to_le_bytes().into_iter().take(bytes)).collect();
        let spans = [(0x4000, table.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let sp = abi.stack_pointer.0;
        for (reg, depth) in [(1, 16), (2, 48)] {
            for layout in ["direct", "arena", "pool"] {
                let address = match layout {
                    "direct" => "%obj".to_owned(),
                    "arena" => "%field".to_owned(),
                    _ => "%cell".to_owned(),
                };
                for mutation in ["intact", "escape", "partial", "overwrite", "alias"] {
                    let before = match mutation {
                        "escape" => format!("write_reg[{}, {w}] %spill", abi.args[3].0),
                        "partial" => "write_mem[bv8, le, align=1] %spill, 1:bv8".into(),
                        "overwrite" => format!("write_mem[{w}, le, align=1] %spill, 0:{w}"),
                        _ => String::new(),
                    };
                    let after = if mutation == "alias" {
                        format!("write_mem[{w}, le, align=1] {address}, 0:{w}")
                    } else { String::new() };
                    let program = format!("
                        %obj: {w} = read_reg[{reg}, {w}]
                        %sp: {w} = read_reg[{sp}, {w}]
                        %spill: {w} = sub %sp, {depth}:{w}
                        write_mem[{w}, le, align=1] %spill, %obj
                        {before}
                        %copy: {w} = read_mem[{w}, le, align=1] %spill
                        %field: {w} = add %obj, 32:{w}
                        %index: {w} = read_reg[8, {w}]
                        %bit: {w} = and %index, 1:{w}
                        %stride: {w} = mul %bit, {bytes}:{w}
                        %cell: {w} = add %obj, %stride
                        write_mem[{w}, le, align=1] {address}, 0x4000:{w}
                        {after}
                        %other: {w} = add %copy, 32:{w}
                        %offset: {w} = add %copy, %stride
                        %table: {w} = read_mem[{w}, le, align=1] {read}
                        %slot: {w} = add %table, {bytes}:{w}
                        %ptr: {w} = read_mem[{w}, le, align=1] %slot
                        call 0:bv32, %ptr, end
                      end: ret", read = match layout { "direct" => "%copy", "arena" => "%other", _ => "%offset" });
                    let catalog = [local_abi(owner, &program, abi)?];
                    let mut reader = collected();
                    let block = BlockId(0);
                    reader.sources.insert(block, owner.into());
                    reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(owner.context)),
                        conditions: Default::default(), extension: None, origin: None });
                    let stamp = Site::Inst(block, 10 + usize::from(!before.is_empty()));
                    reader.facts.table_stores.push((stamp, 0x4000));
                    reader.facts.table_store_offsets.push((stamp, 0));
                    let items = BTreeMap::from([(owner, reader), (method, collected())]);
                    let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
                        &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
                    resolve(&catalog, &items, &mut joined, abi, &image, None, None, &|_| Default::default(), Transport::default());
                    let row = &joined.records[&owner][0];
                    let case = format!("{w} {reg} {layout} {mutation}");
                    if mutation == "intact" {
                        assert_eq!(row.completeness, Completeness::Corroborated, "{case}");
                        assert_eq!(row.targets, [method.into()], "{case}");
                    } else {
                        assert_eq!(row.completeness, Completeness::Open, "{case}");
                        assert!(row.targets.is_empty() && !joined.targets.contains(&method), "{case}");
                    }
                }
            }
        }
    }
    Ok(())
}
