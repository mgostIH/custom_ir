//! Compare semantic observations, never incidental SSA, block or access ordinals.
use super::*;
use crate::{Completeness, FieldRef, Mutation};
use ir_core::ast::BlockId;

fn analyze_ir(roots: &[Address], bodies: &[(Address, &str, usize)], image: &[(u64, &[u8])])
    -> Result<Vec<PublishedSummary>, String> {
    let entries = roots.iter().map(|&pc| (pc, format!("f{}", pc.pc))).collect();
    let limits = Limits { max_functions: 8, max_indirect_targets: 2, ..Default::default() };
    let options = BuildOptions { all_image_roots: Some(true), ..Default::default() };
    let (rows, run) = build_with_options(&entries, &AAPCS, image, limits, options, |entry| {
        discover(&[entry], &AAPCS, image, limits, |a| {
            let Some(&(_, text, len)) = bodies.iter().find(|e| e.0 == a) else { return Ok(None) };
            let body = parse(text)?;
            let mut origins = Provenance::new();
            for i in 0..body.blocks.len() {
                origins.insert(Site::Term(BlockId(i as u32)), [SourceInst { address: a, bytes: [0; 4].into() }].into());
            }
            Ok(Some(Lifted::new(body, origins, len)))
        }, None)
    })?;
    assert_eq!(run.failed_functions, 0, "{rows:?}");
    Ok(rows)
}

// Reorder independent definitions or move blocks without changing successor labels.
fn ordered(left: &str, right: &str, reverse: bool) -> String {
    if reverse { format!("{right}\n{left}") } else { format!("{left}\n{right}") }
}

#[test]
fn guarded_rom_dispatch_cannot_close_over_a_missing_word() -> Result<(), String> {
    let bytes = [0x2000u32, 0x3000].map(u32::to_le_bytes).concat();
    let image = [(0x8000, bytes.as_slice())];
    let leaf = "fn @leaf() -> () { entry: ret }";
    let hit = "hit:
        %off: bv32 = shl %idx, 2:bv32
        %addr: bv32 = add 0x8000:bv32, %off
        %target: bv32 = read_mem[bv32, le, align=4] %addr
        call 0:bv32, %target, done";
    for (limit, reverse, flip) in [(2,false,false), (2,true,false), (2,true,true), (3,false,false), (4097,true,true)] {
        let branch = if flip { format!("ule {limit}:bv32, %idx\nbr_if %out, miss, hit") }
            else { format!("ult %idx, {limit}:bv32\nbr_if %out, hit, miss") };
        let body = format!("fn @dispatch() -> () {{ entry:
            %idx: bv32 = read_reg[0, bv32]
            %out: bv1 = {branch}
            {}
            done: ret }}", ordered(hit, "miss: ret", reverse));
        let rows = analyze_ir(&[GETTER, CALLER, BIG], &[(GETTER,&body,4),(CALLER,leaf,4),(BIG,leaf,4)], &image)?;
        let [site] = rows[0].joined().indirect_sites.as_deref().expect("site inventory") else { panic!("expected one dispatch") };
        if limit == 2 {
            assert_eq!(site.completeness, Completeness::Exhaustive, "{body}: {site:?}");
            assert_eq!(site.targets, [CALLER.into(), BIG.into()]);
        } else {
            assert_ne!(site.completeness, Completeness::Exhaustive, "{body}: {site:?}");
        }
    }
    Ok(())
}

#[test]
fn foreign_local_entrance_opens_otherwise_closed_caller_lane() -> Result<(), String> {
    let before = Address { pc: GETTER.pc - 4, ..GETTER };
    let getter = "fn @get() -> () { entry: %n: bv32 = read_reg[0, bv32]\nwrite_reg[1, bv32] %n\nret }";
    let call = "fn @root() -> () { entry: write_reg[0, bv32] 3:bv32\ncall 0:bv32, 4096:bv32, end\nend: ret }";
    for (text, len) in [
        ("fn @adjacent() -> () { entry: ret }", 4),
        // Two instructions lifted as one local window: the second is the getter entry.
        ("fn @adjacent() -> () { entry: write_reg[0, bv32] 9:bv32\n%n: bv32 = read_reg[0, bv32]\nwrite_reg[1, bv32] %n\nret }", 8),
    ] {
        let rows = analyze_ir(&[before, CALLER], &[(before,text,len),(GETTER,getter,4),(CALLER,call,4)], &[])?;
        let row = rows.iter().find(|r| r.entry == GETTER.into()).expect("helper");
        let evidence = row.joined().caller_ranges.as_ref().expect("direct caller");
        assert_eq!(evidence.registers[0].unsigned, (3,3));
        assert_eq!(evidence.callers_closed, len == 4, "{row:?}");
        assert_eq!(row.joined().unknown_callers, len != 4);
    }
    Ok(())
}

#[test]
fn payload_joins_preserve_both_sources_and_modular_risk() -> Result<(), String> {
    for (reverse, swap_objects) in [(false,false), (true,false), (false,true), (true,true)] {
        let reads = ordered("%x: bv8 = read_mem[bv8, le, align=1] 8192:bv32",
            "%y: bv8 = read_mem[bv8, le, align=1] 8193:bv32", swap_objects);
        for (expr, effect) in [("%x",Mutation::Clamp), ("%next",Mutation::Computed)] {
            let left = "left: jump merge(%sat)";
            let right = "right: jump merge(%y)";
            let body = format!("fn @payload() -> () {{ entry:
                %flag: bv1 = read_input[1, bv1]
                {reads}
                %next: bv8 = add %x, 1:bv8
                %small: bv1 = ult {expr}, 10:bv8
                %sat: bv8 = select %small, {expr}, 10:bv8
                write_mem[bv8, le, align=1] 8200:bv32, %sat
                write_mem[bv8, le, align=1] 8201:bv32, %next
                br_if %flag, left, right
                {}
                merge(%v: bv8): write_mem[bv8, le, align=1] 8202:bv32, %v
                ret }}", ordered(left,right,reverse));
            let rows = analyze_ir(&[GETTER], &[(GETTER,&body,4)], &[])?;
            let row = &rows[0];
            assert!(!row.local().field_deps_truncated && !row.local().field_payload_incomplete);
            let addr = |reference| {
                let FieldRef::Global(i) = reference else { panic!("unexpected parameter dependency") };
                let access = &row.local().accesses[i as usize];
                access.base.wrapping_add_signed(access.offset)
            };
            let deps: BTreeSet<_> = row.local().field_deps.iter().map(|d|
                (addr(d.write), addr(d.read.expect("payload")), d.effect, d.effect.may_wrap())).collect();
            assert_eq!(deps, BTreeSet::from([(8200,8192,effect,expr == "%next"),
                (8201,8192,Mutation::AffineInc,true), (8202,8192,Mutation::Computed,true),
                (8202,8193,Mutation::Computed,true)]), "{body}");
        }
    }
    Ok(())
}
