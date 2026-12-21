use ir_analysis::value::{optimize_with_fact_sources, optimize_with_facts};
use ir_core::{ast::{BlockId, ContextId, Op}, provenance::{Address, Bundle, Provenance, Site, SourceInst}, text::parse};

fn at(pc: u64) -> Bundle {
    vec![SourceInst { address: Address { context: ContextId(0), pc }, bytes: Box::new([0; 4]) }].into()
}

#[test]
fn a_removed_pure_expression_does_not_move_its_pc_onto_a_memory_observation() -> Result<(), String> {
    let f = parse("fn @tracked(%addr: bv32, %v: bv8) -> (bv32) {
        start:
          %extended: bv32 = zext[bv32] %v
          %masked: bv32 = and %extended, 65535:bv32
          write_mem[bv32, le, align=4] %addr, %masked
          jump reload
        reload:
          %x: bv32 = read_mem[bv32, le, align=4] %addr
          ret %x
    }")?;
    let a = BlockId(0);
    let b = BlockId(1);
    let provenance = Provenance::from([
        (Site::Inst(a, 1), at(0x10)), (Site::Inst(a, 2), at(0x14)),
        (Site::Term(a), at(0x18)), (Site::Inst(b, 0), at(0x1c)), (Site::Term(b), at(0x20))
    ]);
    let expected = optimize_with_facts(f.clone())?;
    let (f, origins) = optimize_with_fact_sources(ir_passes::VerifiedBody::canonical(f, provenance)?)?.body.into_parts();
    assert_eq!(f, expected);
    assert_eq!(f.blocks.len(), 1);
    for (i, inst) in f.blocks[0].insts.iter().enumerate() {
        let pc = origins.get(&Site::Inst(a, i)).map(|bundle| bundle[0].address.pc);
        if matches!(inst.op, Op::WriteMem(_)) { assert_eq!(pc, Some(0x14)); }
        else if matches!(inst.op, Op::ReadMem(_)) { assert_eq!(pc, Some(0x1c)); }
        else { assert_eq!(pc, None); }
    }
    assert_eq!(origins[&Site::Term(a)][0].address.pc, 0x20);
    Ok(())
}

#[test]
fn clean_cse_shares_all_adc_results_but_never_an_input_event() -> Result<(), String> {
    use ir_analysis::{view::IrView, frame::FrameContract, view::prepare};
    use ir_passes::saturate::RulePacks;
    let f = parse("fn @again(%x: bv8, %y: bv8, %in: bv1) -> (bv8,bv1,bv1,bv8,bv1,bv1,bv8,bv8) {
        entry:
          %s: bv8, %c: bv1, %v: bv1 = adc %x, %y, %in
          %a: bv8 = read_input[1, bv8]
          %t: bv8, %d: bv1, %o: bv1 = adc %x, %y, %in
          %b: bv8 = read_input[1, bv8]
          ret %s, %c, %v, %t, %d, %o, %a, %b
    }")?;
    let entry = BlockId(0);
    let src = Provenance::from([(Site::Inst(entry, 1), at(8)), (Site::Inst(entry, 3), at(12))]);
    let (clean, src) = prepare(&f, &src, &arch_common::abi::AAPCS, FrameContract::StrictFlatMemory,
        IrView::Clean { packs: RulePacks::for_gba(), private_stack: false })?;
    let b = &clean.blocks[0];
    assert_eq!(b.insts.len(), 3);
    assert_eq!(b.insts[0].op, Op::Adc);
    let ir_core::ast::Term::Return(args) = &b.term else { panic!("missing outputs") };
    assert_eq!(args[0..3], args[3..6]);
    assert_ne!(args[6], args[7]);
    assert_eq!(src[&Site::Inst(entry, 1)], at(8));
    assert_eq!(src[&Site::Inst(entry, 2)], at(12));
    Ok(())
}
