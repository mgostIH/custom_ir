//! Reachability and assertions at block terminators over the path projection.
use std::borrow::Cow;

use ir_analysis::view::PreparedFunction;
use ir_core::{
    ast::{BlockId, Bits, Function, Operand, ValueId, Width},
    provenance::Site,
    text::parse,
};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{BigInt, Budget, Cause, Cmp, Loss, Rhs, Scope, Unknown, Verdict, Witness, assert, reach},
    path::Limits,
};

/// An imprecise verdict whose first loss is instruction `index` of `block`.
fn imprecise(block: u32, index: usize, cause: Cause) -> Verdict {
    Verdict::Unknown(Unknown::Imprecise(Some(Loss { site: Site::Inst(BlockId(block), index), cause })))
}

fn verdicts(f: &Function, image: &ReadOnlyImage<'_>, run: impl FnOnce(&Scope<'_, '_>) -> Result<Vec<Verdict>, String>) -> Result<Vec<Verdict>, String> {
    let prepared = PreparedFunction::new(Cow::Borrowed(f), image, None, false)?;
    run(&Scope::new(&prepared, Limits::default()))
}

fn value(id: u32) -> Operand {
    Operand::Value(ValueId(id))
}

/// `x * x` is 0 or 1 modulo 4, which only bit-level reasoning shows.
const SQUARES: &str = "fn @squares(%x: bv8) -> bv8 {
  entry:
    %square: bv8 = mul %x, %x
    %low: bv8 = and %square, 3:bv8
    %two: bv1 = eq %low, 2:bv8
    br_if %two, impossible, possible
  impossible:
    ret 0:bv8
  possible:
    %big: bv1 = ult 200:bv8, %x
    br_if %big, large, small
  large:
    ret %x
  small:
    ret %low
}";

#[test]
fn reachability_is_proved_or_witnessed() -> Result<(), String> {
    let f = parse(SQUARES)?;
    let image = ReadOnlyImage::new(&[])?;
    let [impossible, large] = verdicts(&f, &image, |scope| Ok(vec![reach(scope, BlockId(1))?, reach(scope, BlockId(3))?]))?
        .try_into().map_err(|_| "two verdicts")?;
    assert_eq!(impossible, Verdict::Proved);
    let Verdict::Witnessed(replayed) = large else { return Err(format!("{large:?}")) };
    let Witness { params, .. } = replayed.candidate();
    assert!(params[0].low_u64() > 200, "{params:?}");
    Ok(())
}

#[test]
fn proof_facts_cannot_move_from_a_dead_branch_to_a_live_one() -> Result<(), String> {
    let live_text = "fn @branch(%x: bv8) -> bv8 {
      entry:
        %pick: bv1 = eq 0:bv8, 0:bv8
        br_if %pick, target, other
      target:
        ret %x
      other:
        ret 7:bv8
    }";
    // The bodies have identical block and value numbering; only the predicate differs.
    let dead = parse(&live_text.replace("eq 0:bv8, 0:bv8", "eq 0:bv8, 1:bv8"))?;
    let live = parse(live_text)?;
    let image = ReadOnlyImage::new(&[])?;
    let dead = PreparedFunction::new(Cow::Owned(dead), &image, None, false)?;
    let live = PreparedFunction::new(Cow::Owned(live), &image, None, false)?;
    let (dead, live) = (Scope::new(&dead, Limits::default()), Scope::new(&live, Limits::default()));
    assert!(!dead.facts().reachable(BlockId(1)));
    assert!(live.facts().reachable(BlockId(1)));
    let at = BlockId(1);
    let assertion = |scope: &Scope<'_, '_>| assert(scope, at, &value(0), Cmp::Eq, Rhs::constant(7));
    assert_eq!(reach(&dead, at)?, Verdict::Proved);
    assert_eq!(assertion(&dead)?, Verdict::Proved);
    assert!(matches!(reach(&live, at)?, Verdict::Witnessed(_)));
    assert!(matches!(assertion(&live)?, Verdict::Witnessed(_)));
    Ok(())
}

#[test]
fn wide_witnesses_keep_every_bit() -> Result<(), String> {
    let f = parse("fn @wide(%x: bv128) -> () {
      entry:
        %hit: bv1 = eq %x, 0x10000000000000000:bv128
        br_if %hit, yes, no
      yes:
        ret
      no:
        ret
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let [hit] = verdicts(&f, &image, |scope| Ok(vec![reach(scope, BlockId(1))?]))?.try_into().map_err(|_| "one verdict")?;
    let Verdict::Witnessed(replayed) = hit else { return Err(format!("{hit:?}")) };
    let Witness { params, .. } = replayed.candidate();
    let width = Width::new(128).ok_or("width")?;
    assert_eq!(params.as_slice(), [Bits::parse(width, "0x10000000000000000")?]);
    Ok(())
}

#[test]
fn assertions_are_proved_or_refuted_with_the_value() -> Result<(), String> {
    let f = parse(SQUARES)?;
    let image = ReadOnlyImage::new(&[])?;
    // %low is a square modulo 4 at the `small` return: never 2 or 3.
    let low = value(2);
    let results = verdicts(&f, &image, |scope| Ok(vec![
        assert(scope, BlockId(4), &low, Cmp::Ule, Rhs::constant(1))?,
        assert(scope, BlockId(4), &low, Cmp::Eq, Rhs::constant(0))?,
        assert(scope, BlockId(3), &value(0), Cmp::Ugt, Rhs::constant(200))?,
    ]))?;
    assert_eq!(results[0], Verdict::Proved);
    let Verdict::Witnessed(replayed) = &results[1] else { return Err(format!("{:?}", results[1])) };
    let Witness { values, params, .. } = replayed.candidate();
    let [v] = values.as_slice() else { return Err(format!("{values:?}")) };
    assert_eq!(v.low_u64(), 1);
    assert_eq!(params[0].low_u64() % 2, 1, "odd squares are 1 modulo 4");
    assert_eq!(results[2], Verdict::Proved);
    assert!(verdicts(&f, &image, |scope| Ok(vec![assert(scope, BlockId(4), &low, Cmp::Eq, Rhs::constant(256))?])).is_err());
    Ok(())
}

#[test]
fn register_observation_at_a_loop_header_includes_the_backedge() -> Result<(), String> {
    use ir_core::{ast::{RegId, Term}, provenance::Provenance};
    use ir_sat::check::register_at_terminator;

    let mut f = parse("fn @loop_state() -> () {
        entry:
            write_reg[2, bv8] 5:bv8
            jump header(1:bv1)
        header(%again: bv1):
            br_if %again, next, done
        next:
            write_reg[2, bv8] 9:bv8
            jump header(0:bv1)
        done:
            ret
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let input = ir_passes::VerifiedBody::new(f, Provenance::default(), &ir_passes::ObservationContract::observing_terminators(ir_core::MemoryContract::Normal, ir_passes::HostBus::GenericBus))?;
    f = ir_passes::canonicalize(input, &image)?.transformed.body.into_parts().0;
    let at = BlockId(f.blocks.iter().position(|b| matches!(b.term, Term::BranchIf { .. }))
        .ok_or("missing loop header")? as u32);
    let r2 = register_at_terminator(&f, at, RegId(2))?;
    let exit = BlockId(f.blocks.iter().position(|b| matches!(b.term, Term::Return(_)))
        .ok_or("missing loop exit")? as u32);
    let exit_r2 = register_at_terminator(&f, exit, RegId(2))?;
    let results = verdicts(&f, &image, |scope| Ok(vec![
        assert(scope, at, &r2, Cmp::Ule, Rhs::constant(9))?,
        assert(scope, at, &r2, Cmp::Eq, Rhs::constant(5))?,
        assert(scope, exit, &exit_r2, Cmp::Eq, Rhs::constant(5))?,
    ]))?;
    assert_eq!(results[0], Verdict::Proved);
    assert_ne!(results[1], Verdict::Proved, "r2 changes on the second visit to the header");
    let Verdict::Witnessed(witness) = &results[2] else { return Err(format!("{results:?}")) };
    assert_eq!(witness.values, [Bits::from_u64(Width::B8, 9)]);
    Ok(())
}

#[test]
fn immutable_table_loads_are_rom_reads() -> Result<(), String> {
    // A 256-entry halfword table indexed by a byte: entry i is 3 * i + 1.
    let table: Vec<u8> = (0..256u16).flat_map(|i| (3 * i + 1).to_le_bytes()).collect();
    let ranges = [(0x1000, table.as_slice())];
    let image = ReadOnlyImage::new(&ranges)?;
    let f = parse("fn @lookup(%i: bv8) -> bv16 {
      entry:
        %index: bv32 = zext[bv32] %i
        %offset: bv32 = shl %index, 1:bv32
        %address: bv32 = add %offset, 0x1000:bv32
        %entry: bv16 = read_mem[bv16, le, align=2] %address
        ret %entry
    }")?;
    let entry = value(4);
    let results = verdicts(&f, &image, |scope| Ok(vec![
        assert(scope, BlockId(0), &entry, Cmp::Ule, Rhs::constant(766))?,
        assert(scope, BlockId(0), &entry, Cmp::Ne, Rhs::constant(3 * 77 + 1))?,
        assert(scope, BlockId(0), &entry, Cmp::Ne, Rhs::constant(2))?,
    ]))?;
    assert_eq!(results[0], Verdict::Proved, "the largest entry is 3 * 255 + 1");
    let Verdict::Witnessed(replayed) = &results[1] else { return Err(format!("{:?}", results[1])) };
    let Witness { params, values, .. } = replayed.candidate();
    let [v] = values.as_slice() else { return Err(format!("{values:?}")) };
    assert_eq!((params[0].low_u64(), v.low_u64()), (77, 232));
    assert_eq!(results[2], Verdict::Proved, "no entry is 2");
    Ok(())
}

#[test]
fn unmodeled_values_never_yield_witnesses() -> Result<(), String> {
    let f = parse("fn @device() -> bv8 {
      entry:
        %d: bv8 = device_read[3, bv8]
        %masked: bv8 = and %d, 15:bv8
        ret %masked
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let results = verdicts(&f, &image, |scope| Ok(vec![
        assert(scope, BlockId(0), &value(1), Cmp::Ult, Rhs::constant(16))?,
        assert(scope, BlockId(0), &value(1), Cmp::Ult, Rhs::constant(8))?,
    ]))?;
    assert_eq!(results[0], Verdict::Proved, "a sound bound needs no exact model");
    assert!(matches!(results[1], Verdict::Unknown(_)), "{:?}", results[1]);
    Ok(())
}

/// Havoc is any value no execution determines: no verdict rests on it, on a
/// straight path or past a loop that induction covers.
#[test]
fn havoc_values_never_yield_verdicts() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let straight = parse("fn @straight() -> bv8 {
      entry:
        %h: bv8 = havoc[bv8]
        %out: bv8 = and %h, 7:bv8
        ret %out
    }")?;
    let looped = parse("fn @looped(%n: bv8) -> bv8 {
      entry:
        %h: bv8 = havoc[bv8]
        jump head(0:bv8)
      head(%i: bv8):
        %more: bv1 = ult %i, %n
        br_if %more, body, exit
      body:
        %next: bv8 = add %i, 1:bv8
        jump head(%next)
      exit:
        %out: bv8 = and %h, 7:bv8
        ret %out
    }")?;
    for (f, block, out) in [(&straight, 0, 1), (&looped, 3, 5)] {
        let results = verdicts(f, &image, |scope| Ok(vec![assert(scope, BlockId(block), &value(out), Cmp::Ule, Rhs::constant(7))?]))?;
        assert!(matches!(results[0], Verdict::Unknown(_)), "{}: {:?}", f.name, results[0]);
    }
    Ok(())
}

/// A callee-style spill below the entry stack pointer before the branch; nothing reads
/// the spilled value, but the store's address decides whether the path is valid.
const SPILL: &str = "fn @spill(%x: bv32) -> bv32 {
  entry:
    %sp: bv32 = read_reg[13, bv32]
    %slot: bv32 = sub %sp, 8:bv32
    write_mem[bv32, le, align=4] %slot, %x
    %big: bv1 = ult 100:bv32, %x
    br_if %big, large, small
  large:
    ret %x
  small:
    ret 0:bv32
}";

fn frame_verdicts(f: &Function, private: bool, run: impl FnOnce(&Scope<'_, '_>) -> Result<Vec<Verdict>, String>) -> Result<Vec<Verdict>, String> {
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(f), &image, private.then_some(&arch_common::abi::AAPCS), false)?;
    run(&Scope::new(&prepared, Limits::default()))
}

#[test]
fn private_stack_stores_keep_later_queries_exact() -> Result<(), String> {
    let f = parse(SPILL)?;
    let queries = |scope: &Scope<'_, '_>| Ok(vec![
        reach(scope, BlockId(1))?,
        assert(scope, BlockId(1), &value(0), Cmp::Ugt, Rhs::constant(100))?,
        assert(scope, BlockId(1), &value(0), Cmp::Ugt, Rhs::constant(200))?,
    ]);
    let [reached, proved, refuted] = frame_verdicts(&f, true, queries)?.try_into().map_err(|_| "three verdicts")?;
    let Verdict::Witnessed(replayed) = reached else { return Err(format!("{reached:?}")) };
    let Witness { params, .. } = replayed.candidate();
    assert!(params[0].low_u64() > 100, "{params:?}");
    assert_eq!(proved, Verdict::Proved);
    let Verdict::Witnessed(replayed) = refuted else { return Err(format!("{refuted:?}")) };
    let Witness { values, .. } = replayed.candidate();
    let [v] = values.as_slice() else { return Err(format!("{values:?}")) };
    assert!((101..=200).contains(&v.low_u64()), "{v:?}");
    // Spilled and reloaded: exact through the frame, an unmodeled load without it.
    let reload = parse(&SPILL.replace(
        "%big: bv1 = ult 100:bv32, %x",
        "%back: bv32 = read_mem[bv32, le, align=4] %slot\n    %big: bv1 = ult 100:bv32, %back",
    ))?;
    let [exact] = frame_verdicts(&reload, true, |scope| Ok(vec![reach(scope, BlockId(1))?]))?
        .try_into().map_err(|_| "one verdict")?;
    let Verdict::Witnessed(replayed) = exact else { return Err(format!("{exact:?}")) };
    let Witness { params, .. } = replayed.candidate();
    assert!(params[0].low_u64() > 100, "{params:?}");
    let [unmodeled] = frame_verdicts(&reload, false, |scope| Ok(vec![reach(scope, BlockId(1))?]))?
        .try_into().map_err(|_| "one verdict")?;
    assert!(matches!(unmodeled, Verdict::Unknown(_)), "{unmodeled:?}");
    Ok(())
}

/// Review regression: a fixed-address load may read a byte a private-frame store wrote
/// (the entry SP is abstract, so the stack may alias it); the store's value reaches
/// the load there, and dependence on it is never claimed absent.
#[test]
fn private_frame_stores_reach_aliasing_fixed_ram_loads() -> Result<(), String> {
    let f = parse("fn @alias(%p: bv32) -> bv8 {
      entry:
        %sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = sub %sp, 8:bv32
        write_mem[bv32, le, align=4] %slot, %p
        %b: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
        ret %b
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, Some(&arch_common::abi::AAPCS), true)?;
    let scope = Scope::new(&prepared, Limits::default());
    let verdict = ir_sat::dep::analyze(&scope, BlockId(0), &value(3), ir_sat::dep::Input::Parameter(ValueId(0), None))?;
    assert!(!matches!(verdict, ir_sat::dep::Verdict::Independent | ir_sat::dep::Verdict::Unreachable), "{verdict:?}");
    Ok(())
}

/// An unused load (a literal-pool read, say) only constrains a path by whether it
/// faults, which an aligned constant address never does under the RAM contract.
#[test]
fn unused_loads_constrain_private_stack_paths_by_their_faults() -> Result<(), String> {
    let load = |address: &str| SPILL.replace(
        "%big: bv1 = ult 100:bv32, %x",
        &format!("%pool: bv32 = read_mem[bv32, le, align=4] {address}\n    %big: bv1 = ult 100:bv32, %x"),
    );
    // A constant address, and one the value facts prove aligned (outside the slice).
    for address in ["0x1000:bv32", "%scaled"] {
        let text = load(address).replace("  entry:\n", "  entry:\n    %scaled: bv32 = shl %x, 2:bv32\n");
        let [reached] = frame_verdicts(&parse(&text)?, true, |scope| Ok(vec![reach(scope, BlockId(1))?]))?
            .try_into().map_err(|_| "one verdict")?;
        let Verdict::Witnessed(witness) = reached else { return Err(format!("{reached:?}")) };
        let address = if address == "%scaled" { u64::from((witness.params[0].low_u64() as u32) << 2) } else { 0x1000 };
        assert!((address..address + 4).all(|byte| witness.memory.contains_key(&byte)), "{witness:?}");
    }
    // A misaligned word load faults on every path.
    let misaligned = parse(&load("0x1002:bv32"))?;
    let [never] = frame_verdicts(&misaligned, true, |scope| Ok(vec![reach(scope, BlockId(1))?]))?
        .try_into().map_err(|_| "one verdict")?;
    assert_eq!(never, Verdict::Proved);
    // Address bits above a narrow operand are zero once it is zero-extended.
    let narrow = parse("fn @narrow() -> () {
  entry:
    %a: bv1 = and 0:bv1, 1:bv1
    %pool: bv32 = read_mem[bv32, le, align=4] %a
    ret
}")?;
    let [reached] = frame_verdicts(&narrow, true, |scope| Ok(vec![reach(scope, BlockId(0))?]))?
        .try_into().map_err(|_| "one verdict")?;
    let Verdict::Witnessed(witness) = reached else { return Err(format!("{reached:?}")) };
    assert_eq!(witness.memory, (0..4).map(|address| (address, 0)).collect());
    // Stores outside the tracked frame cells fault like loads.
    let faulting = parse("fn @faulting() -> () {
  entry:
    write_mem[bv32, le, align=4] 1:bv32, 0:bv32
    %a: bv1 = and 0:bv1, 1:bv1
    %pool: bv32 = read_mem[bv32, le, align=4] %a
    ret
}")?;
    let [never] = frame_verdicts(&faulting, true, |scope| Ok(vec![reach(scope, BlockId(0))?]))?
        .try_into().map_err(|_| "one verdict")?;
    assert_eq!(never, Verdict::Proved);
    Ok(())
}

#[test]
fn dead_faulting_memory_effects_make_all_observations_unreachable() -> Result<(), String> {
    use ir_sat::{dep, sink, symabs};

    let image = ReadOnlyImage::new(&[])?;
    let at = BlockId(0);
    for (access, address) in [("align=4", "1:bv32"), ("align=1", "0xffffffffffffffff:bv64")] {
        for memory in [
            format!("%unused: bv32 = read_mem[bv32, le, {access}] {address}"),
            format!("write_mem[bv32, le, {access}] {address}, 0:bv32"),
        ] {
            let f = parse(&format!("fn @fault(%p: bv32) -> bv32 {{
                entry:
                    %out: bv32 = and %p, 0:bv32
                    {memory}
                    ret %out
            }}"))?;
            for ram in [false, true] {
                let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, ram)?;
                let scope = Scope::new(&prepared, Limits::default());
                let out = value(1);
                assert_eq!(reach(&scope, at)?, Verdict::Proved, "{memory}, ram={ram}");
                assert_eq!(assert(&scope, at, &out, Cmp::Eq, Rhs::constant(1))?, Verdict::Proved);
                assert_eq!(symabs::tighten(&scope, at, &out)?.status, symabs::Status::Unreachable);
                assert_eq!(dep::analyze(&scope, at, &out, dep::Input::Parameter(ValueId(0), None))?, dep::Verdict::Unreachable);
                let reports = sink::analyze(&scope, sink::Selector::Block(at), &Default::default(), |_| false)?;
                assert_eq!(reports[0].result, sink::Verdict::Unreachable);
            }
        }
    }
    Ok(())
}

#[test]
fn dead_load_completion_constrains_symbolic_entry_arguments() -> Result<(), String> {
    use ir_sat::{dep, symabs};

    let f = parse("fn @aligned(%p: bv8) -> bv8 {
        entry:
            %unused: bv32 = read_mem[bv32, le, align=4] %p
            ret %p
    }")?;
    let image = ReadOnlyImage::new(&[(0, &[0; 256])])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let at = BlockId(0);
    let p = value(0);
    assert_eq!(assert(&scope, at, &p, Cmp::Ne, Rhs::constant(1))?, Verdict::Proved);
    let got = assert(&scope, at, &p, Cmp::Ne, Rhs::constant(252))?;
    assert_eq!(counterexample(&got)?.low_u64(), 252);
    let bounds = symabs::tighten(&scope, at, &p)?;
    assert_eq!(bounds.status, symabs::Status::Complete);
    assert_eq!(bounds.outer.and_then(|out| out.unsigned()), Some((0, 252)));
    assert!(bounds.witnesses.iter().all(|value| value % 4 == 0));
    let d = dep::analyze(&scope, at, &p, dep::Input::Parameter(ValueId(0), None))?;
    let dep::Verdict::ValueDependent { first, second } = d else { return Err(format!("{d:?}")); };
    assert!(first.params[0].low_u64().is_multiple_of(4) && second.params[0].low_u64().is_multiple_of(4));
    Ok(())
}

fn byte_stack_abi(displacement: arch_common::PointerDisplacement, alignment: u16) -> arch_common::Abi<'static> {
    arch_common::Abi {
        name: "test",
        stack_pointer: ir_core::ast::RegId(7), program_counter: None, stack_alignment: alignment,
        entry_stack: None, open_call_flags: &[],
        call_return_stack_adjust: 0, call_stack_home: 0, pointer_width: Width::B8, pointer_displacement: displacement,
        return_address: arch_common::ReturnAddress::None, literal_pool_address: None, code_pointer: arch_common::CodePointerKind::None,
        args: &[], results: &[], fp_args: &[], fp_results: &[],
        arg_banks: arch_common::ArgBankLayout::Independent, callee_saved: &[],
    }
}

#[test]
fn concrete_loop_sample_uses_an_aligned_sign_extended_entry_stack_pointer() -> Result<(), String> {
    use arch_common::PointerDisplacement;
    use ir_core::ast::RegId;

    let f = parse("fn @sample_stack() -> () {
        entry:
            %sp: bv8 = read_reg[7, bv8]
            jump header(1:bv1)
        header(%done: bv1):
            br_if %done, exit, header(1:bv1)
        exit:
            ret
    }")?;
    let abi = byte_stack_abi(PointerDisplacement::SignExtended(Width::try_from(4)?), 2);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, Some(&abi), false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let verdict = reach(&scope, BlockId(1))?;
    let Verdict::Witnessed(w) = verdict else { return Err(format!("{verdict:?}")); };
    let sp = w.registers[&RegId(7)].low_u64();
    assert!(sp.is_multiple_of(2) && (sp <= 7 || sp >= 248), "{sp:#x}");
    Ok(())
}

#[test]
fn model_guided_loop_replay_completes_an_invalid_private_stack_hint() -> Result<(), String> {
    let f = parse("fn @stack(%n: bv8) -> bv8 {
        entry:
            %sp: bv8 = read_reg[7, bv8]
            %slot: bv8 = sub %sp, 1:bv8
            write_mem[bv8, le, align=1] %slot, %n
            jump loop(0:bv8)
        loop(%i: bv8):
            %more: bv1 = ult %i, %n
            br_if %more, body, done
        body:
            %next: bv8 = add %i, 1:bv8
            jump loop(%next)
        done: ret %n
    }")?;
    let abi = byte_stack_abi(arch_common::PointerDisplacement::Native, 1);
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, Some(&abi), false)?;
    let trace = ir_sat::check::Synthesis::default();
    let scope = Scope::new(&prepared, Limits::default()).with_synthesis(&trace);
    let n = value(0);
    let sp = value(1);
    let (verdict, _) = ir_sat::check::assert_formula(&scope, BlockId(3), &[
        vec![(&n, Cmp::Ne, Rhs::constant(13))],
        vec![(&sp, Cmp::Ne, Rhs::Value(&sp))],
    ])?;
    let Verdict::Witnessed(w) = verdict else { panic!("{verdict:?}") };
    assert_eq!(w.params[0].low_u64(), 13);
    assert_ne!(w.registers[&ir_core::ast::RegId(7)].low_u64(), 0);
    Ok(())
}

#[test]
fn reported_sample_branches_need_a_recorded_or_determined_reply() -> Result<(), String> {
    use ir_sat::check::{CheckOptions, SiteReachability, assert_formula_report};

    let image = ReadOnlyImage::new(&[])?;
    for (read, ordinary_ram, reaches) in [
        ("read_input[1, bv8]", false, false),
        ("read_mem[bv8, le, align=1] 16:bv64", false, false),
        ("read_mem[bv8, le, align=1] 16:bv64", true, true),
    ] {
        let f = parse(&format!("fn @sample_branch() -> () {{
            entry:
                %reply: bv8 = {read}
                %zero: bv1 = eq %reply, 0:bv8
                br_if %zero, observed, other
            observed:
                ret
            other:
                ret
        }}"))?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, ordinary_ram)?;
        let scope = Scope::new(&prepared, Limits::default());
        let zero = Operand::Imm(Bits::from_u64(Width::B8, 0));
        let report = assert_formula_report(&scope, BlockId(1), &[vec![(&zero, Cmp::Eq, Rhs::constant(0))]],
            CheckOptions::default())?;
        assert_eq!(report.verdict, Verdict::Proved);
        if reaches {
            assert_eq!(report.site_reachability, SiteReachability::Witnessed);
            assert_eq!(report.reachability_witness.and_then(|w| w.memory.get(&16).copied()), Some(0));
        } else {
            assert_eq!(report.site_reachability, SiteReachability::Undetermined);
            assert!(report.reachability_witness.is_none());
        }
    }
    Ok(())
}

#[test]
fn observing_a_device_read_cannot_invent_its_reply() -> Result<(), String> {
    use ir_sat::sink;

    let f = parse("fn @device() -> () {
        entry:
            %reply: bv8 = device_read[3, bv8]
            ret
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let reports = sink::analyze(&scope, sink::Selector::Device, &Default::default(), |_| false)?;
    assert!(matches!(&reports[0].result, sink::Verdict::Unknown(Unknown::Replay(why))
        if why.contains("unmodeled architectural event")), "{reports:?}");
    Ok(())
}

#[test]
fn replay_rejects_a_private_stack_mapped_as_immutable_memory() -> Result<(), String> {
    use arch_common::PointerDisplacement;
    use ir_sat::{dep, sink, symabs};

    let f = parse("fn @private(%p: bv8) -> bv8 {
        entry:
            %sp: bv8 = read_reg[7, bv8]
            %slot: bv8 = sub %sp, 1:bv8
            write_mem[bv8, le, align=1] %slot, %p
            ret %p
    }")?;
    let abi = byte_stack_abi(PointerDisplacement::Native, 1);
    // Every possible concrete stack location is in the image. A model using the
    // spill abstraction must not be published, even when %p itself still matches.
    let image = ReadOnlyImage::new(&[(0, &[0; 256])])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, Some(&abi), false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let at = BlockId(0);
    let p = value(0);
    let is_replay = |why: &Unknown| matches!(why, Unknown::Replay(text) if text.contains("overlaps the immutable image"));
    let check = |verdict| assert!(matches!(&verdict, Verdict::Unknown(why) if is_replay(why)), "{verdict:?}");
    check(reach(&scope, at)?);
    check(assert(&scope, at, &p, Cmp::Eq, Rhs::constant(1))?);
    let bounds = symabs::tighten(&scope, at, &p)?;
    assert!(bounds.stopped.as_ref().is_some_and(is_replay) && bounds.witnesses.is_empty(), "{bounds:?}");
    let d = dep::analyze(&scope, at, &p, dep::Input::Parameter(ValueId(0), None))?;
    assert!(matches!(&d, dep::Verdict::Unknown(why) if is_replay(why)), "{d:?}");
    let sinks = sink::analyze(&scope, sink::Selector::Block(at), &Default::default(), |_| false)?;
    assert!(matches!(&sinks[0].result, sink::Verdict::Unknown(why) if is_replay(why)), "{sinks:?}");
    Ok(())
}

#[test]
fn a_private_return_reload_does_not_taint_the_value_join() -> Result<(), String> {
    use ir_core::{ast::{ContextId, RegId}, provenance::Address};
    use ir_eval::{Executable, Exit, Step, memory::Ram};
    use ir_sat::{check::register_at_terminator, dep, sink, symabs};

    let f = parse("fn @saved_link(%input: bv32) -> () {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 4:bv32
            %lr: bv32 = read_reg[14, bv32]
            write_mem[bv32, le, align=4] %slot, %lr
            %link_ok: bv1 = eq %lr, 0x08001001:bv32
            br_if %link_ok, body, other
        other:
            trap_exit[unimplemented]
        body:
            %fits: bv1 = ule %input, 376:bv32
            br_if %fits, keep, reset
        keep:
            jump done(%input)
        reset:
            jump done(0:bv32)
        done(%out: bv32):
            %link: bv32 = read_mem[bv32, le, align=4] %slot
            %thumb: bv1 = extract[0, bv1] %link
            %mask: bv32 = select %thumb, 0xfffffffe:bv32, 0xfffffffc:bv32
            %pc: bv32 = and %link, %mask
            %context: bv32 = zext[bv32] %thumb
            write_reg[0, bv32] %out
            write_reg[1, bv32] %link
            indirect_jump %context, %pc
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, Some(&arch_common::abi::AAPCS), false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let at = BlockId(5);
    assert!(scope.frame().is_some_and(|frame| frame.machine_returns.contains_key(&at)));
    let out = register_at_terminator(&f, at, RegId(0))?;
    assert_eq!(assert(&scope, at, &out, Cmp::Ule, Rhs::constant(376))?, Verdict::Proved);
    let verdict = assert(&scope, at, &out, Cmp::Ult, Rhs::constant(376))?;
    let Verdict::Witnessed(witness) = verdict else { return Err(format!("{verdict:?}")); };
    assert_eq!(witness.values[0].low_u64(), 376);
    let witness = witness.into_candidate();
    let base = witness.registers[&RegId(13)].low_u64() - 4;
    let mut ram = Ram { base, bytes: vec![0; 4], regs: witness.registers };
    let executable = Executable::new(&f)?;
    let mut machine = executable.start(&witness.params)?;
    loop {
        if let Step::Exit(exit) = machine.step(&mut ram)? {
            assert_eq!(exit, Exit::IndirectJump(Address { context: ContextId(1), pc: 0x08001000 }));
            assert_eq!(ram.regs[&RegId(0)].low_u64(), 376);
            break;
        }
    }
    assert!(matches!(reach(&scope, at)?, Verdict::Witnessed(_)));
    assert!(matches!(dep::analyze(&scope, at, &out, dep::Input::Parameter(ValueId(0), None))?, dep::Verdict::ValueDependent { .. }));
    let bounds = symabs::tighten(&scope, at, &out)?;
    assert_eq!(bounds.status, symabs::Status::Complete, "{bounds:?}");
    assert_eq!(bounds.outer.and_then(|out| out.unsigned()), Some((0, 376)));
    let sinks = sink::analyze(&scope, sink::Selector::Block(at), &Default::default(), |_| false)?;
    assert!(matches!(sinks[0].result, sink::Verdict::Reachable { .. }), "{sinks:?}");
    Ok(())
}

/// `%a` (%0) and `%b` (%1) are bytes and `%w` (%2) a halfword; `less` (bb1) runs when
/// `%a <u %b` and defines `%next` (%4), `negative` (bb3) when `%a <s 0`.
const PAIR: &str = "fn @pair(%a: bv8, %b: bv8, %w: bv16) -> bv8 {
  entry:
    %lt: bv1 = ult %a, %b
    br_if %lt, less, done
  less:
    %next: bv8 = add %a, 1:bv8
    ret %next
  done:
    %neg: bv1 = slt %a, 0:bv8
    br_if %neg, negative, other
  negative:
    ret %a
  other:
    ret %b
}";

fn signed(bits: &Bits) -> i128 {
    let width = u32::from(bits.width().bits());
    let value = i128::from(bits.low_u64());
    if value >> (width - 1) & 1 == 1 { value - (1 << width) } else { value }
}

/// The one compared value of a counterexample.
fn counterexample(verdict: &Verdict) -> Result<Bits, String> {
    let Verdict::Witnessed(replayed) = verdict else { return Err(format!("{verdict:?}")) };
    let Witness { values, .. } = replayed.candidate();
    let [value] = values.as_slice() else { return Err(format!("{values:?}")) };
    Ok(value.clone())
}

#[test]
fn signed_comparisons_read_the_operand_as_twos_complement() -> Result<(), String> {
    let f = parse(PAIR)?;
    let image = ReadOnlyImage::new(&[])?;
    let negative = BlockId(3);
    let a = value(0);
    let results = verdicts(&f, &image, |scope| {
        [(Cmp::Slt, 0), (Cmp::Sle, -1), (Cmp::Sge, -0x80), (Cmp::Uge, 0x80), (Cmp::Ne, 0x7f), (Cmp::Sgt, -0x80), (Cmp::Slt, -1), (Cmp::Eq, -1)]
            .into_iter()
            .map(|(cmp, c)| assert(scope, negative, &a, cmp, Rhs::constant(c)))
            .collect()
    })?;
    assert!(results[..5].iter().all(|r| *r == Verdict::Proved), "{results:?}");
    assert_eq!(signed(&counterexample(&results[5])?), -0x80, "only the minimum is not above it");
    assert_eq!(signed(&counterexample(&results[6])?), -1, "only -1 is not below it");
    assert_ne!(signed(&counterexample(&results[7])?), -1);
    // Constants outside the operand's range for the operator are errors, not verdicts.
    for (cmp, c) in [(Cmp::Slt, 0x80), (Cmp::Sge, -0x81), (Cmp::Ult, -1), (Cmp::Ugt, 0x100), (Cmp::Eq, -0x81), (Cmp::Ne, 0x100)] {
        let error = verdicts(&f, &image, |scope| Ok(vec![assert(scope, negative, &a, cmp, Rhs::constant(c))?]));
        assert!(error.as_ref().is_err_and(|e| e.contains("does not fit")), "{cmp:?} {c}: {error:?}");
    }
    Ok(())
}

#[test]
fn signed_and_unsigned_bounds_are_exact_at_every_width() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for width in (1..=64u16).chain([65, 127, 128, 129, 200]) {
        let f = parse(&format!("fn @w(%x: bv{width}) -> bv{width} {{\n  entry:\n    ret %x\n}}"))?;
        let half = BigInt::from(1) << (width - 1);
        let (min, max, umax) = (-half.clone(), half.clone() - 1, (half.clone() << 1) - 1);
        let x = value(0);
        let results = verdicts(&f, &image, |scope| {
            [(Cmp::Sge, &min), (Cmp::Sle, &max), (Cmp::Ule, &umax), (Cmp::Sgt, &min), (Cmp::Slt, &max), (Cmp::Ult, &umax)]
                .into_iter()
                .map(|(cmp, c)| assert(scope, BlockId(0), &x, cmp, Rhs::constant(c.clone())))
                .collect()
        })?;
        assert_eq!(results[..3], [Verdict::Proved, Verdict::Proved, Verdict::Proved], "bv{width}");
        let w = Width::new(width).ok_or("width")?;
        let pattern = |value: &BigInt| Bits::parse(w, &format!("{value:#x}"));
        let witnessed = |r: &Verdict| counterexample(r).map_err(|e| format!("bv{width}: {e}"));
        // The minimum is the sign bit alone, the maximum every other bit, and the
        // unsigned maximum every bit.
        assert_eq!(witnessed(&results[3])?, pattern(&half)?, "bv{width}");
        assert_eq!(witnessed(&results[4])?, pattern(&max)?, "bv{width}");
        assert_eq!(witnessed(&results[5])?, pattern(&umax)?, "bv{width}");
        for (cmp, c) in [(Cmp::Slt, &max + 1), (Cmp::Sge, &min - 1), (Cmp::Ule, &umax + 1), (Cmp::Eq, &min - 1), (Cmp::Ugt, BigInt::from(-1))] {
            let error = verdicts(&f, &image, |scope| Ok(vec![assert(scope, BlockId(0), &x, cmp, Rhs::constant(c.clone()))?]));
            assert!(error.is_err(), "bv{width} {cmp:?} {c}: {error:?}");
        }
        // A negative constant compares as its two's complement.
        let all_ones = verdicts(&f, &image, |scope| Ok(vec![assert(scope, BlockId(0), &x, Cmp::Ne, Rhs::constant(-1))?]))?;
        assert_eq!(witnessed(&all_ones[0])?, pattern(&umax)?, "bv{width}");
    }
    Ok(())
}

#[test]
fn assertions_are_validated_where_the_block_is_unreachable() -> Result<(), String> {
    let f = parse("fn @dead(%a: bv8, %b: bv16) -> bv8 {
      entry:
        br_if 0:bv1, dead, live
      dead:
        ret %a
      live:
        %c: bv8 = add %a, 1:bv8
        ret %c
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let (a, b) = (value(0), value(1));
    let dead = BlockId(1);
    assert_eq!(verdicts(&f, &image, |scope| Ok(vec![assert(scope, dead, &a, Cmp::Slt, Rhs::constant(127))?]))?, [Verdict::Proved]);
    // %2 is defined only in `live`, %9 nowhere.
    for (rhs, reason) in [(Rhs::Value(&b), "different widths"), (Rhs::constant(128), "does not fit"), (Rhs::Value(&value(2)), "%2 is not in scope at the terminator of bb1"), (Rhs::Value(&value(9)), "not in scope")] {
        let error = verdicts(&f, &image, |scope| Ok(vec![assert(scope, dead, &a, Cmp::Slt, rhs)?]));
        assert!(error.as_ref().is_err_and(|e| e.contains(reason)), "{reason}: {error:?}");
    }
    Ok(())
}

#[test]
fn values_compare_with_values_of_their_width_in_scope() -> Result<(), String> {
    let f = parse(PAIR)?;
    let image = ReadOnlyImage::new(&[])?;
    let (a, b, w, next) = (value(0), value(1), value(2), value(4));
    let less = BlockId(1);
    let results = verdicts(&f, &image, |scope| Ok(vec![
        assert(scope, less, &a, Cmp::Ult, Rhs::Value(&b))?,
        assert(scope, less, &next, Cmp::Ule, Rhs::Value(&b))?,
        assert(scope, less, &a, Cmp::Slt, Rhs::Value(&b))?,
        assert(scope, BlockId(4), &a, Cmp::Uge, Rhs::Value(&b))?,
    ]))?;
    assert_eq!(results[..2], [Verdict::Proved, Verdict::Proved], "{results:?}");
    assert_eq!(results[3], Verdict::Proved, "{results:?}");
    let Verdict::Witnessed(replayed) = &results[2] else { return Err(format!("{:?}", results[2])) };
    let Witness { values, params, .. } = replayed.candidate();
    let [x, y] = values.as_slice() else { return Err(format!("{values:?}")) };
    assert!(x.low_u64() < y.low_u64() && signed(x) >= signed(y), "{x:?} {y:?}");
    assert_eq!((&params[0], &params[1]), (x, y), "both values are the entry parameters");
    for (at, rhs, reason) in [(less, &w, "different widths"), (BlockId(3), &next, "%4 is not in scope at the terminator of bb3")] {
        let error = verdicts(&f, &image, |scope| Ok(vec![assert(scope, at, &a, Cmp::Eq, Rhs::Value(rhs))?]));
        assert!(error.as_ref().is_err_and(|e| e.contains(reason)), "{reason}: {error:?}");
    }
    Ok(())
}

#[test]
fn unknown_verdicts_name_the_budget_or_reason() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    // Too many inputs to enumerate, so the gate limit applies to the solver.
    let squares = parse(&SQUARES.replace("bv8", "bv32"))?;
    let squares = PreparedFunction::new(Cow::Owned(squares), &image, None, false)?;
    let low = value(2);
    let run = |prepared: &PreparedFunction<'_, '_>, at, operand: &Operand, limits| {
        assert(&Scope::new(prepared, limits), at, operand, Cmp::Ule, Rhs::constant(1))
    };
    for (limits, budget) in [
        (Limits { max_ticks: 1, ..Limits::default() }, Budget::Ticks),
        (Limits { max_blocks: 1, ..Limits::default() }, Budget::Blocks),
        (Limits { max_ops: 1, ..Limits::default() }, Budget::Ops),
        (Limits { max_gates: 1, ..Limits::default() }, Budget::Gates),
    ] {
        assert_eq!(run(&squares, BlockId(4), &low, limits)?, Verdict::Unknown(Unknown::Budget(budget)), "{budget}");
    }
    let table: Vec<u8> = (0..=255).collect();
    let ranges = [(0x1000, table.as_slice())];
    let rom = ReadOnlyImage::new(&ranges)?;
    // Two 16-byte tables; the budget covers only one of them.
    let lookup = parse("fn @lookup(%i: bv8) -> bv8 {
      entry:
        %low: bv8 = and %i, 15:bv8
        %index: bv32 = zext[bv32] %low
        %first: bv32 = add %index, 0x1000:bv32
        %second: bv32 = add %index, 0x1010:bv32
        %a: bv8 = read_mem[bv8, le, align=1] %first
        %b: bv8 = read_mem[bv8, le, align=1] %second
        %sum: bv8 = add %a, %b
        ret %sum
    }")?;
    let lookup = PreparedFunction::new(Cow::Owned(lookup), &rom, None, false)?;
    let limits = Limits { max_table_cells: 24, ..Limits::default() };
    let scope = Scope::new(&lookup, limits);
    let verdict = assert(&scope, BlockId(0), &value(7), Cmp::Ule, Rhs::constant(0x40))?;
    assert_eq!(verdict, Verdict::Unknown(Unknown::Budget(Budget::TableBytes)));
    // One load whose table alone needs more bytes than the budget.
    let word = [1, 0, 0, 0];
    let ranges = [(0x1000, word.as_slice())];
    let rom = ReadOnlyImage::new(&ranges)?;
    let load = parse("fn @load() -> bv32 {
      entry:
        %w: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
        ret %w
    }")?;
    let load = PreparedFunction::new(Cow::Owned(load), &rom, None, false)?;
    // Two calls suffice to see that only the table budget stands in the way.
    for (cells, expected) in [(3, Verdict::Unknown(Unknown::Budget(Budget::TableBytes))), (4, Verdict::Proved)] {
        let limits = Limits { max_table_cells: cells, max_calls: 2, ..Limits::default() };
        let scope = Scope::new(&load, limits);
        assert_eq!(assert(&scope, BlockId(0), &value(0), Cmp::Eq, Rhs::constant(1))?, expected, "{cells} table bytes");
    }
    // An unconstrained 64-bit address: the span of possible reads is the whole space.
    let anywhere = parse("fn @anywhere(%addr: bv64) -> bv8 {
      entry:
        %b: bv8 = read_mem[bv8, le, align=1] %addr
        ret %b
    }")?;
    let pair = [7u8, 7];
    let pair_ranges = [(0x1000, pair.as_slice())];
    let pair_rom = ReadOnlyImage::new(&pair_ranges)?;
    let anywhere = PreparedFunction::new(Cow::Owned(anywhere), &pair_rom, None, false)?;
    let limits = Limits { max_table_cells: 1, ..Limits::default() };
    let scope = Scope::new(&anywhere, limits);
    assert_eq!(assert(&scope, BlockId(0), &value(1), Cmp::Eq, Rhs::constant(7))?, imprecise(0, 0, Cause::Load));
    // An unrelated device read leaves every model imprecise, but each one reads the
    // capped table: no third query is needed.
    let noisy = parse("fn @noisy() -> bv32 {
      entry:
        %w: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
        %d: bv8 = device_read[3, bv8]
        ret %w
    }")?;
    let noisy = PreparedFunction::new(Cow::Owned(noisy), &rom, None, false)?;
    let limits = Limits { max_table_cells: 3, max_calls: 2, ..Limits::default() };
    let scope = Scope::new(&noisy, limits);
    assert_eq!(assert(&scope, BlockId(0), &value(0), Cmp::Eq, Rhs::constant(1))?, Verdict::Unknown(Unknown::Budget(Budget::TableBytes)));
    // The violating model the second query finds already reads an unmapped address.
    let unmapped = parse("fn @unmapped(%pick: bv1) -> bv32 {
      entry:
        %addr: bv32 = select %pick, 0x1004:bv32, 0x1000:bv32
        %w: bv32 = read_mem[bv32, le, align=4] %addr
        %r: bv32 = select %pick, %w, 1:bv32
        ret %r
    }")?;
    let unmapped = PreparedFunction::new(Cow::Owned(unmapped), &rom, None, false)?;
    let limits = Limits { max_table_cells: 3, max_calls: 2, ..Limits::default() };
    let scope = Scope::new(&unmapped, limits);
    assert_eq!(assert(&scope, BlockId(0), &value(3), Cmp::Eq, Rhs::constant(1))?, imprecise(0, 1, Cause::Load));
    // A device read reachable only through the capped read's unknown value.
    let through = parse("fn @through() -> bv32 {
      entry:
        %w: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
        %z: bv1 = eq %w, 0:bv32
        br_if %z, device, keep
      device:
        %d: bv8 = device_read[3, bv8]
        jump join(0:bv32)
      keep:
        jump join(%w)
      join(%v: bv32):
        ret %v
    }")?;
    let through = PreparedFunction::new(Cow::Owned(through), &rom, None, false)?;
    for (cells, expected) in [(3, Verdict::Unknown(Unknown::Budget(Budget::TableBytes))), (4, Verdict::Proved)] {
        let limits = Limits { max_table_cells: cells, ..Limits::default() };
        let scope = Scope::new(&through, limits);
        assert_eq!(assert(&scope, BlockId(3), &value(3), Cmp::Eq, Rhs::constant(1))?, expected, "{cells} table bytes");
    }
    // Only the device arm can violate the assertion, whatever the table budget.
    let mixed = parse("fn @mixed(%pick: bv1) -> bv32 {
      entry:
        br_if %pick, table, device
      table:
        %w: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
        %set: bv32 = or %w, 1:bv32
        jump join(%set)
      device:
        %d: bv8 = device_read[3, bv8]
        jump join(0:bv32)
      join(%v: bv32):
        ret %v
    }")?;
    let mixed = PreparedFunction::new(Cow::Owned(mixed), &rom, None, false)?;
    for cells in [3, 4] {
        let limits = Limits { max_table_cells: cells, ..Limits::default() };
        let scope = Scope::new(&mixed, limits);
        let verdict = assert(&scope, BlockId(3), &value(4), Cmp::Ne, Rhs::constant(0))?;
        assert_eq!(verdict, imprecise(2, 0, Cause::Event), "{cells} table bytes");
    }
    let spin = parse("fn @spin(%x: bv8) -> bv8 {
      entry:
        jump head(%x)
      head(%y: bv8):
        %z: bv8 = add %y, 1:bv8
        %done: bv1 = eq %z, 0:bv8
        br_if %done, out, back
      back:
        jump head(%z)
      out:
        ret %z
    }")?;
    let spin = PreparedFunction::new(Cow::Owned(spin), &image, None, false)?;
    assert_eq!(run(&spin, BlockId(3), &value(2), Limits::default())?, Verdict::Proved);
    let device = parse("fn @device() -> bv8 {
      entry:
        %d: bv8 = device_read[3, bv8]
        %masked: bv8 = and %d, 15:bv8
        ret %masked
    }")?;
    let device = PreparedFunction::new(Cow::Owned(device), &image, None, false)?;
    let verdict = run(&device, BlockId(0), &value(1), Limits::default())?;
    assert_eq!(verdict, imprecise(0, 0, Cause::Event));
    assert_eq!(Unknown::Budget(Budget::Ticks).to_string(), "tick limit");
    Ok(())
}

/// Floating-point comparisons, arithmetic, flags and trap conditions are exact.
#[test]
fn floating_point_paths_are_exact() -> Result<(), String> {
    let f = parse("fn @fp(%x: bv32, %y: bv32, %rm: bv3) -> bv32 {
      entry:
        %lt: bv1, %ltf: bv5 = flt[f32, ieee] %x, %y, 0:bv3
        br_if %lt, less, other
      less:
        %d: bv32, %df: bv5 = fsub[f32, ieee] %y, %x, 0:bv3
        ret %d
      other:
        %s: bv32, %sf: bv5 = fadd[f32, ieee] %x, %y, %rm
        ret %s
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let (less, other) = (BlockId(1), BlockId(2));
    let results = verdicts(&f, &image, |scope| Ok(vec![
        reach(scope, less)?,
        // y - x with x < y (neither NaN): positive, without invalid.
        assert(scope, less, &value(5), Cmp::Ult, Rhs::constant(0x8000_0000u32))?,
        assert(scope, less, &value(6), Cmp::Ult, Rhs::constant(16))?,
        // A rounding mode above 3 traps before the return.
        assert(scope, other, &value(2), Cmp::Ult, Rhs::constant(4))?,
        assert(scope, other, &value(8), Cmp::Eq, Rhs::constant(0))?,
    ]))?;
    let Verdict::Witnessed(replayed) = &results[0] else { return Err(format!("{:?}", results[0])) };
    let Witness { params, .. } = replayed.candidate();
    let lt = |a: &Bits, b: &Bits| {
        let op = ir_core::ast::Op::Fp(ir_core::ast::FpInst {
            kind: ir_core::ast::FpKind::Lt,
            format: ir_core::ast::FpFormat::F32,
            policy: ir_core::ast::FpPolicy::default(),
        });
        let mut out = Vec::new();
        let rm = Bits::from_u64(Width::B3, 0);
        ir_eval::pure::eval_pure(&op, &[a, b, &rm], &mut out).map(|()| out[0].low_u64() == 1)
    };
    assert_eq!(lt(&params[0], &params[1]), Ok(true), "{params:?}");
    assert_eq!(results[1..4], [Verdict::Proved, Verdict::Proved, Verdict::Proved], "{results:?}");
    // An inexact sum raises inexact.
    let Verdict::Witnessed(replayed) = &results[4] else { return Err(format!("{:?}", results[4])) };
    let Witness { values, .. } = replayed.candidate();
    assert_ne!(values[0].low_u64(), 0);
    Ok(())
}

/// An FP operation traps even when its results are unused, so its operands are part
/// of the projection: a branch it guards is decided exactly.
#[test]
fn unused_floating_point_results_still_trap() -> Result<(), String> {
    let f = parse("fn @unused(%m: bv3, %x: bv32) -> bv32 {
      entry:
        %y: bv32 = add %x, 1:bv32
        %v: bv32, %fl: bv5 = fadd[f32, ieee] %y, %y, %m
        %big: bv1 = ult 3:bv3, %m
        br_if %big, high, low
      high:
        ret 0:bv32
      low:
        ret 1:bv32
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let [high, low] = verdicts(&f, &image, |scope| Ok(vec![reach(scope, BlockId(1))?, reach(scope, BlockId(2))?]))?
        .try_into().map_err(|_| "two verdicts")?;
    assert_eq!(high, Verdict::Proved, "a rounding mode above 3 traps first");
    let Verdict::Witnessed(replayed) = low else { return Err(format!("{low:?}")) };
    let Witness { params, .. } = replayed.candidate();
    assert!(params[0].low_u64() < 4, "{params:?}");
    Ok(())
}

const TRAP_SUBNORMAL: &str = "daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=on";

/// Whether an unused FP operation completes depends only on what can trap: its
/// rounding mode, plus its data operands under `trap_subnormal`.
#[test]
fn unused_floating_point_data_matters_only_under_trap_subnormal() -> Result<(), String> {
    let text = |policy: &str| format!("fn @f() -> () {{
      entry:
        %x: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
        %v: bv32, %fl: bv5 = fadd[f32, {policy}] %x, %x, 0:bv3
        ret
    }}");
    let image = ReadOnlyImage::new(&[])?;
    let [reached] = verdicts(&parse(&text("ieee"))?, &image, |scope| Ok(vec![reach(scope, BlockId(0))?]))?
        .try_into().map_err(|_| "one verdict")?;
    let Verdict::Witnessed(witness) = reached else { return Err(format!("{reached:?}")) };
    assert_eq!(witness.memory, (0x1000..0x1004).map(|address| (address, 0)).collect());
    // The loaded word decides a subnormal trap, and it is not modeled.
    let [unknown] = verdicts(&parse(&text(TRAP_SUBNORMAL))?, &image, |scope| Ok(vec![reach(scope, BlockId(0))?]))?
        .try_into().map_err(|_| "one verdict")?;
    assert_eq!(unknown, imprecise(0, 0, Cause::Load));
    Ok(())
}

/// A completion condition that depends on the stack pointer is no exact guard: the
/// private frame stands for any ABI-valid stack, not one chosen address.
#[test]
fn stack_dependent_floating_point_completion_is_not_witnessed() -> Result<(), String> {
    let f = parse("fn @stackfp() -> () {
      entry:
        %sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = sub %sp, 8:bv32
        write_mem[bv32, le, align=4] %slot, 0:bv32
        %hit: bv1 = eq %sp, 0x08000008:bv32
        %rm: bv3 = select %hit, 0:bv3, 4:bv3
        %v: bv32, %fl: bv5 = fadd[f32, ieee] 0:bv32, 0:bv32, %rm
        ret
    }")?;
    let [verdict] = frame_verdicts(&f, true, |scope| Ok(vec![reach(scope, BlockId(0))?]))?
        .try_into().map_err(|_| "one verdict")?;
    assert_eq!(verdict, imprecise(0, 5, Cause::StackPointer));
    Ok(())
}

/// A load selected for its value still faults like an unused one under the RAM
/// contract: a misaligned word load ends every path.
#[test]
fn selected_loads_keep_their_ram_fault_condition() -> Result<(), String> {
    let f = parse(&format!("fn @f() -> () {{
      entry:
        %x: bv32 = read_mem[bv32, le, align=4] 1:bv32
        %c: bv1, %fl: bv5 = feq[f32, {TRAP_SUBNORMAL}] %x, %x, 0:bv3
        ret
    }}"))?;
    let [verdict] = frame_verdicts(&f, true, |scope| Ok(vec![reach(scope, BlockId(0))?]))?
        .try_into().map_err(|_| "one verdict")?;
    assert_eq!(verdict, Verdict::Proved);
    Ok(())
}

/// FP operations lowered only for their completion count against `max_ops`.
#[test]
fn completion_only_floating_point_counts_as_operations() -> Result<(), String> {
    let f = parse("fn @f(%rm: bv3) -> () {
      entry:
        %a: bv32, %af: bv5 = fadd[f32, ieee] 0:bv32, 0:bv32, %rm
        %b: bv32, %bf: bv5 = fadd[f32, ieee] 0:bv32, 0:bv32, %rm
        ret
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let limits = Limits { max_ops: 1, ..Limits::default() };
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, None, false)?;
    let scope = Scope::new(&prepared, limits);
    assert_eq!(reach(&scope, BlockId(0))?, Verdict::Unknown(Unknown::Budget(Budget::Ops)));
    Ok(())
}

/// A witness lists the input replies its path reads, so it can be replayed.
#[test]
fn witnesses_carry_input_replies() -> Result<(), String> {
    let f = parse("fn @f() -> () {
      entry:
        %rm: bv3 = read_input[1, bv3]
        %v: bv32, %fl: bv5 = fadd[f32, ieee] 0:bv32, 0:bv32, %rm
        ret
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let [reached] = verdicts(&f, &image, |scope| Ok(vec![reach(scope, BlockId(0))?]))?
        .try_into().map_err(|_| "one verdict")?;
    let Verdict::Witnessed(replayed) = reached else { return Err(format!("{reached:?}")) };
    let Witness { inputs, .. } = replayed.candidate();
    let [reply] = inputs.as_slice() else { return Err(format!("{inputs:?}")) };
    assert_eq!((reply.site, reply.source), ((BlockId(0), 0), 1));
    assert!(reply.value.low_u64() < 4, "{reply:?}");
    Ok(())
}

/// Stack dependence is judged on what decides completion (the trap condition), not on
/// the operands: an IEEE add of the stack pointer cannot trap with a valid mode.
#[test]
fn stack_derived_floating_point_data_need_not_be_imprecise() -> Result<(), String> {
    let f = parse("fn @f() -> bv32 {
      entry:
        %sp: bv32 = read_reg[13, bv32]
        %v: bv32, %fl: bv5 = fadd[f32, ieee] %sp, %sp, 0:bv3
        %z: bv32 = xor %v, %v
        ret %z
    }")?;
    let [verdict] = frame_verdicts(&f, true, |scope| Ok(vec![assert(scope, BlockId(0), &value(3), Cmp::Ne, Rhs::constant(0))?]))?
        .try_into().map_err(|_| "one verdict")?;
    assert!(matches!(verdict, Verdict::Witnessed(_)), "{verdict:?}");
    Ok(())
}

/// The result of an integer-to-float conversion is never subnormal, nor is its operand
/// a float: under `trap_subnormal` only its rounding mode decides completion.
#[test]
fn unused_integer_conversions_ignore_their_operand() -> Result<(), String> {
    let f = parse(&format!("fn @f() -> () {{
      entry:
        %w: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
        %v: bv32, %fl: bv5 = itof[unsigned, bv32, f32, {TRAP_SUBNORMAL}] %w, 0:bv3
        ret
    }}"))?;
    let bytes = [1u8, 2, 3, 4];
    let ranges = [(0x1000u64, &bytes[..])];
    let image = ReadOnlyImage::new(&ranges)?;
    let limits = Limits { max_table_cells: 3, ..Limits::default() };
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, None, false)?;
    let scope = Scope::new(&prepared, limits);
    let verdict = reach(&scope, BlockId(0))?;
    assert!(matches!(verdict, Verdict::Witnessed(_)), "{verdict:?}");
    Ok(())
}

/// A load that faults under the RAM contract is not modeled afterwards: its table
/// bytes cost nothing.
#[test]
fn faulting_loads_cost_no_table_bytes() -> Result<(), String> {
    let f = parse(&format!("fn @f() -> () {{
      entry:
        %a: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
        %b: bv32 = read_mem[bv32, le, align=4] 0x1005:bv32
        %c: bv1, %fl: bv5 = feq[f32, {TRAP_SUBNORMAL}] %a, %b, 0:bv3
        ret
    }}"))?;
    let bytes = [0u8; 12];
    let ranges = [(0x1000u64, &bytes[..])];
    let image = ReadOnlyImage::new(&ranges)?;
    let limits = Limits { max_table_cells: 4, ..Limits::default() };
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, Some(&arch_common::abi::AAPCS), false)?;
    let scope = Scope::new(&prepared, limits);
    assert_eq!(reach(&scope, BlockId(0))?, Verdict::Proved);
    Ok(())
}

/// A load that cannot complete under the RAM contract allocates no result word.
#[test]
fn faulting_loads_allocate_no_result() -> Result<(), String> {
    let f = parse(&format!("fn @f() -> () {{
      entry:
        %x: bv64 = read_mem[bv64, le, align=8] 1:bv32
        %c: bv1, %fl: bv5 = feq[f64, {TRAP_SUBNORMAL}] %x, %x, 0:bv3
        ret
    }}"))?;
    let image = ReadOnlyImage::new(&[])?;
    let limits = Limits { max_ops: 1, max_gates: 8, ..Limits::default() };
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, Some(&arch_common::abi::AAPCS), false)?;
    let scope = Scope::new(&prepared, limits);
    assert_eq!(reach(&scope, BlockId(0))?, Verdict::Proved);
    Ok(())
}

/// A literal rounding mode above 3 traps before any operand is read: the operands are
/// not needed, and nothing after the operation is reachable.
#[test]
fn literal_trapping_rounding_modes_need_no_operands() -> Result<(), String> {
    let f = parse(&format!("fn @f() -> () {{
      entry:
        %a: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
        %b: bv32 = read_mem[bv32, le, align=4] 0x1004:bv32
        %c: bv1, %fl: bv5 = feq[f32, {TRAP_SUBNORMAL}] %a, %b, 4:bv3
        ret
    }}"))?;
    let bytes = [7u8; 8];
    let ranges = [(0x1000u64, &bytes[..])];
    let image = ReadOnlyImage::new(&ranges)?;
    let limits = Limits { max_table_cells: 4, ..Limits::default() };
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, None, false)?;
    let scope = Scope::new(&prepared, limits);
    assert_eq!(reach(&scope, BlockId(0))?, Verdict::Proved);
    Ok(())
}

/// Nothing after a guaranteed trap completes: values defined there (or passed on from
/// there) need none of the trapping block's operands, wherever they are observed.
#[test]
fn guaranteed_traps_cut_the_slice() -> Result<(), String> {
    let f = parse(&format!("fn @f(%p: bv1) -> () {{
      entry:
        br_if %p, trap, other
      trap:
        %a: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
        %b: bv32 = read_mem[bv32, le, align=4] 0x1004:bv32
        %c: bv1, %fl: bv5 = feq[f32, {TRAP_SUBNORMAL}] %a, %b, 4:bv3
        br_if %c, after, join(%a)
      other:
        jump join(0:bv32)
      after:
        ret
      join(%v: bv32):
        ret
    }}"))?;
    let bytes = [7u8; 8];
    let ranges = [(0x1000u64, &bytes[..])];
    let image = ReadOnlyImage::new(&ranges)?;
    let limits = Limits { max_table_cells: 4, ..Limits::default() };
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, None, false)?;
    let scope = Scope::new(&prepared, limits);
    let (fl, v) = (value(4), value(5));
    let verdicts = [
        assert(&scope, BlockId(1), &fl, Cmp::Slt, Rhs::constant(0))?,
        reach(&scope, BlockId(3))?,
        assert(&scope, BlockId(4), &v, Cmp::Eq, Rhs::constant(0))?,
    ];
    assert_eq!(verdicts, [Verdict::Proved, Verdict::Proved, Verdict::Proved]);
    Ok(())
}

/// Edges leaving a trapping block are not taken: a loop back to the entry through one
/// needs no modeling, and a join fed by one needs nothing the other arms do not.
#[test]
fn edges_past_guaranteed_traps_are_never_taken() -> Result<(), String> {
    let looped = parse(&format!("fn @f(%p: bv1) -> () {{
      entry:
        br_if %p, trap, done
      trap:
        %c: bv1, %fl: bv5 = feq[f32, {TRAP_SUBNORMAL}] 0:bv32, 0:bv32, 4:bv3
        jump back
      back:
        jump entry
      done:
        ret
    }}"))?;
    let image = ReadOnlyImage::new(&[])?;
    let [done] = verdicts(&looped, &image, |scope| Ok(vec![reach(scope, BlockId(3))?]))?.try_into().map_err(|v| format!("{v:?}"))?;
    let Verdict::Witnessed(replayed) = &done else { return Err(format!("{done:?}")) };
    let Witness { params, .. } = replayed.candidate();
    assert_eq!(params[0].low_u64(), 0);

    // The trapping arm feeds the join directly, or through a block only it reaches.
    for (arm, join) in [("jump join(%sum)", 3), ("jump ghost\n      ghost:\n        jump join(%sum)", 4)] {
        let joined = parse(&format!("fn @f(%p: bv1) -> () {{
          entry:
            %a: bv32 = read_mem[bv32, le, align=4] 0x1000:bv32
            %b: bv32 = read_mem[bv32, le, align=4] 0x1004:bv32
            %sum: bv32 = add %a, %b
            br_if %p, trap, other
          trap:
            %c: bv1, %fl: bv5 = feq[f32, {TRAP_SUBNORMAL}] 0:bv32, 0:bv32, 4:bv3
            {arm}
          other:
            jump join(0:bv32)
          join(%v: bv32):
            ret
        }}"))?;
        let bytes = [7u8; 8];
        let ranges = [(0x1000u64, &bytes[..])];
        let image = ReadOnlyImage::new(&ranges)?;
        let limits = Limits { max_table_cells: 4, ..Limits::default() };
        let prepared = PreparedFunction::new(Cow::Owned(joined), &image, None, false)?;
        let scope = Scope::new(&prepared, limits);
        assert_eq!(assert(&scope, BlockId(join), &value(6), Cmp::Eq, Rhs::constant(0))?, Verdict::Proved, "{arm}");
    }
    Ok(())
}

/// Blocks that never complete cost no slice work: here they hold more instructions than
/// a one-operation budget lets the slice graph visit.
#[test]
fn blocks_past_guaranteed_traps_cost_no_slice_work() -> Result<(), String> {
    let ghost: String = (0..300).map(|i| format!("        %k{i}: bv8 = const 7:bv8\n")).collect();
    let f = parse(&format!("fn @f(%p: bv1) -> () {{
      entry:
        br_if %p, trap, done
      trap:
        %c: bv1, %fl: bv5 = feq[f32, {TRAP_SUBNORMAL}] 0:bv32, 0:bv32, 4:bv3
        jump ghost
      ghost:
{ghost}        ret
      done:
        ret
    }}"))?;
    let image = ReadOnlyImage::new(&[])?;
    let limits = Limits { max_ops: 1, max_blocks: 2, ..Limits::default() };
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, None, false)?;
    let scope = Scope::new(&prepared, limits);
    let done = reach(&scope, BlockId(3))?;
    let Verdict::Witnessed(replayed) = &done else { return Err(format!("{done:?}")) };
    let Witness { params, .. } = replayed.candidate();
    assert_eq!(params[0].low_u64(), 0);
    Ok(())
}

/// A selected load under the RAM contract lowers its address once, for both its fault
/// check and its value.
#[test]
fn selected_ram_loads_lower_their_address_once() -> Result<(), String> {
    let f = parse("fn @f() -> () {
      entry:
        %x: bv8 = read_mem[bv8, le, align=1] 0x1000:bv32
        ret
    }")?;
    let byte = [7u8];
    let ranges = [(0x1000u64, &byte[..])];
    let image = ReadOnlyImage::new(&ranges)?;
    let limits = Limits { max_ops: 1, max_gates: 5, ..Limits::default() };
    let prepared = PreparedFunction::new(Cow::Owned(f), &image, Some(&arch_common::abi::AAPCS), false)?;
    let scope = Scope::new(&prepared, limits);
    assert_eq!(assert(&scope, BlockId(0), &value(0), Cmp::Eq, Rhs::constant(7))?, Verdict::Proved);
    Ok(())
}
