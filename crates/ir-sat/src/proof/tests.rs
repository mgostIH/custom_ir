use super::*;
use arch_common::MachineTarget;
use sat_smt::SolveResult;

fn implies(s: &mut Solver, domain: Term, claim: Term) {
    let bad = s.not(claim);
    assert!(matches!(
        s.check_sat_assuming(&[domain, bad]),
        SolveResult::Unsat(_)
    ));
}

#[test]
fn slices_reject_wraparound_gap_crossings_and_noncanonical_bases() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let tt = s.tt();
    for (target, base, size, expected) in [
        (MachineTarget::X86_SYSV, u64::MAX, 1, true),
        (MachineTarget::X86_SYSV, u64::MAX, 2, false),
        (MachineTarget::X86_SYSV, u64::MAX, 0, true),
        (MachineTarget::X86_SYSV, 1 << 47, 0, false),
        (MachineTarget::X86_SYSV, (1 << 47) - 1, 2, false),
        (MachineTarget::X86_SYSV, 0, u64::MAX, false),
        (MachineTarget::MIPS_O32, 0x8000_0000, 1, false),
        (MachineTarget::MIPS_O32, 0xffff_ffff_8000_0000, 4, true),
        (MachineTarget::GBA, 0xffff_ffff, 2, false),
    ] {
        let width = u32::from(target.profile().register_pointer_width().bits());
        let addr = s.bv_u64(base, width);
        let len = s.bv_u64(size, width);
        let slice = Slice::new(&mut s, target, ram, addr, len)?;
        let ok = if expected {
            slice.valid()
        } else {
            s.not(slice.valid())
        };
        implies(&mut s, tt, ok);
        let past = slice.read_byte(&mut s, len)?;
        let invalid = s.not(past.guard);
        implies(&mut s, tt, invalid);
    }
    let zero = s.bv_zero(32);
    assert!(matches!(
        Slice::new(&mut s, MachineTarget::X86_SYSV, ram, zero, zero),
        Err(Error::InvalidTerm)
    ));
    let non_byte = s.declare_array("words", 64, 16);
    assert!(matches!(
        Slice::new(&mut s, MachineTarget::GBA, non_byte, zero, zero),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn snapshot_does_not_follow_live_ram_and_symbolic_frame_detects_overlap() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let base = s.declare_bv("base", 64);
    let n = s.declare_bv("n", 64);
    let at = s.declare_bv("store", 64);
    let one = s.bv_u64(1, 64);
    let bytes = Slice::new(&mut s, MachineTarget::X86_SYSV, ram, base, n)?;
    let store = Slice::new(&mut s, MachineTarget::X86_SYSV, ram, at, one)?;
    let saved = bytes.snapshot();
    let prior = s.select(ram, at);
    let changed = s.bvnot(prior);
    let updated = s.store(ram, at, changed);
    let separate = bytes.disjoint(&mut s, store)?;
    let preserved = saved.preserved(&mut s, updated)?;
    preserved.prove(&mut s, separate)?;
    let overlap = bytes.contains(&mut s, at)?;
    let collision = s.and2(overlap, store.valid());
    assert!(matches!(
        preserved.prove(&mut s, collision),
        Err(Error::Diagnostic(_))
    ));
    let index = s.bvsub(at, base);
    let old = saved.read_byte(&mut s, index)?;
    let live = bytes.at(&s, updated)?.read_byte(&mut s, index)?;
    let same = old.equals(&mut s, live);
    let different = s.not(same);
    implies(&mut s, collision, different);
    let empty = s.bv_zero(64);
    let empty = Slice::new(&mut s, MachineTarget::X86_SYSV, ram, at, empty)?;
    let disjoint = empty.disjoint(&mut s, store)?;
    implies(&mut s, store.valid(), disjoint);
    Ok(())
}

#[test]
fn introduction_is_fresh_and_elimination_cannot_escape_the_original_domain() -> Result<(), Error> {
    let mut s = Solver::new();
    let lo = s.declare_bv("lo", 8);
    let hi = s.declare_bv("hi", 8);
    let empty = s.bvuge(lo, hi);
    let nonempty = s.bvult(lo, hi);
    let never = Universal::new(&mut s, "never", lo, hi, |s, _| Ok(s.ff()))?;
    never.prove(&mut s, empty)?;
    let error = never.prove(&mut s, nonempty).expect_err("nonempty range");
    assert!(matches!(&error, Error::Diagnostic(d) if d.index.is_some()));
    let fact = Universal::new(&mut s, "between", lo, hi, |s, j| Ok(s.bvult(j, hi)))?;
    let proved = fact.prove(&mut s, nonempty)?;
    let claim = proved.instantiate(&mut s, lo)?;
    let all = s.tt();
    implies(&mut s, all, claim);
    assert_eq!(
        proved.instantiate(&mut s, hi),
        Err(Error::OutOfBounds("between".into()))
    );
    let fixed = s.bv_u64(3, 8);
    let low = s.eq(lo, fixed);
    let first = s.bv_u64(2, 8);
    let low_domain = s.and2(low, nonempty);
    let p = fact.prove(&mut s, low_domain)?;
    assert!(matches!(
        p.instantiate(&mut s, first),
        Err(Error::OutOfBounds(_))
    ));
    let captured = s.eq(fact.binder(), lo);
    assert!(matches!(
        fact.prove(&mut s, captured),
        Err(Error::IndexCapture)
    ));
    assert!(matches!(
        Universal::with_index(&mut s, "capture", lo, hi, |_, _| lo, |s, _| Ok(s.tt())),
        Err(Error::IndexCapture)
    ));
    assert!(matches!(
        Universal::new(&mut s, "witness", lo, hi, |s, j| {
            let witness = s.declare_bv("existential", 8);
            Ok(s.eq(j, witness))
        }),
        Err(Error::IndexCapture)
    ));
    let alien = s.declare_fun("not-abv", &[Sort::BitVec(8)], Sort::Bool);
    assert!(matches!(
        Universal::new(&mut s, "uf", lo, hi, |s, j| Ok(s.apply(alien, &[j]))),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn functional_map_store_preserves_prefix_and_updates_successor() -> Result<(), Error> {
    let mut s = Solver::new();
    let raw = s.declare_array("P", 8, 8);
    let p = Map::new(&s, raw)?;
    let k = s.declare_bv("k", 8);
    let i = s.declare_bv("i", 8);
    let r = s.declare_bv("r", 8);
    let zero = s.bv_zero(8);
    let one = s.bv_u64(1, 8);
    let next = s.bvadd(k, one);
    let sum = s.bvadd(i, r);
    let updated = p.store(&mut s, next, sum)?;
    let prior = Universal::new(&mut s, "prefix", zero, next, |s, j| {
        let a = p.select(s, j)?;
        let b = updated.select(s, j)?;
        Ok(s.eq(a, b))
    })?;
    let nowrap = s.bvugt(next, k);
    prior.prove(&mut s, nowrap)?;
    let at = updated.select(&mut s, next)?;
    let new = s.eq(at, sum);
    implies(&mut s, nowrap, new);
    let bad = s.bv_zero(16);
    assert!(matches!(p.store(&mut s, k, bad), Err(Error::InvalidTerm)));
    assert_eq!(p.select(&mut s, bad), Err(Error::InvalidTerm));
    Ok(())
}

#[test]
fn matrix_composition_checks_every_column_without_solver_gates() -> Result<(), Error> {
    let cols = |a, b| vec![BvVal::from_u128(a, 2), BvVal::from_u128(b, 2)];
    let swap = LinearMap::new(cols(2, 1))?;
    let id = LinearMap::new(cols(1, 2))?;
    assert_eq!(swap.then(&swap)?, id);
    assert_ne!(swap.then(&LinearMap::new(cols(2, 0))?)?, id);
    let mut s = Solver::new();
    let x = s.declare_bv("x", 2);
    let composed = swap.apply(&mut s, x)?;
    let composed = swap.apply(&mut s, composed)?;
    let same = s.eq(composed, x);
    let domain = s.tt();
    implies(&mut s, domain, same);
    Ok(())
}
