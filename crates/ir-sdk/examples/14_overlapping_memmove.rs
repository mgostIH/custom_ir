//! `cargo run --release -p ir-sdk --example 14_overlapping_memmove`
//!
//! Unbounded byte and REP loops plus a separate 16-byte MOVDQU block lemma.
//! Requires an x86-64 ELF assembler (CC). MEMMOVE_PROOF_DIR optionally saves
//! the v1 canonical comparison records; these are not offline proof authority.
#![forbid(unsafe_code)]

#[path = "14_overlapping_memmove/cases.rs"]
mod cases;
#[path = "14_overlapping_memmove/fixture.rs"]
mod fixture;

use fixture::Fixture;
use ir_sat::proof::export_v2::symbolic;
use ir_sdk::verify::script::*;
use object::{Object, ObjectSection};
use std::time::Instant;
use std::{env, fs, path::PathBuf};

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;
const EDGES: usize = 512;
const TICKS: u64 = 12_000_000_000;

#[derive(Clone, Copy, PartialEq)]
enum Family {
    Byte,
    Vector,
    Rep,
}

#[derive(Clone, Copy)]
struct CopySpec {
    src: Slice,
    dst: Slice,
    sp: Term,
    backwards: Term,
}

// Separate logical offsets (65 bits) from physical RAM read triggers (64).
// The copied range only needs to be instantiated at an incoming offset.
fn indexed(
    s: &mut Terms,
    label: &str,
    ram: Term,
    view: Slice,
    source: Slice,
    (lo, hi): (Term, Term),
) -> Result<Universal, Error> {
    let current = view.at(s, ram)?;
    let lo = s.zext(lo, 1);
    let hi = s.zext(hi, 1);
    forall(s, label, lo, hi, |s, wide| {
        let j = s.extract(wide, 63, 0);
        let before = source.snapshot().read_byte(s, j)?;
        Ok(current.read_byte(s, j)?.equals(s, before))
    })
}

impl CopySpec {
    fn contract(
        s: &mut Terms,
        plan: &mut ProofPlan<'_>,
        family: Family,
    ) -> Result<(Self, Term), Error> {
        let remaining = plan.entry().reg(X86Reg::RDX.id())?;
        let n = if family == Family::Vector {
            s.bv_u64(16, 64)
        } else {
            remaining
        };
        let from = plan.entry().reg(X86Reg::RSI.id())?;
        let to = plan.entry().reg(X86Reg::RDI.id())?;
        let sp = plan.entry().reg(X86Reg::RSP.id())?;
        let src = plan.slice(s, from, n)?;
        let dst = plan.slice(s, to, n)?;
        // Both views refer to the same entry RAM. Separate only the RET slot.
        plan.reads(src).modifies(dst);
        let stack = plan.sysv_layout(s, 0, &[src, dst])?;
        let token = plan.canonical_return_token(s)?;
        let enough = s.bvuge(remaining, n);
        let domain = s.and(&[src.valid(), dst.valid(), stack, token, enough]);
        let exit = plan.exit();
        let returned = s.eq(exit.reg(X86Reg::RAX.id())?, to);
        let clear = s.bv_zero(1);
        let df = s.eq(exit.reg(X86Reg::DF.id())?, clear);
        let zero = s.bv_zero(64);
        let copied = indexed(s, "snapshot copy", exit.ram(), dst, src, (zero, n))?;
        // The native checker adds a physical @proof/frame for exactly dst
        // at every cut and normal exit (including address u64::MAX).
        plan.ensure_stack_return(s)?
            .ensures("return destination", returned)?
            .ensures("DF clear", df)?
            .for_all(copied)?;
        let abi = plan.target().abi();
        for reg in abi.callee_saved.iter().copied().chain([X86Reg::MXCSR.id()]) {
            if reg != abi.stack_pointer {
                let same = s.eq(plan.entry().reg(reg)?, plan.exit().reg(reg)?);
                plan.ensures(format!("preserve reg {}", reg.0), same)?;
            }
        }
        // The last occupied byte must fit, not the exclusive end. Compare the
        // actual SUB/JAE selection with the mathematical 65-bit interval.
        let right = s.bvugt(to, from);
        let start = s.zext(from, 1);
        let len = s.zext(n, 1);
        let end = s.bvadd(start, len);
        let dest = s.zext(to, 1);
        let overlaps = s.bvult(dest, end);
        let backwards = s.and2(right, overlaps);
        Ok((
            Self {
                src,
                dst,
                sp,
                backwards,
            },
            domain,
        ))
    }

    // i separates the two ranges. Backward traversal starts at i=n and
    // decrements *before* accessing i-1.
    fn invariant(
        self,
        s: &mut Terms,
        cut: &mut Point<'_>,
        backward: bool,
        i: Term,
    ) -> Result<(), Error> {
        let n = self.src.length();
        let ram = cut.state().ram();
        let zero = s.bv_zero(64);
        let (done, pending) = if backward {
            ((i, n), (zero, i))
        } else {
            ((zero, i), (i, n))
        };
        let copied = indexed(s, "copied range", ram, self.dst, self.src, done)?;
        // Quantify unread bytes at their physical addresses. A lane load
        // triggers this fact at exactly (src + cursor) + lane, not at a
        // re-associated src + (cursor + lane) requiring an alias proof.
        let unread = Universal::physical(s, "unread source", |s, addr| {
            let j = s.bvsub(addr, self.src.base());
            let above = s.bvuge(j, pending.0);
            let below = s.bvult(j, pending.1);
            let pending = s.and2(above, below);
            let old = s.select(self.src.ram(), addr);
            let now = s.select(ram, addr);
            let same = s.eq(old, now);
            Ok(s.implies(pending, same))
        })?;
        let frame = Universal::physical(s, "outside copied range", |s, addr| {
            let j = s.bvsub(addr, self.dst.base());
            let above = s.bvuge(j, done.0);
            let below = s.bvult(j, done.1);
            let written = s.and2(above, below);
            let old = s.select(self.src.ram(), addr);
            let now = s.select(ram, addr);
            let same = s.eq(old, now);
            Ok(s.or2(written, same))
        })?;
        let selected = if backward {
            self.backwards
        } else {
            s.not(self.backwards)
        };
        let sp = cut.state().reg(X86Reg::RSP.id())?;
        let saved = cut.state().reg(X86Reg::RAX.id())?;
        let used = Unsigned::word(s, i)?;
        let remaining = if backward {
            used
        } else {
            Unsigned::word(s, n)?.minus(s, used)?
        };
        cut.assert("direction selection", selected)?
            .assert("cursor within length", s.bvule(i, n))?
            .assert("stack pointer", s.eq(sp, self.sp))?
            .assert("saved destination", s.eq(saved, self.dst.base()))?
            .for_all(copied)?
            .for_all(unread)?
            .for_all(frame)?
            .decreases([remaining]);
        Ok(())
    }

    // Cut at the store, not after it: all sixteen source bytes must
    // already be in XMM0, even when the two blocks overlap by 15 bytes.
    fn block(self, s: &mut Terms, plan: &mut ProofPlan<'_>, store: BlockId) -> Result<(), Error> {
        let base = self.src.base();
        let dst = self.dst.base();
        let before = self.src.ram();
        let width = self.dst.length();
        let remaining = plan.entry().reg(X86Reg::RDX.id())?;
        let after = plan.exit().reg(X86Reg::RCX.id())?;
        let next = s.bvsub(remaining, width);
        let consumed = s.eq(after, next);
        let decreased = s.bvult(after, remaining);
        plan.ensures("exact 16-byte progress", s.and2(consumed, decreased))?;
        // A forward unread byte lies above the loaded block and, for
        // right-disjoint ranges, below dst. A backward unread byte lies
        // below src with dst >= src. Cover the entire respective half-lines.
        let last = s.bv_u64(15, 64);
        let high = s.bvadd(base, last);
        let ram = plan.exit().ram();
        let future = Universal::physical(s, "unread future", |s, addr| {
            let below_dst = s.bvult(addr, dst);
            let left = s.bvule(dst, base);
            let safe_up = s.or2(left, below_dst);
            let above = s.bvugt(addr, high);
            let up = s.and2(above, safe_up);
            let right = s.bvuge(dst, base);
            let below = s.bvult(addr, base);
            let down = s.and2(below, right);
            let pending = s.or2(up, down);
            let old = s.select(before, addr);
            let now = s.select(ram, addr);
            let same = s.eq(old, now);
            Ok(s.implies(pending, same))
        })?;
        plan.for_all(future)?;
        let mut cut = plan.cut(s, store)?;
        let xmm = cut.state().reg(X86Reg::XMM0.id())?;
        let clear = s.bv_zero(1);
        let df = cut.state().reg(X86Reg::DF.id())?;
        let loaded = cut.state().ram();
        let untouched = Universal::physical(s, "no early write", |s, addr| {
            let old = s.select(before, addr);
            let now = s.select(loaded, addr);
            Ok(s.eq(old, now))
        })?;
        let sp = cut.state().reg(X86Reg::RSP.id())?;
        cut.assert("DF remains clear", s.eq(df, clear))?
            .assert("stack pointer", s.eq(sp, self.sp))?
            .for_all(untouched)?
            .decreases([Unsigned::constant(s, 1)]);
        for lane in 0..16 {
            let offset = s.bv_u64(lane, 64);
            let at = s.bvadd(base, offset);
            let bit = lane as u32 * 8;
            let byte = s.extract(xmm, bit + 7, bit);
            let old = s.select(self.src.ram(), at);
            cut.assert(format!("loaded lane {lane}"), s.eq(old, byte))?;
        }
        Ok(())
    }

    fn rep(
        self,
        s: &mut Terms,
        plan: &mut ProofPlan<'_>,
        body: &Body,
        instruction: BlockId,
        backward: bool,
    ) -> Result<()> {
        // The REP entry skips the loop for RCX=0. Its taken edge binds a
        // counted-loop parameter; the DF-dependent SSA delta is loop-invariant.
        let blocks = &body.function().blocks;
        let entry = &blocks[instruction.0 as usize];
        let ast::Term::BranchIf { yes, .. } = &entry.term else {
            return Err("expected REP count guard".into());
        };
        let [count] = blocks[yes.block.0 as usize].params.as_slice() else {
            return Err("expected REP loop parameter".into());
        };
        let delta = entry
            .insts
            .iter()
            .find(|inst| matches!(inst.op, ast::Op::Select))
            .and_then(|inst| inst.results.first())
            .ok_or("missing DF-dependent delta")?;
        let mut cut = plan.cut(s, yes.block)?;
        let state = cut.state();
        let n = self.src.length();
        let left = state.reg(X86Reg::RCX.id())?;
        let count = state.value(count.id)?;
        let delta = state.value(delta.id)?;
        let df = state.reg(X86Reg::DF.id())?;
        let source = state.reg(X86Reg::RSI.id())?;
        let target = state.reg(X86Reg::RDI.id())?;
        let zero = s.bv_zero(64);
        let one = s.bv_u64(1, 64);
        let i = if backward { left } else { s.bvsub(n, left) };
        let offset = if backward { s.bvsub(i, one) } else { i };
        let from = s.bvadd(self.src.base(), offset);
        let to = s.bvadd(self.dst.base(), offset);
        let flag = s.bv_u64(u64::from(backward), 1);
        let step = s.bv_u64(if backward { u64::MAX } else { 1 }, 64);
        cut.assert("nonzero RCX", s.bvult(zero, left))?
            .assert("remaining <= n", s.bvule(left, n))?
            .assert("REP SSA counter", s.eq(count, left))?
            .assert("direction flag", s.eq(df, flag))?
            .assert("REP stride", s.eq(delta, step))?
            .assert("source cursor", s.eq(source, from))?
            .assert("destination cursor", s.eq(target, to))?;
        self.invariant(s, &mut cut, backward, i)?;
        Ok(())
    }
}

fn proof<'a>(
    s: &mut Terms,
    fixture: &'a Fixture<'_>,
    family: Family,
) -> Result<(ProofPlan<'a>, Term)> {
    let mut plan = ProofPlan::new(s, &fixture.body)?;
    let (spec, domain) = CopySpec::contract(s, &mut plan, family)?;
    if family == Family::Vector {
        spec.block(s, &mut plan, fixture.head("block", "store")?)?;
        return Ok((plan, domain));
    }
    for (direction, backward) in [("up", false), ("down", true)] {
        if family == Family::Rep {
            let entry = fixture.head(direction, "rep")?;
            spec.rep(s, &mut plan, &fixture.body, entry, backward)?;
            continue;
        }
        let mut cut = plan.cut(s, fixture.head(direction, "byte")?)?;
        let i = cut.state().reg(X86Reg::RCX.id())?;
        let clear = s.bv_zero(1);
        let df = cut.state().reg(X86Reg::DF.id())?;
        cut.assert("DF remains clear", s.eq(df, clear))?;
        spec.invariant(s, &mut cut, backward, i)?;
    }
    Ok((plan, domain))
}

fn main() -> Result<()> {
    let bytes = fixture::compile()?;
    let obj = object::File::parse(&bytes[..])?;
    let text = obj
        .section_by_name(".text")
        .ok_or("missing .text")?
        .data()?;
    let checker = symbolic::Standalone::build()?;
    let output = env::var_os("MEMMOVE_PROOF_DIR").map(PathBuf::from);
    if let Some(dir) = &output {
        fs::create_dir_all(dir)?;
    }
    println!(
        "SysV: one RAM, symbolic valid Canonical48 slices (no buffer separation), readable RET slot, no stack writes"
    );
    for (name, family) in [
        ("copy_bytes", Family::Byte),
        ("copy_rep", Family::Rep),
        ("copy_vector", Family::Vector),
    ] {
        let fixture = Fixture::lift(&obj, name)?;
        let mut s = Solver::new();
        s.set_tick_limit(Some(TICKS));
        let (plan, domain) = proof(&mut s, &fixture, family)?;
        let start = Instant::now();
        let theorem = plan
            .check(&mut s, domain, EDGES)
            .map_err(|e| format!("{name}: {e}"))?;
        theorem
            .summary()
            .require(TerminationStatus::Total, Scope::Conditional)?;
        checker.gate(name, start.elapsed(), || {
            symbolic::procedure(&s, theorem.summary(), text, symbolic::LratProfile::RupOnly)
        })?;
        let cert = theorem.certificate();
        let subject = &cert.subjects[&cert.root];
        assert!(subject.image.is_some());
        if let Some(dir) = &output {
            fs::write(dir.join(format!("{name}.json")), theorem.canonical_json()?)?;
        }
        let cases = cases::geometry(&fixture.body, family)?;
        let scope = if family == Family::Vector {
            "one overlapping MOVDQU block, 16-byte progress"
        } else {
            "both directions, symbolic length"
        };
        println!(
            "{name} @ {:#x}: total, {scope}, snapshot equality + frame, per-access containment, ABI/DF; {} obligations, {cases} original-body cases",
            subject.entry,
            subject.obligations.len()
        );
    }
    cases::negatives(&obj)?;
    println!(
        "14_overlapping_memmove OK: byte and REP MOVSB loops + local 16-byte MOVDQU lemma (not a vector loop); 10 mutants rejected"
    );
    Ok(())
}
