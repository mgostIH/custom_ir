use super::{EDGES, FRAME, Image, Result, array, encoder, layout, seal, slice, token};
use ir_sat::proof::{
    BvVal, CallBinding, CheckedSummary, Dependencies, Error, Goal, LiveExpr, Procedure,
    RawExprArena, RawOp, RawSort, Solver, Term, Terms, Universal,
};
use ir_sdk::verify::script::{BlockId, Body, Register, Slice, Unsigned, X86Reg, bytes_eq, forall};

#[path = "cases.rs"]
mod cases;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Variant {
    Original,
    Base,
    EncodedLength,
    Count,
    Map,
    Corrupt,
    ReturnToken,
    Continuation,
    ReadSet,
    WriteSet,
    ShortFrame,
    StackAlias,
}

fn exports() -> Result<CallBinding, Error> {
    Ok(CallBinding::new()
        .export("P", "P", array(64)?)
        .export("k", "k", RawSort::bv(64)?))
}

// Import a literal, not a mutable ghost whose initial value a cut can forget.
fn witnesses(s: &mut Terms, variant: Variant) -> Result<CallBinding, Error> {
    let binding = CallBinding::new();
    if !matches!(variant, Variant::Count | Variant::Map) {
        return Ok(binding.import("k", "k").import("P", "P"));
    }
    let mut raw = RawExprArena::new();
    let zero = raw.bv(BvVal::from_u64(0, 64));
    if variant == Variant::Count {
        let wrong = LiveExpr::from_raw(s, &raw, zero, &[])?;
        Ok(binding.import_expr(s, "k", wrong)?.import("P", "P"))
    } else {
        let width = std::num::NonZeroU16::new(64).ok_or(Error::InvalidTerm)?;
        let empty = raw.apply(RawOp::ConstArray(width.try_into()?), &[zero])?;
        let wrong = LiveExpr::from_raw(s, &raw, empty, &[])?;
        binding.import("k", "k").import_expr(s, "P", wrong)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Stage {
    Decoded = 1,
    Decode = 2,
    Encoded = 3,
    Encode = 4,
}

// Each segment carries the ABI state and a snapshot of the saved RBX.
// Only the linked encoder resume opens k and P; the incoming clause there
// proves the encoding against the *wrapper* snapshot through the CALL push.
fn carry(
    s: &mut Terms,
    p: &mut Procedure<'_>,
    at: BlockId,
    [src, tmp, out]: [Slice; 3],
    stage: Stage,
) -> Result<()> {
    let sp = p.entry().reg(X86Reg::RSP.id())?;
    let saved = p.entry().reg(X86Reg::RBX.id())?;
    let abi = p.target().abi();
    for reg in abi
        .callee_saved
        .iter()
        .copied()
        .chain([X86Reg::DF.id(), X86Reg::MXCSR.id()])
    {
        if reg != abi.stack_pointer && reg != X86Reg::RBX.id() {
            let before = p.entry().reg(reg)?;
            let cut = p.cut(s, at)?;
            let same = s.eq(cut.state().reg(reg)?, before);
            cut.clauses.assert(format!("live reg {}", reg.0), same);
        }
    }
    let cut = p.cut(s, at)?;
    let state = cut.state();
    let zero = s.bv_zero(64);
    let n = src.length();
    let reserved = s.bv_u64(24, 64);
    let top = s.bvsub(sp, reserved);
    let eight = s.bv_u64(8, 64);
    let slot = s.bvsub(sp, eight);
    // A singleton universal lets the incoming frame instantiate exactly the
    // eight static byte addresses of the saved word, not a dynamic shift.
    let lo = s.bv_zero(65);
    let hi = s.bv_u64(1, 65);
    let rbx = forall(s, "saved RBX", lo, hi, |s, _| {
        let word = token(s, state.ram(), slot);
        Ok(s.eq(saved, word))
    })?;
    cut.cursor(lo);
    cut.clauses.for_all(rbx);
    cut.rank.push(Unsigned::constant(s, stage as u128));
    for (reg, expected) in [(X86Reg::RSP, top), (X86Reg::RBX, out.base())] {
        let actual = cut.state().reg(reg.id())?;
        cut.clauses
            .assert(format!("live {reg:?}"), s.eq(actual, expected));
    }
    if stage == Stage::Decoded {
        let actual = cut.state().reg(X86Reg::RAX.id())?;
        let decoded = bytes_eq(
            s,
            "decoder result",
            cut.state().ram(),
            out,
            src.snapshot(),
            n,
        )?;
        cut.clauses.assert("decoded length", s.eq(actual, n));
        cut.clauses.for_all(decoded);
        return Ok(());
    }
    let tmp_arg = cut.state().reg(X86Reg::R11.id())?;
    cut.clauses.assert("saved tmp", s.eq(tmp_arg, tmp.base()));
    if stage != Stage::Encode {
        let state = cut.state();
        let k = state.ghost("k")?;
        let map = state.ghosts().map(s, "P")?;
        let first = map.select(s, zero)?;
        let last = map.select(s, k)?;
        let twice = s.bvadd(k, k);
        let m = state.reg(X86Reg::RAX.id())?;
        let runs = encoder::completed(s, state, src, tmp)?;
        cut.clauses.assert("origin", s.eq(first, zero));
        cut.clauses.assert("end", s.eq(last, n));
        cut.clauses.assert("run count", s.bvule(k, n));
        cut.clauses.assert("encoded length", s.eq(m, twice));
        cut.clauses.for_all(runs);
        if stage == Stage::Decode {
            for (reg, expected) in [
                (X86Reg::RDI, tmp.base()),
                (X86Reg::RSI, twice),
                (X86Reg::RDX, out.base()),
            ] {
                let actual = cut.state().reg(reg.id())?;
                cut.clauses
                    .assert(format!("decoder {reg:?}"), s.eq(actual, expected));
            }
        }
    } else {
        for (reg, expected) in [
            (X86Reg::RDI, src.base()),
            (X86Reg::RSI, n),
            (X86Reg::RDX, tmp.base()),
        ] {
            let actual = cut.state().reg(reg.id())?;
            cut.clauses
                .assert(format!("encoder {reg:?}"), s.eq(actual, expected));
        }
    }
    Ok(())
}

fn driver<'a>(
    s: &mut Terms,
    body: &'a Body,
    enc: &CheckedSummary,
    dec: &CheckedSummary,
    variant: Variant,
) -> Result<(Procedure<'a>, Term)> {
    let mut p = Procedure::new(s, body.program())?;
    let first = body.call_site_to(enc.address().pc)?;
    let second = body.call_site_to(dec.address().pc)?;
    let calls = &body
        .program()
        .machine_body()
        .ok_or(Error::AbiMismatch)?
        .calls;
    assert_eq!(calls.len(), 2);
    let n = p.entry().reg(X86Reg::RSI.id())?;
    let sp = p.entry().reg(X86Reg::RSP.id())?;
    let capacity = s.bvadd(n, n);
    let src = slice(s, &p, X86Reg::RDI, n)?;
    let tmp = slice(s, &p, X86Reg::RDX, capacity)?;
    let out = slice(s, &p, X86Reg::RCX, n)?;
    let depth = if variant == Variant::ShortFrame {
        FRAME - 8
    } else {
        FRAME
    };
    let domain = layout(s, &mut p, &[src, tmp, out], depth)?;
    if variant != Variant::ReadSet {
        p.layout.reads.push(tmp);
    }
    if variant == Variant::WriteSet {
        p.layout.modifies.retain(|span| span.base() != out.base());
    }
    let limit = s.bv_u64(u64::MAX / 2, 64);
    let bound = s.bvule(n, limit);
    let requested = s.and2(domain.requested, bound);
    p.requires = requested;
    p.call_with(s, first, enc, exports()?)?;
    // These are the wrapper's immutable inputs. The temporary, by contrast,
    // is read from the decoder's actual RAM after the spill and CALL push.
    let binding = witnesses(s, variant)?
        .import_expr(s, "src_snapshot", p.entry().live_ram(s)?)?
        .import_expr(s, "src_base", p.entry().live_reg(s, X86Reg::RDI.id())?)?
        .import_expr(s, "n", p.entry().live_reg(s, X86Reg::RSI.id())?)?;
    p.call_with(s, second, dec, binding)?;
    let returned = p.exit().reg(X86Reg::RAX.id())?;
    p.ensures.assert("decoded length", s.eq(returned, n));
    p.ensures.for_all(bytes_eq(
        s,
        "decoded bytes",
        p.exit().ram(),
        out,
        src.snapshot(),
        n,
    )?);
    p.ensures
        .for_all(src.snapshot().preserved(s, p.exit().ram())?);
    if variant == Variant::ReturnToken {
        let target = p.exit().transfer().ok_or(Error::AbiMismatch)?.1;
        let actual = token(s, p.entry().ram(), sp);
        let one = s.bv_u64(1, 64);
        let wrong = s.bvadd(actual, one);
        p.ensures
            .assert("wrong stack return token", s.eq(target, wrong));
    }
    let linked = calls[&first].bind(
        body.program().entry(),
        body.function(),
        first,
        enc.address(),
    )?;
    let setup = body.block_at(calls[&first].source().pc)?;
    let buffers = [src, tmp, out];
    carry(s, &mut p, setup, buffers, Stage::Encode)?;
    carry(s, &mut p, linked.continuation.edge, buffers, Stage::Encoded)?;
    if variant == Variant::Original {
        let decode = body.block_at(calls[&second].source().pc)?;
        carry(s, &mut p, decode, buffers, Stage::Decode)?;
        let resume = calls[&second].bind(
            body.program().entry(),
            body.function(),
            second,
            dec.address(),
        )?;
        carry(s, &mut p, resume.continuation.edge, buffers, Stage::Decoded)?;
    }
    if variant == Variant::Continuation {
        let resumed = p.point(s, linked.continuation.edge)?;
        let bytes = s.bv_u64(FRAME, 64);
        let slot = s.bvsub(sp, bytes);
        let saved = token(s, resumed.state().ram(), slot);
        let wrong = s.bv_u64(linked.continuation.resume.pc + 1, 64);
        resumed
            .clauses
            .assert("wrong linked continuation", s.eq(saved, wrong));
    }
    if variant == Variant::Original {
        println!(
            "rle_roundtrip: bb{} -> encoder, bb{} -> decoder; S-32 tokens, S-16 spill, S-8 saved RBX",
            first.0, second.0
        );
        return Ok((p, requested));
    }
    // Only the requested counter-domain drops tmp/stack separation. The
    // proposal above must still prove every layout requirement.
    let mut fixed = if variant == Variant::StackAlias {
        let src_away = domain.stack.disjoint(s, src)?;
        let out_away = domain.stack.disjoint(s, out)?;
        s.and(&[
            domain.stack_entry,
            domain.buffers_apart,
            bound,
            src.valid(),
            tmp.valid(),
            out.valid(),
            src_away,
            out_away,
        ])
    } else {
        requested
    };
    for (expr, value) in [
        (src.base(), 0x1000),
        (n, 1),
        (out.base(), 0x3000),
        (sp, 0x4008),
        (token(s, p.entry().ram(), sp), 0x1234),
    ] {
        let value = s.bv_u64(value, 64);
        let eq = s.eq(expr, value);
        fixed = s.and2(fixed, eq);
    }
    Ok((p, fixed))
}

fn negatives(
    s: &mut Solver,
    image: &Image,
    enc: &CheckedSummary,
    dec: &CheckedSummary,
) -> Result<()> {
    use Variant::*;
    for (variant, name, clause) in [
        (Base, "rle_bad_base", "encoded runs"),
        (EncodedLength, "rle_bad_m", "callee requires"),
        (Count, "rle_roundtrip", "callee requires"),
        (Map, "rle_roundtrip", "callee requires"),
        (Corrupt, "rle_corrupt", "encoded runs"),
        (ReturnToken, "rle_roundtrip", "wrong stack return token"),
        (Continuation, "rle_roundtrip", "wrong linked continuation"),
        (ReadSet, "rle_roundtrip", "callee reads"),
        (WriteSet, "rle_roundtrip", "callee modifies"),
        (ShortFrame, "rle_roundtrip", "modifies byte +0"),
        (StackAlias, "rle_roundtrip", "NarrowedDomain"),
    ] {
        let body = image.body(name)?;
        let (p, fixed) = driver(s, &body, enc, dec, variant)?;
        let tmp = p.entry().reg(X86Reg::RDX.id())?;
        let at = |s: &mut Terms, addr| {
            let base = s.bv_u64(addr, 64);
            let here = s.eq(tmp, base);
            s.and2(fixed, here)
        };
        let disjoint = at(s, 0x2000);
        let domain = if variant == StackAlias {
            // Same premises and canonical RET token, changing only tmp.
            p.check_requested(s, disjoint, EDGES)?;
            at(s, 0x3ff8)
        } else {
            disjoint
        };
        let error = p
            .check_requested(s, domain, EDGES)
            .expect_err("invalid call plan");
        // The kernel labels the entire scalar conjunction as one assertion;
        // it supplies a witness index only for the separate universal.
        let rejected = matches!(&error, Error::Diagnostic(d) if d.clause == clause && d.replay.is_none()
            && (clause != "callee requires" || (d.goal == Goal::Assertion && d.index.is_none()))
            && (clause != "encoded runs" || d.index.is_some()))
            || (variant == StackAlias && error == Error::NarrowedDomain);
        if !rejected {
            return Err(format!("{variant:?}: expected {clause}, got {error}").into());
        }
        println!("{variant:?}: rejected ({clause})");
        if matches!(variant, Base | EncodedLength | Corrupt) {
            cases::check(&body, enc, dec, variant)?;
        }
    }
    let body = image.body("rle_twice")?;
    let mut p = Procedure::new(s, body.program())?;
    let calls = &body
        .program()
        .machine_body()
        .ok_or(Error::AbiMismatch)?
        .calls;
    let mut sites: Vec<_> = calls
        .iter()
        .filter(|(_, c)| c.direct_targets().is_some_and(|(a, _)| a == enc.address()))
        .collect();
    sites.sort_by_key(|(_, c)| c.source().pc);
    let [(&a, _), (&b, _)] = sites[..] else {
        return Err("expected two encoder calls".into());
    };
    p.call_with(s, a, enc, exports()?)?;
    let exported = p.exit().ghost("k")?;
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let capture = Universal::with_index(
        s,
        "capture",
        zero,
        one,
        |_, _| exported,
        |s, i| Ok(s.eq(i, exported)),
    );
    assert_eq!(capture.expect_err("captured k"), Error::IndexCapture);
    assert_eq!(
        p.call_with(s, b, enc, exports()?),
        Err(Error::InvalidGhost("P".into()))
    );
    println!("rejected captured k and shared invocation-local encoder witnesses");
    Ok(())
}

pub(super) fn check(
    s: &mut Solver,
    image: &Image,
    enc: &CheckedSummary,
    dec: &CheckedSummary,
    checker: &super::Standalone,
) -> Result<()> {
    let body = image.body("rle_roundtrip")?;
    let (plan, domain) = driver(s, &body, enc, dec, Variant::Original)?;
    let theorem = seal("rle_roundtrip", image, checker, s, &plan, domain)?;
    let summary = theorem.summary();
    let cert = theorem.certificate();
    assert_eq!(cert.subjects.len(), 3);
    assert!(
        cert.subjects
            .values()
            .all(|subject| subject.image.is_some())
    );
    assert_eq!(
        &Dependencies::check(cert.dependencies.clone())?,
        summary.dependencies()
    );
    let obligations = summary.proof().obligations();
    let transport = obligations
        .iter()
        .find(|o| o.label == "encoded runs")
        .ok_or("missing transport obligation")?;
    let result = obligations
        .iter()
        .find(|o| o.label == "decoder result")
        .ok_or("missing decoded output")?;
    assert!(
        obligations
            .iter()
            .any(|o| o.label == "carried encoded runs" && !o.dependencies.is_empty())
    );
    assert!(result.dependencies.contains(&transport.id));
    if let Some(path) = std::env::var_os("RLE_PROOF_OUT") {
        std::fs::write(path, theorem.canonical_json()?)?;
    }
    cases::check(&body, enc, dec, Variant::Original)?;
    negatives(s, image, enc, dec)
}
