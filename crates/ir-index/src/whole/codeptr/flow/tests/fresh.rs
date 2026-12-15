use super::*;
use flow::fresh::{analyze, Certificates, Source};
use ir_analysis::project::Allocation;

fn proof(program: &str, source: Source, helper: Option<&str>) -> Result<Certificates, String> {
    proof_crossing(program, source, helper, |_, _| false)
}

fn proof_crossing(program: &str, source: Source, helper: Option<&str>, preserves: impl Fn(Address, RegId) -> bool) -> Result<Certificates, String> {
    let abi = &arch_x86::WIN64;
    let body = local_abi(at(10), program, abi)?.flow.expect("catalog");
    let f = parse(&format!("fn @local() -> () {{ entry: {program} }}"))?;
    ir_core::verify::verify(&f).map_err(|e| e.to_string())?;
    let helper = helper.map(|text| -> Result<_, String> {
        let f = parse(&format!("fn @local() -> () {{ entry: {text} }}"))?;
        ir_core::verify::verify(&f).map_err(|e| e.to_string())?;
        Ok((local_abi(at(2), text, abi)?.flow.expect("callee"), f))
    }).transpose()?;
    Ok(analyze(at(10), &f, &body, abi, FrameContract::AbiPrivateLocals,
        &flow::fresh::Environment { regions: &[], method: &|_, _| None, buffer: &|_| false, preservation: &|_, _| None },
        |entry| (entry == at(1)).then(|| source.clone()), preserves,
        |entry| helper.as_ref().filter(|_| entry == at(2)).map(|(body, f)| (body, f.clone())).ok_or("load_failed")))
}

fn birth() -> Source {
    Source::Declared(Allocation::Allocate { bytes: 1, count: None, result: 0, nullable: false, zeroed: false, exclusive: true })
}

const ALLOCATE: &str = "write_reg[1, bv64] 32:bv64
    call 0:bv32, 1:bv64, allocated
  allocated:
    %p: bv64 = read_reg[0, bv64]";
const STAMP: &str = "write_mem[bv64, le, align=1] %p, 0x4000:bv64";

#[test]
fn frame_reload_preserves_the_saved_register_premise_but_not_an_exact_size() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let prefix = "%sp: bv64 = read_reg[4, bv64]
        %cell: bv64 = sub %sp, 16:bv64
        %push: bv64 = sub %sp, 80:bv64
        write_reg[4, bv64] %push
        write_reg[5, bv64] %cell
        write_mem[bv64, le, align=1] %cell, 32:bv64
        call 0:bv32, 2:bv64, after
      after:
        %fp: bv64 = read_reg[5, bv64]";
    for (address, extra, guarded) in [
        ("%cell", "", false),
        ("%fp", "", true),
        ("%cell", "%other: bv64 = sub %fp, 8:bv64\nwrite_mem[bv64, le, align=1] %other, 1:bv64", true),
        ("%cell", "write_mem[bv64, le, align=1] %fp, 32:bv64", true),
    ] {
        let program = format!("{prefix}
            {extra}
            %size: bv64 = read_mem[bv64, le, align=1] {address}
            write_reg[1, bv64] %size
            call 0:bv32, 1:bv64, done
          done: ret");
        let body = local_abi(at(10), &program, abi)?.flow.expect("catalog");
        let arg = body.blocks[1].argument(RegId(1)).expect("conditional reload");
        assert_eq!(arg.base, Base::Static(32));
        assert!(arg.conditions.stack_frame);
        assert_eq!(arg.conditions.open_call_preservation, guarded);
        assert_eq!(body.frame_conditions.open_call_preservation, !extra.is_empty());
        let facts = proof(&program, birth(), None)?;
        assert_eq!(facts.returned.map(|o| o.origin.min_bytes), (!guarded).then_some(32));
        if guarded { assert!(facts.exclusive_results.is_empty() && facts.forwarded.is_none()); }
    }
    Ok(())
}

#[test]
fn virtual_init_and_buffer_publication_require_intact_fresh_slots() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let function = |text: &str| parse(&format!("fn @local() -> () {{ entry: {text} }}"));
    for (known, delta, off, suffix, allowed) in [
        (true, 8, 0, "", true),
        (true, 8, 16, "write_mem[bv64, le, align=1] 0x5000:bv64, %next", true),
        (true, 7, 0, "", false),
        (false, 8, 0, "", false),
        (true, 8, 1, "", false),
        (true, 8, 0, "write_mem[bv64, le, align=1] 0x5100:bv64, %p", false),
        (true, 8, 0, "%alias: bv64 = read_mem[bv64, le, align=1] %slot\nwrite_mem[bv8, le, align=1] %alias, 0:bv8", false),
        (true, 8, 0, "call 0:bv32, 3:bv64, unknown\nunknown:", false),
        (true, 8, 0, "call 0:bv32, 4:bv64, next\nnext:", true),
        (true, 8, 0, "call 0:bv32, 5:bv64, next\nnext:", false),
    ] {
        let program = format!("{ALLOCATE}\n{STAMP}
            write_reg[1, bv64] %p
            %table: bv64 = read_mem[bv64, le, align=1] %p
            %slotfn: bv64 = add %table, 16:bv64
            %init: bv64 = read_mem[bv64, le, align=1] %slotfn
            call 0:bv32, %init, publish
          publish:
            %cursor: bv64 = read_mem[bv64, le, align=1] 0x5000:bv64
            %slot: bv64 = add %cursor, {off}:bv64
            %next: bv64 = add %cursor, 8:bv64
            write_mem[bv64, le, align=1] %slot, %p
            {suffix}
            write_reg[0, bv64] %p
            ret");
        let init = format!("%this: bv64 = read_reg[1, bv64]
            %field: bv64 = add %this, {delta}:bv64
            write_mem[bv8, le, align=1] %field, 1:bv8
            %cond: bv1 = read_reg[19, bv1]
            br_if %cond, first, second
          first: write_reg[2, bv64] %this
            ret
          second: ret");
        let caller = local_abi(at(10), &program, abi)?.flow.expect("factory");
        let helper = local_abi(at(2), &init, abi)?.flow.expect("method");
        let after = "ret";
        let reload = "%buffer: bv64 = read_mem[bv64, le, align=1] 0x5000:bv64
            %alias: bv64 = read_mem[bv64, le, align=1] %buffer
            write_mem[bv8, le, align=1] %alias, 1:bv8\nret";
        let disjoint = local_abi(at(4), after, abi)?.flow.expect("disjoint");
        let alias = local_abi(at(5), reload, abi)?.flow.expect("alias");
        let env = flow::fresh::Environment {
            regions: &[crate::GlobalRegion { start: 0x5000, end: 0x6000 }],
            method: &|t, s| (known && t == 0x4000 && s == 16).then_some(at(2)),
            buffer: &|p| p.cell == 0x5000 && p.writer == at(10).into(),
            preservation: &|a, p| (a == at(4) || a == at(5)).then(|| FunctionSummary::default()
                .preservation(p, &[], FrameContract::AbiPrivateLocals)).flatten(),
        };
        let verified = analyze(at(10), &function(&program)?, &caller, abi, FrameContract::AbiPrivateLocals,
            &env, |a| (a == at(1)).then(birth), |_, _| false, |a| {
                let (body, text) = match a.pc {
                    2 => (&helper, init.as_str()), 4 => (&disjoint, after), 5 => (&alias, reload),
                    _ => return Err("load_failed"),
                };
                Ok((body, function(text).map_err(|_| "parse")?))
            });
        assert_eq!(verified.returned.is_some(), allowed, "{program}");
        if allowed && off == 0 && suffix.is_empty() {
            for changed in [program.replace("call 0:bv32, %init", "call 1:bv32, %init"),
                program.replace("align=1] %slotfn", "align=32] %slotfn")] {
                let caller = local_abi(at(10), &changed, abi)?.flow.expect("factory");
                let failed = analyze(at(10), &function(&changed)?, &caller, abi, FrameContract::AbiPrivateLocals,
                    &env, |a| (a == at(1)).then(birth), |_, _| false, |a|
                        (a == at(2)).then_some((&helper, function(&init).map_err(|_| "parse")?)).ok_or("load_failed"));
                assert!(failed.returned.is_none());
                assert!(failed.reads.contains_key(&caller.dispatches[&BlockId(1)].table));
            }
        }
        if let Some(object) = verified.returned {
            assert_eq!(object.stamps[0].0.table, 0x4000);
            let escape = object.origin.fresh_except_escaped_to.expect("buffer");
            assert_eq!(escape.publications[0].buffer_offset, Some(off));
            assert_ne!(object.origin.aliases & (1 << 2), 0);
            if suffix.contains("call") {
                assert_eq!(escape.calls[0].basis, ir_analysis::memory::Preservation::CheckedElementUses);
            }
        }
    }
    Ok(())
}

#[test]
fn abstention_factory_interference_before_dispatch() -> Result<(), String> {
    let source = proof(&format!("{ALLOCATE}\n{STAMP}\nret"), birth(), None)?.returned.expect("factory");
    for (delta, escape, intact) in [(8,false,true), (7,false,false), (0,false,false), (8,true,false)] {
        let expose = if escape { "write_reg[1, bv64] %p" } else { "" };
        let program = format!("call 0:bv32, 1:bv64, allocated
            allocated:
                %p: bv64 = read_reg[0, bv64]
                %alias: bv64 = add %p, {delta}:bv64
                write_mem[bv8, le, align=1] %alias, 1:bv8
                write_reg[0, bv64] 0:bv64
                {expose}
                call 0:bv32, 3:bv64, use
            use:
                %v: bv64 = read_mem[bv64, le, align=1] %p
                write_reg[0, bv64] %v
                ret");
        let facts = proof(&program, Source::Factory(source.clone()), None)?;
        let stamps: Vec<_> = facts.reads.values().flat_map(|o| o.stamps.iter().map(|s| s.0.table)).collect();
        if intact { assert_eq!(stamps, [0x4000]); }
        else { assert!(stamps.is_empty(), "{program}: {stamps:?}"); }
    }
    Ok(())
}

#[test]
fn fresh_transitive_return_and_unrelated_call_require_all_uses() -> Result<(), String> {
    let factory = proof(&format!("{ALLOCATE}\n{STAMP}\nret"), birth(), None)?.returned.expect("factory");
    let wrapper = proof("call 0:bv32, 1:bv64, done\ndone: ret", Source::Factory(factory), None)?.returned.expect("wrapper");
    assert_eq!((wrapper.origin.depth, wrapper.origin.min_bytes, wrapper.origin.allocator), (2, 32, at(1).into()));
    for (mutation, expected) in [
        ("", true),
        ("write_reg[1, bv64] %q\nwrite_reg[1, bv64] 0:bv64", true),
        ("write_mem[bv64, le, align=1] %q, 7:bv64", true),
        ("write_mem[bv64, le, align=1] 0x5000:bv64, %p", false),
        ("write_mem[bv64, le, align=1] 0x5000:bv64, %q", false),
        ("write_mem[bv64, le, align=1] %slot, %q\nwrite_reg[1, bv64] %slot", false),
        ("write_mem[bv64, le, align=1] %slot, %p", false),
        ("write_reg[1, bv64] %p", false), ("write_reg[1, bv64] %q", false),
        ("write_reg[3, bv64] %q", false),
        ("%d: bv64 = xor %p, 17:bv64\nwrite_reg[9, bv64] %d", false),
        ("%r: bv64 = sub %q, 1:bv64\nwrite_mem[bv8, le, align=1] %r, 1:bv8", false),
        ("%b: bv1 = read_reg[19, bv1]\nbr_if %b, left, right\nleft: jump merge\nright: write_reg[3, bv64] 12:bv64\njump merge\nmerge:", false),
    ] {
        let program = format!("call 0:bv32, 1:bv64, allocated
          allocated:
            %p: bv64 = read_reg[0, bv64]
            %q: bv64 = add %p, 8:bv64
            %sp: bv64 = read_reg[4, bv64]
            %slot: bv64 = sub %sp, 16:bv64
            write_reg[0, bv64] 0:bv64
            {mutation}
            call 0:bv32, 3:bv64, after
          after:
            %v: bv64 = read_mem[bv64, le, align=1] %p
            write_reg[0, bv64] %v
            ret");
        let verified = proof(&program, Source::Factory(wrapper.clone()), None)?;
        assert_eq!(verified.reads.values().next().and_then(|o| o.stamps.first().map(|s| s.0)).map(|s| s.table), expected.then_some(0x4000), "{mutation}");
    }
    Ok(())
}

#[test]
fn fresh_nested_installation_requires_bounded_non_escaping_uses() -> Result<(), String> {
    for (stamp, write, expected) in [
        ("", STAMP, true), (STAMP, STAMP, false),
        (STAMP, "write_mem[bv8, le, align=1] %p, 0:bv8", false),
        (STAMP, "write_mem[bv64, le, align=1] %q, 0:bv64", true),
        (STAMP, "write_mem[bv64, le, align=1] 0x5000:bv64, %q", false),
        (STAMP, "%z: bv64 = add %p, 32:bv64\nwrite_mem[bv8, le, align=1] %z, 1:bv8", false),
        (STAMP, "write_reg[1, bv64] %q\ncall 0:bv32, 3:bv64, out\nout:", false),
    ] {
        let helper = format!("%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 8:bv64\n{write}\nret");
        let program = format!("{ALLOCATE}\n{stamp}\nwrite_reg[1, bv64] %p\ncall 0:bv32, 2:bv64, after\nafter: write_reg[0, bv64] %p\nret");
        let result = proof(&program, birth(), Some(&helper))?;
        assert_eq!(result.returned.and_then(|o| o.stamps.first().map(|s| s.0)).map(|s| s.table), expected.then_some(0x4000), "{stamp} {write}");
    }
    Ok(())
}

#[test]
fn nullable_factory_cannot_prove_success_with_a_stale_publication() -> Result<(), String> {
    use ir_analysis::memory::{ConfinedEscape, Publication};
    let mut factory = proof(&format!("{ALLOCATE}\n{STAMP}\nret"), birth(), None)?.returned.expect("factory");
    factory.origin.nullable = true;
    factory.origin.fresh_except_escaped_to = Some(Box::new(ConfinedEscape {
        derived_access_only_through_load: true, slots_preserved: vec![0], calls: vec![],
        publications: vec![Publication { cell: 0x5000, buffer_offset: None, writer: at(1).into(), block: 1, instruction: 2,
            bits: 64, store: at(3).into() }],
    }));
    for (guard, allowed) in [("", false), ("%new: bv64 = read_reg[0, bv64]\n%failed: bv1 = eq %new, 0:bv64
        br_if %failed, end, success\nsuccess:", true)] {
        let program = format!("call 0:bv32, 1:bv64, after
          after: {guard}
            %old: bv64 = read_mem[bv64, le, align=1] 0x5000:bv64
            %null: bv1 = eq %old, 0:bv64
            br_if %null, end, use
          use: %v: bv64 = read_mem[bv64, le, align=1] %old
            write_reg[0, bv64] %v
            ret
          end: ret");
        let facts = proof(&program, Source::Factory(factory.clone()), None)?;
        assert_eq!(facts.reads.values().next().map(|o| o.stamps[0].0.table), allowed.then_some(0x4000));
    }
    Ok(())
}

#[test]
fn fresh_rejects_repeated_birth_unknown_size_and_unchecked_null() -> Result<(), String> {
    let normal = format!("{ALLOCATE}\n{STAMP}\nret");
    for program in [normal.replace("32:bv64", "0:bv64"), normal.replace("32:bv64", "7:bv64"),
        format!("jump again\nagain: {ALLOCATE}\n{STAMP}\n%b: bv1 = read_reg[19, bv1]\nbr_if %b, again, exit\nexit: ret")] {
        assert!(proof(&program, birth(), None)?.returned.is_none());
    }
    let nullable = Source::Declared(Allocation::Allocate { bytes: 1, count: None, result: 0, nullable: true, zeroed: false, exclusive: true });
    assert!(proof(&normal, nullable.clone(), None)?.returned.is_none());
    let checked = format!("{ALLOCATE}\n%b: bv1 = eq %p, 0:bv64\nbr_if %b, fail, ok\nok: {STAMP}\nret\nfail: write_reg[0, bv64] 0:bv64\nret");
    assert!(proof(&checked, nullable.clone(), None)?.returned.is_some_and(|o| o.origin.nullable));
    let clobber = checked.replace("fail: write_reg[0, bv64] 0:bv64", "fail: write_reg[0, bv64] 0:bv64\nbarrier[fence]");
    assert!(proof(&clobber, nullable, None)?.returned.is_none());
    let untrusted = Source::Declared(Allocation::Allocate { bytes: 1, count: None, result: 0,
        nullable: false, zeroed: false, exclusive: false });
    assert!(proof(&normal, untrusted, None)?.returned.is_none());
    Ok(())
}

#[test]
fn fresh_aligned_out_requires_private_cleared_cell_on_success() -> Result<(), String> {
    let op = Allocation::AlignedOut { slot: 1, alignment: 2, bytes: 8, status: 0, status_bits: 32, exclusive: true };
    let source = Source::Declared(op);
    let event = |status| op.normal_return(Width::B64, |_| Some(32), |_| Some(status), Some(0x8000)).expect("event");
    assert_eq!(event(1 << 32).fresh, Some((0x8000, 32)));
    assert_eq!(event(1).fresh, None);
    for (offset, comparison, clear, valid) in [(16, "eq", true, true), (32, "eq", true, false),
        (16, "ne", true, false), (16, "eq", false, false)] {
        let clear = if clear { "write_mem[bv64, le, align=1] %cell, 0:bv64" } else { "" };
        let program = format!("%sp: bv64 = read_reg[4, bv64]
            %frame: bv64 = sub %sp, 64:bv64
            %cell: bv64 = sub %sp, {offset}:bv64
            write_reg[4, bv64] %frame
            write_reg[8, bv64] 32:bv64
            write_reg[2, bv64] 8:bv64
            write_reg[1, bv64] %cell
            call 0:bv32, 1:bv64, check
          check:
            %status: bv64 = read_reg[0, bv64]
            %low: bv32 = extract[0, bv32] %status
            %ok: bv1 = {comparison} %low, 0:bv32
            br_if %ok, success, failure
          success:
            %p: bv64 = read_mem[bv64, le, align=1] %cell
            {clear}
            {STAMP}
            write_reg[0, bv64] %p
            ret
          failure:
            write_reg[0, bv64] 0:bv64
            ret");
        assert_eq!(proof(&program, source.clone(), None)?.returned.and_then(|o| o.stamps.first().map(|s| s.0)).is_some(), valid, "{program}");
        if valid {
            for bad in [program.replace("extract[0", "extract[1"), program.replace("bv32", "bv16").replace("call 0:bv16", "call 0:bv32"),
                program.replace("%low, 0:bv32", "%status, 0:bv64")] {
                assert!(proof(&bad, source.clone(), None)?.returned.is_none(), "{bad}");
            }
        }
    }
    Ok(())
}

const RETRY: &str = "%size: bv64 = read_reg[1, bv64]
        jump retry(%size)
      retry(%n: bv64):
        write_reg[3, bv64] %n
        write_reg[1, bv64] %n
        call 0:bv32, 1:bv64, test
      test:
        %p: bv64 = read_reg[0, bv64]
        %zero: bv1 = eq %p, 0:bv64
        br_if %zero, failed, done
      failed:
        call 0:bv32, 3:bv64, again
      again:
        %saved: bv64 = read_reg[3, bv64]
        jump retry(%saved)
      done:
        ret";

#[test]
fn symbolic_forwarding_excludes_only_its_own_concrete_failure() -> Result<(), String> {
    let wrapper = "call 0:bv32, 1:bv64, done\ndone: ret";
    let simple = proof(wrapper, birth(), None)?;
    assert!(simple.forwarded.is_some());
    assert!(simple.rejection.is_none() && simple.rejected_births.is_empty());

    let mixed = format!("%size: bv64 = read_reg[1, bv64]\n{ALLOCATE}
        write_mem[bv64, le, align=1] 0x5000:bv64, %p
        write_reg[1, bv64] %size\n{wrapper}");
    let result = proof(&mixed, birth(), None)?;
    assert!(result.forwarded.is_some());
    let [(id, failure)] = result.rejected_births.as_slice() else { panic!("{:?}", result.rejected_births) };
    assert_eq!((*id, failure.reason), (BlockId(0), "escape"));
    Ok(())
}

#[test]
fn retry_forwards_only_a_single_successful_generation_and_invariant_size() -> Result<(), String> {
    let allocator = Source::Declared(Allocation::Allocate { bytes: 1, count: None, result: 0, nullable: true, zeroed: false, exclusive: true });
    let program = RETRY;
    let saved = |entry, reg| (entry == at(1) || entry == at(3)) && reg == RegId(3);
    assert!(proof(program, allocator.clone(), None)?.forwarded.is_none());
    for changed in [at(1), at(3)] {
        assert!(proof_crossing(program, allocator.clone(), None, |entry, reg| entry != changed && saved(entry, reg))?.forwarded.is_none());
    }
    let summary = proof_crossing(program, allocator.clone(), None, saved)?.forwarded.expect("size forwarding");
    let installed = proof(&format!("{ALLOCATE}\n{STAMP}\nret"), Source::Forwarded(summary), None)?.returned.expect("installed");
    assert_eq!((installed.origin.allocator, installed.origin.depth, installed.origin.min_bytes, installed.origin.nullable),
        (at(1).into(), 2, 32, false));
    assert!(installed.stamps[0].0.open_call_preservation);
    let conditional = format!("write_reg[3, bv64] 32:bv64\ncall 0:bv32, 3:bv64, next\nnext:
        %n: bv64 = read_reg[3, bv64]\n{}\n{STAMP}\nret", ALLOCATE.replace("32:bv64", "%n"));
    for source in [birth(), Source::Forwarded(summary)] {
        assert!(proof(&conditional, source, None)?.returned.is_none());
    }
    for bad in [program.replace("jump retry(%saved)", "jump retry(8:bv64)"),
        program.replace("%zero: bv1", "write_mem[bv64, le, align=1] 0x9000:bv64, %p\n%zero: bv1"),
        program.replace("failed, done", "done, failed"),
        program.replace("done:\n        ret", "done:\n        write_reg[0, bv64] 8:bv64\n        ret"),
        program.replace("done:\n        ret", "done:\n        write_mem[bv64, le, align=1] 0x9000:bv64, %p\n        ret"),
        program.replace("read_reg[3, bv64]", "read_reg[2, bv64]")] {
        assert!(proof_crossing(&bad, allocator.clone(), None, saved)?.forwarded.is_none(), "{bad}");
    }
    Ok(())
}

// The final slot word reaches the transfer only through a private spill.
// The raw two-load shape is absent; the ordinary receiver slice sees it.
const RELOADED_DISPATCH: &str = "%sp: bv64 = read_reg[4, bv64]
    %local: bv64 = sub %sp, 72:bv64
    %cell: bv64 = sub %sp, 16:bv64
    write_reg[4, bv64] %local
    %table: bv64 = read_mem[bv64, le, align=1] %p
    %field: bv64 = add %table, 8:bv64
    %ptr: bv64 = read_mem[bv64, le, align=1] %field
    write_mem[bv64, le, align=1] %cell, %ptr
    %reload: bv64 = read_mem[bv64, le, align=1] %cell
    call 0:bv32, %reload, end
  end: ret";

#[test]
fn retry_uses_untouched_saved_lanes_on_cold_and_replayed_components() -> Result<(), String> {
    use crate::whole::{BuildOptions, build_exporting};
    use ir_analysis::discover::{Discovery, Limits};
    let abi = &arch_x86::WIN64;
    let op = Allocation::Allocate { bytes: 1, count: None, result: 0, nullable: true, zeroed: false, exclusive: true };
    let allocators = BTreeMap::from([(at(1), op)]);
    let declared = BTreeMap::from([(at(1), parse("fn @allocate() -> () { entry:
        %result: bv64 = havoc[bv64]
        write_reg[0, bv64] %result
        %sp: bv64 = read_reg[4, bv64]
        %pop: bv64 = add %sp, 8:bv64
        write_reg[4, bv64] %pop
        ret }")?)]);
    let entries = [1, 2, 3, 10, 20].map(|pc| (at(pc), format!("f{pc}"))).into();
    let bytes = [10u64, 20].map(u64::to_le_bytes).concat();
    let image = [(0x4000, bytes.as_slice())];
    let program = format!("{}\n{STAMP}\n{RELOADED_DISPATCH}", ALLOCATE.replace("1:bv64, allocated", "2:bv64, allocated"));
    for clobber in [false, true] {
        let load = |entry: Address| {
            let text = match entry.pc {
                2 => RETRY,
                3 if clobber => "write_reg[3, bv64] 0:bv64\nret",
                3 | 20 => "ret",
                10 => &program,
                _ => return Err("unexpected body".into()),
            };
            let f = parse(&format!("fn @body() -> () {{ entry: {text} }}"))?;
            let mut found = Discovery::default();
            let mut sources = Provenance::new();
            for (n, b) in f.blocks.iter().enumerate() {
                let id = BlockId(n as u32);
                for site in (0..b.insts.len()).map(|i| Site::Inst(id, i)).chain([Site::Term(id)]) {
                    sources.insert(site, vec![SourceInst { address: entry, bytes: Box::new([0]) }].into());
                }
            }
            found.functions.insert(entry, f);
            found.provenance.insert(entry, sources);
            Ok(found)
        };
        let options = BuildOptions { reusable: Some("fixture"), declared: Some(&declared), declared_allocators: Some(&allocators),
            frame_contract: FrameContract::AbiPrivateLocals, ..Default::default() };
        let (cold, _, products) = build_exporting(&entries, abi, &image, Limits::default(), options, load)?;
        let table = crate::ReuseTable { fingerprint: "fixture".into(), schedule: products.schedule,
            components: products.components, ..Default::default() };
        let (warm, profile, _) = build_exporting(&entries, abi, &image, Limits::default(),
            BuildOptions { reuse: Some(&table), ..options }, load)?;
        assert_eq!(cold, warm);
        assert_eq!(profile.reused_sccs, 5);
        assert_eq!(profile.reanalyzed_sccs, 0);
        let wrapper = cold.iter().find(|row| row.entry == at(2).into()).expect("retry wrapper");
        assert_eq!(wrapper.diagnostics.iter().any(|d| d.starts_with("factory-reject ")), clobber, "{:?}", wrapper.diagnostics);
        let row = cold.iter().find(|row| row.entry == at(10).into()).expect("caller");
        let site = &row.indirect_sites.as_ref().expect("inventory")[0];
        assert_eq!(site.evidence.fresh.is_some(), !clobber, "{site:?}");
        if !clobber {
            assert_eq!(site.targets, [at(20).into()]);
            assert!(site.evidence.conditions.open_call_preservation);
            assert_eq!(row.fresh_stores[0].table, 0x4000);
        }
    }
    Ok(())
}

#[test]
fn only_literal_null_can_join_a_fresh_result() -> Result<(), String> {
    let head = format!("{ALLOCATE}\n{STAMP}
        %c: bv1 = read_reg[19, bv1]
        br_if %c, left, right
      left: jump merge(%p)
      right: jump merge(0:bv64)
      merge(%choice: bv64):");
    let nullable = format!("{head}\nwrite_reg[0, bv64] %choice\nret");
    let dispatch = format!("{head}
        %zero: bv1 = eq %choice, 0:bv64
        br_if %zero, null, success
      null: ret
      success:
        %table: bv64 = read_mem[bv64, le, align=1] %choice
        write_reg[0, bv64] %table
        ret");
    assert!(proof(&nullable, birth(), None)?.returned.is_some_and(|o| o.origin.nullable));
    assert!(proof(&nullable.replace("merge(0:", "merge(32:"), birth(), None)?.returned.is_none());
    assert_eq!(proof(&dispatch, birth(), None)?.reads.len(), 1);
    for bad in [dispatch.replace("merge(0:", "merge(32:"), dispatch.replace("null, success", "success, null"),
        dispatch.replace("right: jump merge(0:bv64)", "right: %x: bv64 = read_reg[2, bv64]\njump merge(%x)")] {
        assert!(proof(&bad, birth(), None)?.reads.is_empty(), "{bad}");
    }
    Ok(())
}

#[test]
fn demanded_export_distinguishes_no_seed_from_an_observing_callee() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let owner = at(10);
    let program = format!("{ALLOCATE}\n{STAMP}\nwrite_reg[1, bv64] %p\ncall 0:bv32, 2:bv64, done\ndone: write_reg[0, bv64] %p\nret");
    let body = parse(&format!("fn @factory() -> () {{ entry: {program} }}"))?;
    let declared = BTreeMap::from([(at(1), parse("fn @allocator() -> () { entry: ret }")?)]);
    let Source::Declared(op) = birth() else { unreachable!() };
    let allocators = BTreeMap::from([(at(1), op)]);
    let exports = BTreeSet::from([owner]);
    for (seeded, reason) in [(true, "load_host_observer"), (true, "helper_load_work"), (false, "no_seed")] {
        let mut factory = local_abi(owner, &program, abi)?;
        factory.wire.declared = seeded;
        factory.direct.extend([(BlockId(0), at(1)), (BlockId(1), at(2))]);
        let mut helper = local_abi(at(2), "ret", abi)?;
        if reason == "helper_load_work" {
            helper.size.items = MAX_IMAGE_WORK + 1;
        } else {
            helper.wire.effects.host_observer = true;
            helper.wire.effects.unknown_call = true;
        }
        let mut catalog = [factory, helper];
        let indices = BTreeMap::from([(owner, 0), (at(2), 1)]);
        let options = crate::whole::BuildOptions { exports: Some(&exports), declared: Some(&declared),
            declared_allocators: seeded.then_some(&allocators), frame_contract: FrameContract::AbiPrivateLocals, ..Default::default() };
        let items = BTreeMap::new();
        let joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(),0),
            &|_| true, &|_| false, None, &|_| Default::default(), &BTreeMap::new(), None, None);
        let mut transport = Transport::default();
        transport.certify(options, abi, &joined, &items, &catalog, &[vec![1],vec![0]], &indices, |a| (a == owner).then(|| body.clone()));
        transport.facts.record_checks(&mut catalog, &indices);
        let notes = &catalog[0].wire.diagnostics;
        let line = notes.iter().find(|line| line.starts_with("factory-reject fresh ")).expect("rejected export");
        assert!(line.contains(reason), "{line}");
        if seeded { assert!(line.contains("callee=0x2") && line.contains("bb1"), "{line}"); }
        if reason == "load_host_observer" { assert!(line.contains("observer=unknown_call"), "{line}"); }
    }
    Ok(())
}

#[test]
fn earlier_escape_and_returned_generation_have_independent_rejections() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let owner = at(10);
    let program = format!("{ALLOCATE}
        write_mem[bv64, le, align=1] 0x5000:bv64, %p
        write_reg[1, bv64] 32:bv64
        call 0:bv32, 1:bv64, second
      second: %q: bv64 = read_reg[0, bv64]
        write_reg[0, bv64] %q
        ret");
    let body = parse(&format!("fn @factory() -> () {{ entry: {program} }}"))?;
    let declared = BTreeMap::from([(at(1), parse("fn @allocator() -> () { entry: ret }")?)]);
    let Source::Declared(op) = birth() else { unreachable!() };
    let allocators = BTreeMap::from([(at(1), op)]);
    let exports = BTreeSet::from([owner]);
    let options = crate::whole::BuildOptions { exports: Some(&exports), declared: Some(&declared),
        declared_allocators: Some(&allocators), frame_contract: FrameContract::AbiPrivateLocals, ..Default::default() };
    let mut factory = local_abi(owner, &program, abi)?;
    factory.wire.declared = true;
    factory.direct.extend([(BlockId(0), at(1)), (BlockId(1), at(1))]);
    let mut catalog = [factory];
    let indices = BTreeMap::from([(owner, 0)]);
    let items = BTreeMap::new();
    let joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(),0),
        &|_| true, &|_| false, None, &|_| Default::default(), &BTreeMap::new(), None, None);
    let mut transport = Transport::default();
    transport.certify(options, abi, &joined, &items, &catalog, &[vec![0]], &indices, |a| (a == owner).then(|| body.clone()));
    let reasons = &transport.facts.rejections;
    assert!(reasons[&(owner, BlockId(0))].contains("fresh escape"), "{reasons:?}");
    assert!(reasons[&(owner, BlockId(1))].contains("fresh no_stamp owner=0xa bb1"), "{reasons:?}");
    transport.facts.record_checks(&mut catalog, &indices);
    let notes = &catalog[0].wire.diagnostics;
    assert!(notes.iter().any(|d| d.starts_with("factory-reject fresh escape")));
    assert!(notes.iter().any(|d| d.starts_with("factory-reject fresh no_stamp")));
    Ok(())
}

#[test]
fn fresh_walk_distinguishes_work_depth_and_helper_visits() -> Result<(), String> {
    let program = format!("{ALLOCATE}\nwrite_reg[1, bv64] %p\ncall 0:bv32, 2:bv64, done\ndone: ret");
    for (helper, expected) in [("call 0:bv32, 2:bv64, done\ndone: ret", "call_depth"),
        ("jump cycle\ncycle: %c: bv1 = read_reg[19, bv1]\nbr_if %c, cycle, done\ndone: ret", "visit_limit")] {
        let failure = proof(&program, birth(), Some(helper))?.rejection.expect("helper budget");
        assert_eq!((failure.owner, failure.reason), (at(2), expected));
    }
    let abi = &arch_x86::WIN64;
    let mut f = parse(&format!("fn @factory() -> () {{ entry: {ALLOCATE}\nwrite_reg[0, bv64] %p\nret }}"))?;
    let insts = &mut f.blocks[1].insts;
    insts.resize(32768, insts[1].clone());
    let body = flow::collect(&f, abi, FrameContract::AbiPrivateLocals, &Provenance::new(), &|_, _| None).map_err(str::to_owned)?;
    let facts = analyze(at(10), &f, &body, abi, FrameContract::AbiPrivateLocals,
        &flow::fresh::Environment { regions: &[], method: &|_, _| None, buffer: &|_| false, preservation: &|_, _| None },
        |entry| (entry == at(1)).then(birth), |_, _| false, |_| Err("unexpected load"));
    assert_eq!(facts.rejection.expect("walk budget").reason, "walk_work");
    Ok(())
}

#[test]
fn failed_factory_reports_first_spill_or_escape_before_result_checks() -> Result<(), String> {
    for (store, delta, reason) in [("%home", 8, "positive_home_spill"), ("%home", 48, "outside_frame"), ("0x5000:bv64", 8, "escape")] {
        // The allocator's own home is below entry SP, disjoint from this spill.
        let program = format!("%sp: bv64 = read_reg[4, bv64]\n%frame: bv64 = sub %sp, 48:bv64\nwrite_reg[4, bv64] %frame
            {ALLOCATE}\n{STAMP}\n%home: bv64 = add %sp, {delta}:bv64\nwrite_mem[bv64, le, align=1] {store}, %p\nret");
        let verified = proof(&program, birth(), None)?;
        assert!(verified.returned.is_none());
        let failure = verified.rejection.expect("first rejected operation");
        assert_eq!((failure.reason, failure.at), (reason, At { block: BlockId(1), index: 3 }));
    }
    Ok(())
}

#[test]
fn literal_null_exit_does_not_mask_escape_on_the_other_arm() -> Result<(), String> {
    let program = format!("{ALLOCATE}\n{STAMP}
        %condition: bv1 = read_reg[19, bv1]
        br_if %condition, publish, empty
      publish: write_mem[bv64, le, align=1] 0x5000:bv64, %p
        ret
      empty: write_reg[0, bv64] 0:bv64
        ret");
    let failure = proof(&program, birth(), None)?.rejection.expect("rejected export");
    assert_eq!((failure.reason, failure.at), ("escape", At { block: BlockId(2), index: 0 }));
    Ok(())
}

#[test]
fn private_spill_requires_exact_isolation_across_all_callee_paths() -> Result<(), String> {
    let program = format!("{ALLOCATE}\n{STAMP}
        %sp: bv64 = read_reg[4, bv64]
        %cell: bv64 = sub %sp, 16:bv64
        %frame: bv64 = sub %sp, 64:bv64
        write_reg[4, bv64] %frame
        write_mem[bv64, le, align=1] %cell, %p
        write_reg[0, bv64] 0:bv64
        call 0:bv32, 2:bv64, after
      after:
        %alias: bv64 = read_mem[bv64, le, align=1] %cell
        %table: bv64 = read_mem[bv64, le, align=1] %alias
        write_reg[0, bv64] %table
        ret");
    let safe = "%s: bv64 = read_reg[4, bv64]\n%after: bv64 = add %s, 8:bv64\nwrite_reg[4, bv64] %after
        %c: bv1 = read_reg[19, bv1]\nbr_if %c, left, right\nleft: jump done\nright: jump done\ndone: ret";
    assert_eq!(proof(&program, birth(), Some(safe))?.reads.len(), 1);
    let changed = safe.replace("left: jump done", "left: write_reg[4, bv64] %s\njump done");
    assert!(proof(&program, birth(), Some(&changed))?.reads.is_empty());
    let export = program.replace("write_reg[0, bv64] %table", "write_mem[bv64, le, align=1] %cell, 0:bv64\nwrite_reg[0, bv64] %alias");
    let stamp = proof(&export, birth(), Some(safe))?.returned.and_then(|o| o.stamps.first().map(|s| s.0)).expect("export");
    assert!(stamp.stack_frame && stamp.open_call_preservation);
    let exposed = program.replace("call 0:bv32, 2:", "write_reg[1, bv64] %cell\ncall 0:bv32, 2:");
    assert_eq!(proof(&exposed, birth(), Some(safe))?.rejection.expect("live spill").reason, "exposed");
    let read = "%sp: bv64 = read_reg[4, bv64]\n%arg: bv64 = add %sp, 48:bv64\n%x: bv64 = read_mem[bv64, le, align=1] %arg\nret";
    let failed = proof(&program, birth(), Some(read))?.rejection.expect("nested argument read");
    assert_eq!((failed.owner, failed.at.index, failed.reason), (at(2), 2, "hidden_home"));
    for (p, h) in [(&program, None), (&program, Some(read)), (&exposed, Some(safe)),
        (&program.replace("16:bv64", "40:bv64"), Some(safe)),
        (&program.replace("after:", "after: write_mem[bv8, le, align=1] %cell, 0:bv8"), Some(safe))] {
        assert!(proof(p, birth(), h)?.reads.is_empty(), "{p}");
    }
    Ok(())
}

#[test]
fn multi_block_constructor_requires_every_arm_to_preserve_and_not_publish() -> Result<(), String> {
    let program = format!("{ALLOCATE}\nwrite_reg[1, bv64] %p\ncall 0:bv32, 2:bv64, after\nafter: ret");
    for (write, valid) in [("write_mem[bv32, le, align=1] %q, 7:bv32", true),
        ("write_mem[bv64, le, align=1] 0x7000:bv64, %q", false),
        ("write_mem[bv64, le, align=1] %p, 0x8000:bv64", false),
        ("call 0:bv32, 3:bv64, opaque\nopaque:", false)] {
        let helper = format!("%p: bv64 = read_reg[1, bv64]\n{STAMP}
            %q: bv64 = add %p, 8:bv64
            %c: bv1 = read_reg[19, bv1]
            br_if %c, left, right
          left: {write}
            jump done
          right: jump done
          done: write_reg[0, bv64] %p
            ret");
        let cert = proof(&program, birth(), Some(&helper))?;
        assert_eq!(cert.returned.and_then(|o| o.stamps.first().map(|s| s.0)).map(|s| s.table), valid.then_some(0x4000), "{write}");
    }
    Ok(())
}

#[test]
fn nested_direct_borrow_propagates_aliases_and_vetoes_publication() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let program = format!("{ALLOCATE}\nwrite_reg[1, bv64] %p\ncall 0:bv32, 2:bv64, next\nnext: ret");
    let middle = "call 0:bv32, 3:bv64, next\nnext: ret";
    let function = |text: &str| parse(&format!("fn @local() -> () {{ entry: {text} }}"));
    let caller = local_abi(at(10), &program, abi)?.flow.expect("caller");
    let outer = local_abi(at(2), middle, abi)?.flow.expect("outer");
    for (publish, expected) in [("", true), ("write_mem[bv64, le, align=1] 0x7000:bv64, %p", false)] {
        let leaf = format!("%p: bv64 = read_reg[1, bv64]\n{STAMP}\n{publish}\nwrite_reg[0, bv64] %p\nret");
        let inner = local_abi(at(3), &leaf, abi)?.flow.expect("inner");
        let result = analyze(at(10), &function(&program)?, &caller, abi, FrameContract::AbiPrivateLocals,
            &flow::fresh::Environment { regions: &[], method: &|_, _| None, buffer: &|_| false, preservation: &|_, _| None },
            |entry| (entry == at(1)).then_some(birth()), |_, _| false, |entry| {
                if entry == at(2) { Ok((&outer, function(middle).map_err(|_| "parse")?)) }
                else if entry == at(3) { Ok((&inner, function(&leaf).map_err(|_| "parse")?)) } else { Err("load_failed") }
            });
        assert_eq!(result.returned.and_then(|o| o.stamps.first().map(|s| s.0)).map(|s| s.writer), expected.then_some(at(3).into()));
    }
    Ok(())
}

#[test]
fn only_an_unescaped_exclusive_receiver_separates_constructor_literals() -> Result<(),String> {
    let abi = &arch_x86::WIN64;
    let owner = at(10);
    let ctor = at(2);
    let method = at(20);
    for (exclusive, nullable, publish, second, expected) in [
        (true,false,false,None,true), (false,false,false,None,false), (true,true,false,None,false),
        (true,false,true,None,false), (true,false,false,Some(true),true), (true,false,false,Some(false),false),
    ] {
        let text = format!("{ALLOCATE}
            {}
            write_reg[1, bv64] %p
            call 0:bv32, 2:bv64, read
          read:
            %q: bv64 = read_reg[0, bv64]
            {}
            %table: bv64 = read_mem[bv64, le, align=1] %q
            %field: bv64 = add %table, 16:bv64
            %ptr: bv64 = read_mem[bv64, le, align=1] %field
            call 0:bv32, %ptr, end
          end: ret", if publish { "write_mem[bv64, le, align=1] 0x5000:bv64, %p" } else { "" },
            if second.is_some() {
                "write_reg[1, bv64] 32:bv64
                 write_reg[2, bv64] 0:bv64
                 write_reg[8, bv64] 0:bv64
                 write_reg[9, bv64] 0:bv64
                 call 0:bv32, 3:bv64, store
               store:
                 %other: bv64 = read_reg[0, bv64]
                 write_mem[bv8, le, align=1] %other, 0:bv8"
            } else { "" });
        let mut caller = local_abi(owner,&text,abi)?;
        caller.wire.declared = true;
        caller.direct.extend([(BlockId(0),at(1)),(BlockId(1),ctor)]);
        if second.is_some() { caller.direct.push((BlockId(2),at(3))); }
        let mut constructor = local_abi(ctor,&format!("%p: bv64 = read_reg[1, bv64]
            {STAMP}
            %flag: bv1 = read_reg[19, bv1]
            %dest: bv64 = select %flag, 0x6008:bv64, 0x7000:bv64
            write_mem[bv8, le, align=1] %dest, 0:bv8
            write_reg[0, bv64] %p
            ret"),abi)?;
        constructor.wire.receiver_stamps.push(flow::Stamp { returned:false, register:1, offset:0,
            table:0x4000, writer:ctor.into(), store:at(3).into(), stack_frame:false, open_call_preservation:false });
        let mut target = local_abi(method,"ret",abi)?;
        target.wire.method_slots.push((0x4000,2));
        let mut catalog = [caller,constructor,target];
        let indices = BTreeMap::from([(owner,0),(ctor,1),(method,2)]);
        let mut reader = collected();
        let block = BlockId(if second.is_some() { 3 } else { 2 });
        reader.sources.insert(block,owner.into());
        reader.facts.sites.push(IndirectSite { block, transfer:Some(Transfer::Context(owner.context)),
            conditions:Default::default(), extension:None, origin:None });
        let items = BTreeMap::from([(owner,reader)]);
        let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
            &|_| true,&|_| false,None,&|_| Default::default(),&BTreeMap::new(),None,None);
        let mut declared = BTreeMap::from([(at(1),parse("fn @allocator() -> () { entry: ret }")?)]);
        let mut allocators = BTreeMap::from([(at(1),Allocation::Allocate { bytes:1, count:None, result:0, nullable, zeroed:false, exclusive })]);
        if let Some(exclusive) = second {
            declared.insert(at(3),parse("fn @other() -> () { entry: ret }")?);
            allocators.insert(at(3),Allocation::Allocate { bytes:1, count:None, result:0, nullable:false, zeroed:false, exclusive });
        }
        let options = crate::whole::BuildOptions { declared:Some(&declared), declared_allocators:Some(&allocators),
            immutable_vtables:&[0x4000], frame_contract:FrameContract::AbiPrivateLocals, ..Default::default() };
        let mut transport = Transport::default();
        let body = parse(&format!("fn @local() -> () {{ entry: {text} }}"))?;
        transport.certify(options,abi,&joined,&items,&catalog,&[vec![1],vec![2],vec![0]],&indices,
            |entry| (entry == owner).then(|| body.clone()));
        transport.facts.record_checks(&mut catalog,&indices);
        immutable::apply(&catalog,&indices,&[0x4000],&mut joined,&items,abi,&Default::default(),&BTreeMap::new());
        let row = &joined.records[&owner][0];
        assert_eq!(row.targets, if expected { vec![method.into()] } else { vec![] }, "{exclusive} {nullable} {publish} {second:?}");
        if expected { assert!(row.evidence.conditions.declared_body); }
    }
    Ok(())
}

#[test]
fn raw_nullable_phi_dispatch_reaches_resolution_without_a_receiver_slice() -> Result<(), String> {
    let (owner, method) = (at(10), at(20));
    let bytes = [owner.pc, method.pc].map(u64::to_le_bytes).concat();
    let spans = [(0x4000, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    for (alternative, spill, expected) in [(0, false, true), (8, false, false), (0, true, true)] {
        let text = format!("{ALLOCATE}\n{STAMP}
            %c: bv1 = read_reg[19, bv1]
            br_if %c, left, right
          left: jump merge(%p)
          right: jump merge({alternative}:bv64)
          merge(%chosen: bv64):
            %zero: bv1 = eq %chosen, 0:bv64
            br_if %zero, end, read
          read:
            %table: bv64 = read_mem[bv64, le, align=1] %chosen
            %field: bv64 = add %table, 8:bv64
            %ptr: bv64 = read_mem[bv64, le, align=1] %field
            call 0:bv32, %ptr, end
          end: ret");
        let text = if spill {
            format!("{ALLOCATE}\n{STAMP}\n{RELOADED_DISPATCH}")
        } else { text };
        let mut caller = local(owner, &text, &image)?;
        caller.wire.declared = true;
        caller.direct.push((BlockId(0), at(1)));
        let block = BlockId(if spill { 1 } else { 5 });
        if spill {
            let body = caller.flow.as_ref().expect("body");
            assert!(body.dispatches.is_empty());
            let target = &body.blocks[block.0 as usize];
            assert!(target.target.is_some_and(|p| p.conditions.stack_frame), "{:?}", target.target_loss);
        }
        let mut reader = collected();
        reader.sources.insert(block, owner.into());
        reader.facts.sites.push(IndirectSite { block, transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        reader.facts.table_stores.push((Site::Inst(BlockId(1), 1), 0x4000));
        let items = BTreeMap::from([(owner, reader), (method, collected())]);
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        let Source::Declared(op) = birth() else { unreachable!() };
        let declared = BTreeMap::from([(at(1), parse("fn @allocator() -> () { entry: ret }")?)]);
        let allocators = BTreeMap::from([(at(1), op)]);
        let options = crate::whole::BuildOptions { declared: Some(&declared), declared_allocators: Some(&allocators),
            frame_contract: FrameContract::AbiPrivateLocals, ..Default::default() };
        let mut unused = local(at(30), &format!("{ALLOCATE}\n{STAMP}\nret"), &image)?;
        unused.wire.declared = true;
        let catalog = [caller, unused];
        let mut transport = Transport::default();
        let body = parse(&format!("fn @local() -> () {{ entry: {text} }}"))?;
        transport.certify(options, &arch_x86::WIN64, &joined, &items, &catalog, &[vec![0], vec![1]],
            &BTreeMap::from([(owner, 0), (at(30), 1)]), |entry| {
                assert_eq!(entry, owner, "undemanded result was re-lifted");
                Some(body.clone())
            });
        resolve(&catalog, &items, &mut joined, &arch_x86::WIN64, &image, None, None, &|_| Default::default(), transport);
        let row = &joined.records[&owner][0];
        assert_eq!(row.evidence.fresh.is_some(), expected, "{row:?}");
        assert_eq!(row.targets, if expected { vec![method.into()] } else { vec![] });
        if expected {
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert!(row.evidence.conditions.fresh_unaliased);
            if spill { assert!(row.evidence.conditions.stack_frame); }
        }
    }
    Ok(())
}
