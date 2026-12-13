use super::*;
use flow::fresh::{analyze, Certificates, Source};
use ir_analysis::project::Allocation;

fn proof(program: &str, source: Source, helper: Option<&str>) -> Result<Certificates, String> {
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
        |entry| (entry == at(1)).then_some(source),
        |entry| helper.as_ref().filter(|_| entry == at(2)).map(|(body, f)| (body, f.clone()))))
}

fn birth() -> Source {
    Source::Declared(Allocation::Allocate { bytes: 1, count: None, result: 0, nullable: false, zeroed: false })
}

const ALLOCATE: &str = "write_reg[1, bv64] 32:bv64
    call 0:bv32, 1:bv64, allocated
  allocated:
    %p: bv64 = read_reg[0, bv64]";
const STAMP: &str = "write_mem[bv64, le, align=1] %p, 0x4000:bv64";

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
        let verified = proof(&program, Source::Factory(wrapper), None)?;
        assert_eq!(verified.reads.values().next().and_then(|o| o.stamp).map(|s| s.table), expected.then_some(0x4000), "{mutation}");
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
        assert_eq!(result.returned.and_then(|o| o.stamp).map(|s| s.table), expected.then_some(0x4000), "{stamp} {write}");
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
    let nullable = Source::Declared(Allocation::Allocate { bytes: 1, count: None, result: 0, nullable: true, zeroed: false });
    assert!(proof(&normal, nullable, None)?.returned.is_none());
    let checked = format!("{ALLOCATE}\n%b: bv1 = eq %p, 0:bv64\nbr_if %b, fail, ok\nok: {STAMP}\nret\nfail: write_reg[0, bv64] 0:bv64\nret");
    assert!(proof(&checked, nullable, None)?.returned.is_some_and(|o| o.origin.nullable));
    Ok(())
}

#[test]
fn fresh_aligned_out_requires_private_cleared_cell_on_success() -> Result<(), String> {
    let source = Source::Declared(Allocation::AlignedOut { slot: 1, alignment: 2, bytes: 8, status: 0 });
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
            %ok: bv1 = {comparison} %status, 0:bv64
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
        assert_eq!(proof(&program, source, None)?.returned.and_then(|o| o.stamp).is_some(), valid, "{program}");
    }
    Ok(())
}

#[test]
fn retry_forwards_only_a_single_successful_generation_and_invariant_size() -> Result<(), String> {
    let allocator = Source::Declared(Allocation::Allocate { bytes: 1, count: None, result: 0, nullable: true, zeroed: false });
    let program = "%size: bv64 = read_reg[1, bv64]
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
    let summary = proof(program, allocator, None)?.forwarded.expect("size forwarding");
    let installed = proof(&format!("{ALLOCATE}\n{STAMP}\nret"), Source::Forwarded(summary), None)?.returned.expect("installed");
    assert_eq!((installed.origin.allocator, installed.origin.depth, installed.origin.min_bytes, installed.origin.nullable),
        (at(1).into(), 2, 32, false));
    for bad in [program.replace("jump retry(%saved)", "jump retry(8:bv64)"),
        program.replace("%zero: bv1", "write_mem[bv64, le, align=1] 0x9000:bv64, %p\n%zero: bv1"),
        program.replace("failed, done", "done, failed"),
        program.replace("done:\n        ret", "done:\n        write_reg[0, bv64] 8:bv64\n        ret"),
        program.replace("done:\n        ret", "done:\n        write_mem[bv64, le, align=1] 0x9000:bv64, %p\n        ret"),
        program.replace("read_reg[3, bv64]", "read_reg[2, bv64]")] {
        assert!(proof(&bad, allocator, None)?.forwarded.is_none(), "{bad}");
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
    let safe = "%c: bv1 = read_reg[19, bv1]\nbr_if %c, left, right\nleft: jump done\nright: jump done\ndone: ret";
    assert_eq!(proof(&program, birth(), Some(safe))?.reads.len(), 1);
    let exposed = program.replace("call 0:bv32, 2:", "write_reg[1, bv64] %cell\ncall 0:bv32, 2:");
    let read = "%sp: bv64 = read_reg[4, bv64]\n%arg: bv64 = add %sp, 48:bv64\n%x: bv64 = read_mem[bv64, le, align=1] %arg\nret";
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
        assert_eq!(cert.returned.and_then(|o| o.stamp).map(|s| s.table), valid.then_some(0x4000), "{write}");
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
            |entry| (entry == at(1)).then_some(birth()), |entry| {
                if entry == at(2) { Some((&outer, function(middle).ok()?)) }
                else if entry == at(3) { Some((&inner, function(&leaf).ok()?)) } else { None }
            });
        assert_eq!(result.returned.and_then(|o| o.stamp).map(|s| s.writer), expected.then_some(at(3).into()));
    }
    Ok(())
}
