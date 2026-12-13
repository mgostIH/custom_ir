use super::*;
use flow::fresh::{analyze, Certificates, Leaf, Source};
use ir_analysis::project::Allocation;

fn proof(program: &str, source: Source, helper: Option<&Body>) -> Result<Certificates, String> {
    let abi = &arch_x86::WIN64;
    let body = local_abi(at(10), program, abi)?.flow.expect("catalog");
    let f = parse(&format!("fn @local() -> () {{ entry: {program} }}"))?;
    ir_core::verify::verify(&f).map_err(|e| e.to_string())?;
    Ok(analyze(at(10), &f, &body, abi, FrameContract::AbiPrivateLocals,
        |entry| (entry == at(1)).then_some(source),
        |entry| (entry == at(2)).then_some(Leaf { body: helper?, inputs: &[1], kills: &[] })))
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
        let helper = local_abi(at(2), &format!("%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 8:bv64\n{write}\nret"), &arch_x86::WIN64)?;
        let program = format!("{ALLOCATE}\n{stamp}\nwrite_reg[1, bv64] %p\ncall 0:bv32, 2:bv64, after\nafter: write_reg[0, bv64] %p\nret");
        let result = proof(&program, birth(), helper.flow.as_ref())?;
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
