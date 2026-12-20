use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::{Analysis, Inferred, Tag, analyze, analyze_bounded};
use ir_core::{
    ast::{BlockId, Function, RegId},
    provenance::Address,
    text::parse,
};
use std::{collections::BTreeMap, fmt::Write};

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn input(r: &Analysis, pc: u64, register: u16) -> &Inferred {
    &r.types[r.signatures[&at(pc)].inputs[&RegId(register)].0]
}

fn offsets(ty: &Inferred) -> Vec<i64> {
    ty.fields().map(|(f, _)| f.offset).collect()
}

fn returned_use(target: u64, body: &str) -> Result<Function, String> {
    parse(&format!(
        "fn @use_result() -> () {{
         entry:
             call 0:bv32, {target}:bv32, done
         done:
             %p: bv32 = read_reg[0, bv32]
             {body}
             ret
         }}"
    ))
}

#[test]
fn a_load_witness_keeps_its_shape_when_passed_via_an_abi_return() -> Result<(), String> {
    let next = parse(
        "fn @next() -> () {
         entry:
             %p: bv32 = read_reg[0, bv32]
             %addr: bv32 = add %p, 4:bv32
             %next: bv32 = read_mem[bv32, le, align=4] %addr
             write_reg[0, bv32] %next
             ret
         }",
    )?;
    let caller = returned_use(
        8192,
        "%addr: bv32 = add %p, 20:bv32\n %byte: bv8 = read_mem[bv8, le, align=1] %addr",
    )?;
    let r = analyze(
        &BTreeMap::from([(at(4096), caller), (at(8192), next)]),
        &AAPCS,
    )?;
    let arg = input(&r, 4096, 0);
    let recv = r.calls[&(at(4096), BlockId(0))].signature.outputs[&RegId(0)];
    assert_eq!(offsets(arg), [4]);
    assert_eq!(offsets(&r.types[recv.0]), [20]);
    assert!(
        arg.fields().flat_map(|(_, targets)| targets)
            .all(|n| offsets(&r.types[n.0]) == [20])
    );
    assert!(
        input(&r, 8192, 0)
            .fields().flat_map(|(_, targets)| targets)
            .all(|n| r.types[n.0].fields().next().is_none())
    );
    Ok(())
}

#[test]
fn a_large_repeated_callee_has_one_ssa_body_and_independent_affine_returns() -> Result<(), String> {
    let mut body = String::new();
    for i in 0..250 {
        // These are affine SSA values reachable from the input, but no interface
        // path or field demand reaches them.
        writeln!(body, "%dead{i}: bv32 = add %p, {}:bv32", i + 100).map_err(|e| e.to_string())?;
    }
    let callee = parse(&format!(
        "fn @interior() -> () {{
         entry:
             %p: bv32 = read_reg[0, bv32]
             {body}
             %q: bv32 = add %p, 4:bv32
             write_reg[0, bv32] %q
             ret
         }}"
    ))?;
    let caller = parse(
        "fn @repeat() -> () {
         entry:
             %other: bv32 = read_reg[1, bv32]
             call 0:bv32, 8192:bv32, repeat
         repeat:
             %p: bv32 = read_reg[0, bv32]
             %addr: bv32 = add %p, 8:bv32
             %byte: bv8 = read_mem[bv8, le, align=1] %addr
             write_reg[0, bv32] %other
             call 0:bv32, 8192:bv32, done
         done:
             %n: bv32 = read_reg[0, bv32]
             %bits: bv32 = xor %n, 1:bv32
             ret
         }",
    )?;
    let fs = BTreeMap::from([(at(4096), caller), (at(8192), callee)]);
    let r = analyze_bounded(&fs, &AAPCS, 650)?;
    assert_eq!(r.values.len(), 258);
    assert_eq!(r.frames.len(), 2);
    assert_eq!(r.signatures.len(), 2);
    assert_eq!(offsets(input(&r, 4096, 0)), [12]);
    assert!(input(&r, 4096, 1).fields().next().is_none());
    assert!(input(&r, 8192, 0).fields().next().is_none());
    let first = r.calls[&(at(4096), BlockId(0))].signature.outputs[&RegId(0)];
    let second = r.calls[&(at(4096), BlockId(1))].signature.outputs[&RegId(0)];
    assert_eq!(offsets(&r.types[first.0]), [8]);
    assert!(r.types[second.0].tags.contains(&Tag::Integer));
    assert!(r.types[second.0].fields().next().is_none());
    assert!(analyze_bounded(&fs, &AAPCS, r.constraints.count - 1).is_err());
    Ok(())
}

#[test]
fn deep_diamond_keeps_nested_witnesses_without_replaying_call_paths() -> Result<(), String> {
    let levels: u64 = 20;
    let leaf = 8192;
    let mut fs = BTreeMap::from([(
        at(leaf),
        parse(
            "fn @leaf() -> () {
             entry:
                 %p: bv32 = read_reg[0, bv32]
                 %outer: bv32 = add %p, 8:bv32
                 %next: bv32 = read_mem[bv32, le, align=4] %outer
                 %inner: bv32 = add %next, 12:bv32
                 %value: bv8 = read_mem[bv8, le, align=1] %inner
                 ret
             }",
        )?,
    )]);
    let address = |level: u64, branch: u64| 4096 + 8 * level + 4 * branch;
    for level in 0..levels {
        for branch in 0..2 {
            let downstream = |branch| {
                if level + 1 == levels {
                    leaf
                } else {
                    address(level + 1, branch)
                }
            };
            let (left, right) = (downstream(0), downstream(1));
            fs.insert(
                at(address(level, branch)),
                parse(&format!(
                    "fn @diamond(%branch: bv1) -> () {{
                 entry:
                     br_if %branch, left, right
                 left:
                     call 0:bv32, {left}:bv32, done
                 right:
                     call 0:bv32, {right}:bv32, done
                 done:
                     ret
                 }}"
                ))?,
            );
        }
    }
    let r = analyze_bounded(&fs, &AAPCS, 900)?;
    assert_eq!(r.calls.len(), (levels * 4) as usize);
    assert_eq!(r.values.len(), (levels * 2 + 5) as usize);
    for pc in [address(0, 0), address(0, 1), leaf] {
        let ty = input(&r, pc, 0);
        assert_eq!(offsets(ty), [8]);
        assert!(
            ty.fields().flat_map(|(_, targets)| targets)
                .all(|n| offsets(&r.types[n.0]) == [12])
        );
    }
    for root in [address(0, 0), address(0, 1)] {
        let signature = &r.signatures[&at(root)];
        assert_eq!(signature.params.len(), 1);
        assert!(r.types[signature.params[0].0].tags.contains(&Tag::Boolean));
    }
    Ok(())
}

#[test]
fn mutual_recursion_shares_its_region_but_not_its_external_instantiations() -> Result<(), String> {
    let recurse = |target| {
        parse(&format!(
            "fn @recur(%choose: bv1) -> () {{
         entry:
             %arg: bv32 = read_reg[0, bv32]
             br_if %choose, base, again
         again:
             call 0:bv32, {target}:bv32, done
         base:
             write_reg[0, bv32] %arg
             jump done
         done:
             ret
         }}"
        ))
    };
    let ptr = returned_use(8192, "%byte: bv8 = read_mem[bv8, le, align=1] %p")?;
    let int = returned_use(12288, "%mask: bv32 = xor %p, 1:bv32")?;
    let r = analyze_bounded(
        &BTreeMap::from([
            (at(4096), ptr),
            (at(8192), recurse(12288)?),
            (at(12288), recurse(8192)?),
            (at(16384), int),
        ]),
        &AAPCS,
        100,
    )?;
    assert_eq!(r.calls.len(), 4);
    assert_eq!(r.calls[&(at(8192), BlockId(1))].target, Some(at(12288)));
    assert_eq!(r.calls[&(at(12288), BlockId(1))].target, Some(at(8192)));
    assert_eq!(offsets(input(&r, 4096, 0)), [0]);
    assert!(input(&r, 16384, 0).tags.contains(&Tag::Integer));
    assert!(!input(&r, 16384, 0).tags.contains(&Tag::Pointer));
    for pc in [8192, 12288] {
        let ty = input(&r, pc, 0);
        assert!(!ty.tags.contains(&Tag::Pointer));
        assert!(!ty.tags.contains(&Tag::Integer));
        assert_eq!(r.signatures[&at(pc)].outputs.len(), 1);
    }
    Ok(())
}

#[test]
fn unchanged_register_argument_keeps_field_variance_across_call() -> Result<(), String> {
    let caller = parse(
        "fn @caller() -> bv8 {
        entry:
            %0: bv32 = read_reg[0, bv32]
            %1: bv32 = add %0, 4:bv32
            %2: bv8 = read_mem[bv8, le, align=1] %1
            call 0:bv32, 8192:bv32, done
        done:
            ret %2
    }",
    )?;
    let callee = parse(
        "fn @callee() -> bv32 {
        entry:
            %0: bv32 = read_reg[0, bv32]
            %1: bv32 = add %0, 4:bv32
            %2: bv8 = read_mem[bv8, le, align=1] %1
            %3: bv32 = sext[bv32] %2
            ret %3
    }",
    )?;
    let a = analyze(
        &BTreeMap::from([(at(4096), caller), (at(8192), callee)]),
        &AAPCS,
    )?;
    let byte = a.values[&(at(4096), ir_core::ast::ValueId(2))];
    assert!(
        a.types[byte.0].tags.contains(&Tag::Signed),
        "caller lost the callee's signed field evidence"
    );
    Ok(())
}
