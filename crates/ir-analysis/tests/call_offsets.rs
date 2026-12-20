use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use arch_common::registers::x86::LONG;
use arch_common::abi::SYSV;
use ir_analysis::{AccessKind, Analysis, Field, Inferred, Tag, analyze};
use ir_core::{
    ast::{BlockId, Function, RegId, Width},
    provenance::Address,
    text::parse,
};
use std::collections::BTreeMap;

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn input(r: &Analysis, pc: u64, register: u16) -> &Inferred {
    &r.types[r.signatures[&at(pc)].inputs[&RegId(register)].0]
}

fn offsets(ty: &Inferred) -> Vec<i64> {
    ty.fields().map(|(field, _)| field.offset).collect()
}

fn forward(target: u32, delta: i32) -> Result<Function, String> {
    parse(&format!(
        "fn @forward() -> () {{
        entry:
            %base: bv32 = read_reg[0, bv32]
            %arg: bv32 = add %base, {:#x}:bv32
            write_reg[0, bv32] %arg
            call 0:bv32, {target}:bv32, done
        done:
            ret
        }}",
        delta as u32
    ))
}

fn load() -> Result<Function, String> {
    parse(
        "fn @load() -> () {
        entry:
            %arg: bv32 = read_reg[0, bv32]
            %addr: bv32 = add %arg, 8:bv32
            %value: bv16 = read_mem[bv16, le, align=2] %addr
            ret
        }",
    )
}

#[test]
fn rebases_a_field_without_equating_the_argument_and_its_base() -> Result<(), String> {
    let fs = BTreeMap::from([(at(4096), forward(8192, 4)?), (at(8192), load()?)]);
    let result = analyze(&fs, &AAPCS)?;
    let base = input(&result, 4096, 0);
    let argument = result.calls[&(at(4096), BlockId(0))].signature.inputs[&RegId(0)];
    let argument = &result.types[argument.0];
    let original = Field {
        offset: 8,
        width: Width::B16,
        access: AccessKind::Load,
        big_endian: false,
    };
    let shifted = Field {
        offset: 12,
        ..original
    };
    assert!(base.tags.contains(&Tag::Pointer));
    assert_eq!(offsets(base), [12]);
    assert_eq!(offsets(argument), [8]);
    assert_eq!(base[&shifted], argument[&original]);
    assert_eq!(offsets(input(&result, 8192, 0)), [8]);
    Ok(())
}

#[test]
fn composes_call_offsets_at_the_address_arithmetic_width() -> Result<(), String> {
    let fs = BTreeMap::from([(at(4096), forward(8192, i32::MAX)?), (at(8192), load()?)]);
    let result = analyze(&fs, &AAPCS)?;
    assert_eq!(offsets(input(&result, 4096, 0)), [i64::from(i32::MIN) + 7]);
    Ok(())
}

#[test]
fn composes_nested_call_offsets_without_mixing_caller_instances() -> Result<(), String> {
    let store = parse(
        "fn @store() -> () {
        entry:
            %arg: bv32 = read_reg[0, bv32]
            %addr: bv32 = add %arg, 8:bv32
            write_mem[bv8, le, align=1] %addr, 42:bv8
            ret
        }",
    )?;
    let fs = BTreeMap::from([
        (at(4096), forward(8192, 20)?),
        (at(8192), forward(12288, -12)?),
        (at(12288), store),
        (at(16384), forward(8192, -8)?),
    ]);
    let result = analyze(&fs, &AAPCS)?;
    for (pc, offset) in [(4096, 16), (8192, -4), (12288, 8), (16384, -12)] {
        let ty = input(&result, pc, 0);
        assert!(ty.tags.contains(&Tag::Pointer));
        let expected = Field {
            offset,
            width: Width::B8,
            access: AccessKind::Store,
            big_endian: false,
        };
        assert_eq!(ty.fields().map(|(&field, _)| field).collect::<Vec<_>>(), [expected]);
    }
    Ok(())
}

#[test]
fn returned_affine_addresses_remain_polymorphic_at_independent_calls() -> Result<(), String> {
    let caller = parse(
        "fn @caller(%left: bv32, %right: bv32) -> () {
        entry:
            %first: bv32 = add %left, 4:bv32
            write_reg[0, bv32] %first
            call 0:bv32, 8192:bv32, next
        next:
            %a: bv32 = read_reg[0, bv32]
            %b: bv32 = add %a, 8:bv32
            %data: bv16 = read_mem[bv16, le, align=2] %b
            %second: bv32 = add %right, 16:bv32
            write_reg[0, bv32] %second
            call 0:bv32, 8192:bv32, done
        done:
            %c: bv32 = read_reg[0, bv32]
            write_mem[bv8, le, align=1] %c, 42:bv8
            ret
        }",
    )?;
    let interior = parse(
        "fn @interior() -> () {
        entry:
            %in: bv32 = read_reg[0, bv32]
            %out: bv32 = add %in, 4:bv32
            write_reg[0, bv32] %out
            ret
        }",
    )?;
    let a = analyze(
        &BTreeMap::from([(at(4096), caller), (at(8192), interior)]),
        &AAPCS,
    )?;
    let [left, right] = a.signatures[&at(4096)].params.as_slice() else {
        panic!("expected two independent caller bases");
    };
    for (node, field) in [
        (
            *left,
            Field {
                offset: 16,
                access: AccessKind::Load,
                width: Width::B16,
                big_endian: false,
            },
        ),
        (
            *right,
            Field {
                offset: 20,
                access: AccessKind::Store,
                width: Width::B8,
                big_endian: false,
            },
        ),
    ] {
        assert_eq!(
            a.types[node.0].fields().map(|(&field, _)| field).collect::<Vec<_>>(),
            [field]
        );
    }
    assert!(input(&a, 8192, 0).fields().next().is_none());
    Ok(())
}

#[test]
fn does_not_translate_across_a_shared_supertype() -> Result<(), String> {
    let caller = parse(
        "fn @caller() -> () {
        entry:
            %a: bv32 = read_reg[0, bv32]
            %b: bv32 = read_reg[1, bv32]
            %first: bv32 = add %a, 4:bv32
            %second: bv32 = add %b, 16:bv32
            write_reg[0, bv32] %first
            call 0:bv32, 8192:bv32, merge
        merge:
            write_reg[0, bv32] %first
            write_reg[1, bv32] %second
            call 0:bv32, 12288:bv32, done
        done:
            ret
        }",
    )?;
    let join = parse(
        "fn @join() -> () {
        entry:
            %a: bv32 = read_reg[0, bv32]
            %b: bv32 = read_reg[1, bv32]
            %test: bv1 = eq %a, 0:bv32
            %value: bv32 = select %test, %a, %b
            write_reg[0, bv32] %value
            ret
        }",
    )?;
    let fs = BTreeMap::from([(at(4096), caller), (at(8192), load()?), (at(12288), join)]);
    let result = analyze(&fs, &AAPCS)?;
    assert_eq!(offsets(input(&result, 4096, 0)), [12]);
    let unrelated = input(&result, 4096, 1);
    assert!(unrelated.fields().next().is_none());
    assert!(!unrelated.tags.contains(&Tag::Pointer));
    Ok(())
}

#[test]
fn bounds_recursive_displacement_but_keeps_the_first_shift() -> Result<(), String> {
    let walk = parse(
        "fn @walk() -> () {
        entry:
            %base: bv32 = read_reg[0, bv32]
            %addr: bv32 = add %base, 8:bv32
            %value: bv8 = read_mem[bv8, le, align=1] %addr
            %stop: bv1 = eq %value, 0:bv8
            br_if %stop, done, again
        again:
            %arg: bv32 = add %base, 4:bv32
            write_reg[0, bv32] %arg
            call 0:bv32, 8192:bv32, done
        done:
            ret
        }",
    )?;
    let fs = BTreeMap::from([(at(4096), forward(8192, 20)?), (at(8192), walk)]);
    let result = analyze(&fs, &AAPCS)?;
    assert_eq!(offsets(input(&result, 8192, 0)), [8, 12]);
    assert_eq!(offsets(input(&result, 4096, 0)), [28, 32]);
    Ok(())
}

#[test]
fn exact_call_origins_respect_modular_cancellation_and_alignment_masks() -> Result<(), String> {
    for (ops, expect) in [
        (
            "%q: bv32 = add %p, 4:bv32\n %arg: bv32 = sub %q, 4:bv32",
            vec![8],
        ),
        (
            "%q: bv32 = and %p, 4294967280:bv32\n %r: bv32 = add %q, 4:bv32\n %arg: bv32 = and %r, 4294967280:bv32",
            vec![],
        ),
    ] {
        let caller = parse(&format!(
            "fn @caller() -> () {{\n entry:\n %p: bv32 = read_reg[0, bv32]\n {ops}\n write_reg[0, bv32] %arg\n call 0:bv32, 8192:bv32, done\n done:\n ret\n}}"
        ))?;
        let a = analyze(
            &BTreeMap::from([(at(4096), caller), (at(8192), load()?)]),
            &AAPCS,
        )?;
        assert_eq!(offsets(input(&a, 4096, 0)), expect);
    }
    Ok(())
}

#[test]
fn wide_identity_rotations_preserve_type_evidence() -> Result<(), String> {
    // 2^72 is divisible by 128, but 2^72 is *not* divisible by 129. Looking only at
    // low_u64 would misclassify the second rotation.
    for (width, identity) in [(128, true), (129, false)] {
        let f = parse(&format!(
            "fn @rotate(%p: bv8) -> bv{width} {{\n entry:\n %v: bv{width} = sext[bv{width}] %p\n %r: bv{width} = ror %v, 0x1000000000000000000:bv{width}\n ret %r\n}}"
        ))?;
        let a = analyze(&BTreeMap::from([(at(4096), f)]), &AAPCS)?;
        let ret = a.signatures[&at(4096)].returns[0];
        assert_eq!(a.types[ret.0].tags.contains(&Tag::Signed), identity);
    }
    Ok(())
}

#[test]
fn projects_latch_and_header_fields_independently_of_block_order() -> Result<(), String> {
    for delta in [0, 4] {
        for latch_first in [false, true] {
            let header = "header(%3: bv32):
                br_if %1, latch, done";
            let latch = format!(
                "latch:
                %2: bv32 = add %3, {delta}:bv32
                %5: bv32 = read_mem[bv32, le, align=1] %2
                write_reg[0, bv32] %2
                call 0:bv32, 8192:bv32, header(%2)"
            );
            let [first, second] = if latch_first {
                [latch.as_str(), header]
            } else {
                [header, latch.as_str()]
            };
            let f = parse(&format!(
                "fn @walk(%0: bv32, %1: bv1) -> () {{
                 entry:
                    jump header(%0)
                 {first}
                 {second}
                 done:
                    %4: bv8 = read_mem[bv8, le, align=1] %3
                    ret
                 }}"
            ))?;
            let a = analyze(
                &BTreeMap::from([(at(4096), f), (at(8192), load()?)]),
                &AAPCS,
            )?;
            let header = a.values[&(at(4096), ir_core::ast::ValueId(3))];
            assert!(a.types[header.0].field(&Field {
                offset: 8 + delta,
                width: Width::B16,
                access: AccessKind::Load,
                big_endian: false,
            }).is_some());
            if delta != 0 {
                assert!(a.types[header.0].field(&Field {
                    offset: 8 + 2 * delta,
                    width: Width::B16,
                    access: AccessKind::Load,
                    big_endian: false,
                }).is_none());
            }
        }
    }
    Ok(())
}

#[test]
fn rebases_sysv_stack_pointer_on_the_call_resume_edge() -> Result<(), String> {
    let entry = Address {
        context: LONG,
        pc: 0x1000,
    };
    let caller = parse(
        "fn @call(%callee_sp: bv64) -> () {
        entry:
            write_reg[4, bv64] %callee_sp
            call 0:bv32, 0x2000:bv64, resume
        resume:
            %caller_sp: bv64 = read_reg[4, bv64]
            %slot: bv8 = read_mem[bv8, le, align=1] %caller_sp
            ret
        }",
    )?;
    let analysis = analyze(&BTreeMap::from([(entry, caller)]), &SYSV)?;
    let callee_sp = analysis.signatures[&entry].params[0];
    use ir_analysis::solve::{FieldView, solve_view};
    assert!(offsets(&analysis.types[callee_sp.0]).is_empty());
    assert!(offsets(&solve_view(&analysis.constraints, FieldView::Observed)?[callee_sp.0]).is_empty());
    assert_eq!(offsets(&solve_view(&analysis.constraints, FieldView::RelatedCandidate)?[callee_sp.0]), [8]);
    Ok(())
}

#[test]
fn sysv_abi_stack_shape_does_not_create_exact_pointer_provenance() -> Result<(), String> {
    let caller = Address { context: LONG, pc: 0x1000 };
    let callee = Address { context: LONG, pc: 0x2000 };
    let body = parse("fn @call() -> () {
        entry:
            %base: bv64 = read_mem[bv64, le, align=8] 0x4000:bv64
            write_reg[4, bv64] %base
            call 0:bv32, 0x2000:bv64, resume
        resume:
            %sp: bv64 = read_reg[4, bv64]
            %field: bv8 = read_mem[bv8, le, align=1] %sp
            ret
    }")?;
    for (callee_body, expected_shape, grounded) in [
        (None, &[][..], false),
        (Some("fn @advances_sp() -> () { entry: %s: bv64 = read_reg[4, bv64]\n %n: bv64 = add %s, 8:bv64\n write_reg[4, bv64] %n\n ret }"), &[8][..], false),
        (Some("fn @keeps_sp() -> () { entry: ret }"), &[0][..], true),
        (Some("fn @clobbers_sp() -> () { entry: write_reg[4, bv64] 0:bv64\n ret }"), &[][..], false),
    ] {
        let mut functions = BTreeMap::from([(caller, body.clone())]);
        if let Some(text) = callee_body { functions.insert(callee, parse(text)?); }
        let analysis = analyze(&functions, &SYSV)?;
        let pointer = body.blocks[0].insts[0].results[0].id;
        assert_eq!(offsets(&analysis.types[analysis.values[&(caller, pointer)].0]), expected_shape);
        let effects = ir_analysis::effects::summarize(&functions, &analysis, &SYSV)?;
        let globals = ir_analysis::globals::aggregate(&analysis, &functions, &effects);
        let cell = ir_analysis::globals::CellKey { address: 0x4000, width: Width::B64 };
        assert_eq!(globals.pointer_cells.get(&cell).is_some_and(|p| p.fields.contains_key(&(0, Width::B8))), grounded);
    }
    Ok(())
}
