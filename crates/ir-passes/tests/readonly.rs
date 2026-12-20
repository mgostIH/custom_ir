use ir_core::{ast::*, text::parse};
use ir_eval::{
    Executable, Exit,
    memory::Ram,
    trace::{Record, Recorder},
};
use ir_passes::{canonical_body, fold_readonly_memory};

fn replay(f: &Function, bytes: &[u8]) -> Result<(Exit, Vec<Record>), String> {
    let mut ram = Ram {
        bytes: bytes.to_vec(),
        ..Ram::default()
    };
    let mut records = Vec::new();
    let mut host = Recorder::new(&mut ram, |request, result| {
        records.push(Record::capture(request, result));
        Ok(())
    });
    let exit = Executable::new(f)?.start(&[])?.run(&mut host, 100)?;
    Ok((exit, records))
}

#[test]
fn nested_literals_fold_but_reads_and_writes_still_replay_in_order() -> Result<(), String> {
    let l0 = parse(
        "fn @table() -> bv16 {
        entry:
            %p: bv32 = read_mem[bv32, le, align=4] 0:bv32
            %q: bv32 = add %p, 2:bv32
            %v: bv16 = read_mem[bv16, be, align=1] %q
            write_mem[bv16, le, align=2] 8:bv32, %v
            ret %v
        }",
    )?;
    let l1 = canonical_body(&l0, &ir_passes::CANONICAL)?;
    let image = [4, 0, 0, 0, 0, 0, 0x9a, 0xbc, 0, 0];
    let specialized = fold_readonly_memory(&l1, &[(6, &image[6..8]), (0, &image[..4])])?;
    assert!(matches!(&l1.blocks[0].term, Term::Return(v) if matches!(v[0], Operand::Value(_))));
    assert_eq!(
        specialized.blocks[0].term,
        Term::Return(vec![Operand::Imm(Bits::from_u64(Width::B16, 0x9abc))])
    );
    let reference = replay(&l0, &image)?;
    assert_eq!(reference.1.len(), 3);
    assert_eq!(reference, replay(&specialized, &image)?);
    // Knowing a result never hides the original failing access.
    assert!(replay(&specialized, &image[..6]).is_err());
    Ok(())
}

#[test]
fn only_whole_aligned_accesses_within_one_nonwrapping_slice_fold() -> Result<(), String> {
    let f = parse(
        "fn @limits(%addr: bv64) -> (bv8, bv16, bv16, bv16, bv8) {
        entry:
            %top: bv8 = read_mem[bv8, le, align=1] 0xffffffffffffffff:bv64
            %split: bv16 = read_mem[bv16, le, align=1] 4:bv64
            %bus: bv16 = read_mem[bv16, le, align=1] 1:bv64
            %ir: bv16 = read_mem[bv16, le, align=4] 2:bv64
            %dynamic: bv8 = read_mem[bv8, le, align=1] %addr
            ret %top, %split, %bus, %ir, %dynamic
        }",
    )?;
    let image = [1, 2, 3, 4, 5, 6];
    let view = fold_readonly_memory(
        &f,
        &[
            (5, &image[5..]),
            (3, &[]),
            (u64::MAX, &[0xab]),
            (0, &image[..5]),
        ],
    )?;
    let Term::Return(values) = &view.blocks[0].term else {
        panic!("expected return")
    };
    assert_eq!(values[0], Operand::Imm(Bits::from_u64(Width::B8, 0xab)));
    assert!(values[1..].iter().all(|v| matches!(v, Operand::Value(_))));
    assert!(fold_readonly_memory(&f, &[(1, &image), (6, &[7])]).is_err());
    assert!(fold_readonly_memory(&f, &[(u64::MAX, &image)]).is_err());
    Ok(())
}

#[test]
fn wide_reads_decode_all_bytes_in_the_declared_order() -> Result<(), String> {
    let f = parse(
        "fn @wide() -> (bv136, bv136) {
        entry:
            %le: bv136 = read_mem[bv136, le, align=1] 0:bv64
            %be: bv136 = read_mem[bv136, be, align=1] 0:bv64
            ret %le, %be
        }",
    )?;
    let data: [u8; 17] = std::array::from_fn(|i| i as u8 + 1);
    let view = fold_readonly_memory(&f, &[(0, &data)])?;
    let Term::Return(values) = &view.blocks[0].term else {
        panic!("expected return")
    };
    let [Operand::Imm(le), Operand::Imm(be)] = values.as_slice() else {
        panic!("expected two folded literals")
    };
    assert_eq!(le.to_le_bytes(), data);
    assert!(be.to_le_bytes().iter().eq(data.iter().rev()));
    assert_eq!(replay(&view, &data)?, replay(&f, &data)?);
    Ok(())
}
