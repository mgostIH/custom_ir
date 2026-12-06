//! Owned, independently compiled O32 callbacks; no cross-compiler runs in this test.
use arch_common::{Lifter, Window};
use arch_mips::{MIPS, O32, Vr4300};
use ir_analysis::{discover::{Limits, discover}, frame};
use ir_core::{ast::{Op, Operand, Term, Width}, provenance::Address};
use object::{Object, ObjectSection, ObjectSymbol};

#[test]
fn o32_sign_extended_callback_with_unoptimized_pointer_spill() -> Result<(), Box<dyn std::error::Error>> {
    let mut dispatch_bodies = Vec::new();
    for (spilled, contents) in [
        (true, include_bytes!("../../ir-analysis/tests/fixtures/two-build/o32-O0.elf").as_slice()),
        (false, include_bytes!("../../ir-analysis/tests/fixtures/two-build/o32-O2.elf").as_slice()),
    ] {
        let elf = object::File::parse(contents)?;
        let text = elf.section_by_name(".text").ok_or("missing executable section")?;
        let code = text.data()?;
        let address = |word: u64| Address { pc: (word as i32 as i64) as u64, context: MIPS };
        let base = address(text.address()).pc;
        let symbol = |name| elf.symbols().find(|symbol| symbol.name() == Ok(name)).expect("ELF symbol");
        let dispatch = symbol("dispatch");
        let root = address(dispatch.address());
        let offset = usize::try_from(root.pc - base)?;
        dispatch_bodies.push(&code[offset..offset+usize::try_from(dispatch.size())?]);
        let setter = address(symbol("set_callback").address());
        let decoded = discover(&[root, setter], &O32, &[], Limits::default(), |at| {
            let Some(bytes) = at.pc.checked_sub(base).and_then(|offset| code.get(offset as usize..)).filter(|bytes| bytes.len() >= 4) else {
                return Ok(None);
            };
            Vr4300.lift(Window { address: at, bytes }).map(Some)
        }, None)?;
        let f = decoded.functions.get(&root).ok_or("missing dispatcher")?;
        let target = f.blocks.iter().find_map(|block| {
            if let Term::Call { target: Operand::Value(id), .. } = &block.term { Some(*id) } else { None }
        }).ok_or("compiler-generated jalr did not lift as a computed call")?;
        assert!(f.blocks.iter().flat_map(|b| &b.insts).any(|i| i.op == Op::SExt(Width::B64) && i.results[0].id == target), "{f}");
        let frame = frame::recover(f, &O32)?;
        // -O0 spills the loaded pointer at entry SP-12 and reloads it before
        // jalr. -O2 loads it directly into t9 (only the return link spills).
        assert_eq!(frame.slots.get(&(-12, Width::B32)).is_some_and(|s| !s.reads.is_empty() && !s.writes.is_empty()), spilled, "{f}");

        let setter = decoded.functions.get(&setter).ok_or("missing callback setter")?;
        let mut narrow = setter.blocks.iter().flat_map(|b| &b.insts).filter(|i| i.op == Op::Trunc(Width::B32));
        assert!(narrow.any(|truncate| setter.blocks.iter().flat_map(|b| &b.insts).any(|i| {
            matches!(i.op, Op::WriteMem(access) if access.width == Width::B32) && i.args[1] == Operand::Value(truncate.results[0].id)
        })), "{setter}");
    }
    assert_ne!(dispatch_bodies[0], dispatch_bodies[1]);
    Ok(())
}
