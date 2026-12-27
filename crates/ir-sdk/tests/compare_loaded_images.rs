//! Equality of independently checked properties is not binary equivalence.
use ir_sdk::{
    ByteLen, Elf64, GuestSpan, Pe64, Program, StackLayout, X86Reg,
    check::CheckKind,
    compare::{CompareBlocker, CompareSide, CompareVerdict, compare_properties},
};
#[path = "eval_support/elf.rs"]
#[allow(
    dead_code,
    reason = "relocated tests only use a subset of ELF fixture helpers"
)]
mod eval_elf;

#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(
    dead_code,
    reason = "relocated tests only need the baked PE fixture and builder"
)]
mod pe_fixture;
type Test = Result<(), Box<dyn std::error::Error>>;
#[test]
fn compare_binary_requires_closed_machine_control() -> Test {
    let p = Program::<Elf64>::from_elf_bytes(eval_elf::image())?;
    let f = p.function_by_name("masked_result")?;
    assert_eq!(f.compare(f).run()?.verdict().exit_code(), 0);
    let pe = Program::<Pe64>::from_pe_bytes(pe_fixture::fixture(false))?;
    let f = pe.function_by_name("entry_probe")?;
    assert!(matches!(
        f.compare(f).run()?.verdict(),
        CompareVerdict::Inconclusive(CompareBlocker::OpenControl(_))
    ));
    Ok(())
}
#[test]
fn compare_preserves_hex_symbol_identity_and_unchanged_abi_result() -> Test {
    let mut image = eval_elf::image();
    let at = image
        .windows(14)
        .position(|w| w == b"masked_result\0")
        .expect("symbol");
    image[at..at + 9].copy_from_slice(b"0x401000\0");
    let p = Program::<Elf64>::from_elf_bytes(image)?;
    let l = p.function_by_name("0x401000")?;
    let r = p.function(0x401350)?;
    assert_eq!(l.address(), r.address());
    assert_eq!(l.compare(r).run()?.verdict().exit_code(), 0);
    let a = l
        .check()
        .ordinary_ram()
        .synthesize()
        .require_reachable()
        .assert("return", "rax<=31")
        .run_one()?;
    let b = r
        .check()
        .ordinary_ram()
        .synthesize()
        .require_reachable()
        .assert("return", "rax<=31")
        .run_one()?;
    let comparison = compare_properties(CheckKind::Assert, Some(&a.summary()), Some(&b.summary()));
    assert_eq!(comparison.verdict.as_str(), "Agreement");
    let l = p.function_by_name("consume")?;
    let r = p.function(0x401140)?;
    let q = || l.compare(r);
    for req in [
        q(),
        q().register(X86Reg::RAX),
        q().register(X86Reg::RBX)
            .register(X86Reg::XMM0)
            .register(X86Reg::CF),
        q().private_stack(X86Reg::RSP, StackLayout::new(64, 8, 0)),
    ] {
        assert_eq!(req.run()?.verdict().exit_code(), 0);
    }
    assert!(
        matches!(q().private_stack(X86Reg::RSP,StackLayout::new(1<<47,8,0)).run()?.verdict(),CompareVerdict::Inconclusive(CompareBlocker::Unknown{kind,..}) if kind=="contract")
    );
    Ok(())
}
#[test]
fn compare_property_queries_report_the_independent_check_memory_host() -> Test {
    let mut image = eval_elf::image();
    // Left reads a noncanonical address, right stores into a loader-immutable byte.
    // The independent check host admits both and observes the subsequent result.
    let left = [
        0x48, 0xb8, 0, 0, 0, 0, 0, 0x80, 0, 0, 0x0f, 0xb6, 0x00, 0xb8, 7, 0, 0, 0, 0xc3,
    ];
    let right = [0xc6, 0x05, 0x19, 0x0c, 0, 0, 1, 0xb8, 7, 0, 0, 0, 0xc3];
    image[0x1380..0x1386].copy_from_slice(&[0xb8, 7, 0, 0, 0, 0xc3]);
    image[0x13c0..0x13c0 + left.len()].copy_from_slice(&left);
    image[0x13e0..0x13e0 + right.len()].copy_from_slice(&right);
    let image = Program::<Elf64>::from_elf_bytes(image)?;
    for (kind, rhs) in [
        (CheckKind::Assert, 0x401380),
        (CheckKind::Bounds, 0x401380),
        (CheckKind::Reach, 0x4013e0),
    ] {
        let check = |at| {
            let q = image.function(at)?.check().ordinary_ram();
            match kind {
                CheckKind::Assert => q.assert("return", "rax==7"),
                CheckKind::Bounds => q.bounds("return", "rax"),
                CheckKind::Reach => q.reach("bb0"),
                CheckKind::DependsOn | CheckKind::Sink => unreachable!("not property comparisons"),
            }
            .run_one()
        };
        let a = check(0x4013c0)?;
        let b = check(rhs)?;
        let comparison = compare_properties(kind, Some(&a.summary()), Some(&b.summary()));
        assert_eq!(comparison.verdict.as_str(), "Agreement");
        if matches!(kind, CheckKind::Reach) {
            assert_eq!(b.into_record()["site_reachability"], "witnessed");
            assert!(
                a.into_record()["witness"]["memory"]
                    .get("140737488355328")
                    .is_some()
            );
        }
    }
    Ok(())
}
#[test]
fn compare_elf_uses_the_loader_for_dynamic_and_folded_reads() -> Test {
    let mut image = eval_elf::image();
    let shared = [
        0x48, 0x81, 0xff, 0, 0x20, 0x40, 0, 0x75, 1, 0xc3, 0x31, 0xc0, 0xc3,
    ];
    // Both return zero unless RDI == 0x402000. Read through RDI vs RIP-relative.
    let dynamic = [&[0x0f, 0xb6, 0x07][..], &shared].concat();
    let folded = [&[0x0f, 0xb6, 0x05, 0x59, 0x0c, 0, 0][..], &shared].concat();
    image[0x1380..0x1380 + dynamic.len()].copy_from_slice(&dynamic);
    image[0x13a0..0x13a0 + folded.len()].copy_from_slice(&folded);
    // The invalid read precedes a different result, not a modeled RAM fault.
    let invalid = [
        0x48, 0xb8, 0, 0, 0, 0, 0, 0x80, 0, 0, 0x0f, 0xb6, 0x00, 0xc3,
    ];
    image[0x13c0..0x13c0 + invalid.len()].copy_from_slice(&invalid);
    let p = Program::<Elf64>::from_elf_bytes(image)?;
    let folded = p.function(0x4013a0)?;
    let dynamic = p.function(0x401380)?;
    let q = || dynamic.compare(folded).canonical_inputs();
    for req in [
        q(),
        q().table(CompareSide::Left, GuestSpan::new(0x402000, ByteLen(1))),
    ] {
        assert_eq!(req.run()?.verdict().exit_code(), 0);
    }
    let invalid = p.function(0x4013c0)?;
    let verdict = invalid.compare(folded).run()?.into_verdict();
    let CompareVerdict::Divergent(d) = verdict else {
        panic!("expected GP {verdict:?}")
    };
    assert!(matches!(
        d.replay().ok_or("trap replay")?.left.exit,
        ir_sat::equiv::RamExit::Trap(ir_core::ast::TrapReason::Arch(2))
    ));
    assert!(
        matches!(invalid.compare(folded).canonical_inputs().run()?.verdict(),CompareVerdict::Inconclusive(CompareBlocker::Unknown{kind,..}) if kind=="contract")
    );
    Ok(())
}
