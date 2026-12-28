use ir_protocol::{AddrSpan, CodeSpanKind, Mapping, MappingPermissions, SharingEvidence};
use ir_sdk::{Elf64, FrozenCode, FrozenSpan, Gba, N64, Result};

fn text() -> FrozenSpan { FrozenSpan::text(0x1000, 0, [0x90, 0xc3]) }
fn data() -> FrozenSpan { FrozenSpan::rodata(0x2000, [1, 2, 3]) }

fn backed(mut span: FrozenSpan, offset: u64) -> FrozenSpan {
    span.mapping = Some(Mapping {
        span: AddrSpan { start: span.start, len: span.bytes.len() as u64 },
        permissions: span.permissions,
        backing_incarnation_id: 77,
        backing_offset: offset,
        sharing_evidence: SharingEvidence::PrivateFile { backing_id: 56 },
    });
    span
}

#[test]
fn all_regions_are_bound_but_only_executable_windows_can_be_lifted() -> Result<()> {
    let second = FrozenSpan::text(0x3000, 0, [0x31, 0xc0, 0xc3]);
    let code = FrozenCode::<Elf64>::from_spans(vec![backed(text(), 0), backed(data(), 2), second.clone()])?;
    assert_eq!(code.spans()[1].mapping, backed(data(), 2).mapping);
    assert_eq!(&*code.spans()[1].bytes, &[1, 2, 3]);
    assert_eq!(code.bytes(), &[0x90, 0xc3]);
    assert!(code.origin().is_detached());
    assert!(code.origin().capture().is_none());
    assert!(code.snapshot().readonly_spans().is_empty(), "data must not become an immutable proof premise");
    assert!(code.function(0x2000).is_err());
    assert!(code.function(0x2fff).is_err());
    let selected = code.function(0x3000)?;
    assert_eq!(selected.snapshot().bytes(), &[0x31, 0xc0, 0xc3]);
    assert_eq!(selected.disasm()?.instructions[0].bytes_hex, "31c0");
    assert_eq!(selected.lift()?.key(), selected.snapshot().key());
    assert_ne!(selected.snapshot().key(), code.snapshot().key());
    let changed = FrozenCode::<Elf64>::from_spans(vec![text(), FrozenSpan::rodata(0x2000, [1, 2, 4]), second])?;
    assert_ne!(changed.key(), code.key());
    assert_eq!(changed.snapshot().key(), code.snapshot().key());
    let legacy = FrozenCode::<Elf64>::from_bytes(0x1000, [0x90, 0xc3])?;
    assert_eq!(legacy.key(), code.snapshot().key());
    assert_eq!(legacy.spans()[0].kind, CodeSpanKind::Executable { context: 0 });
    Ok(())
}

#[test]
fn rejects_empty_overlapping_noncanonical_inconsistent_and_writable_data() {
    for spans in [
        vec![], vec![data()], vec![FrozenSpan::text(0x1000, 0, [])],
        vec![text(), FrozenSpan::rodata(0x1001, [1])], vec![data(), text()],
        vec![text(), FrozenSpan::rodata(0x2000, [])],
        vec![FrozenSpan::text(0x8000_0000_0000, 0, [0xc3])],
        vec![FrozenSpan::text(0x1000, 1, [0xc3])],
        vec![text(), FrozenSpan::rodata(0x7fff_ffff_ffff, [1, 2])],
        vec![text(), FrozenSpan::rodata(u64::MAX, [1])],
        vec![FrozenSpan { permissions: MappingPermissions::RW, ..text() }],
        vec![text(), FrozenSpan { permissions: MappingPermissions::RW, ..data() }],
        vec![text(), FrozenSpan { permissions: MappingPermissions::RX, ..data() }],
        vec![backed(text(), 1), backed(data(), 2)],
        vec![backed(text(), u64::MAX)],
        vec![FrozenSpan { start: 0x1010, ..backed(text(), 0) }],
    ] {
        assert!(FrozenCode::<Elf64>::from_spans(spans).is_err());
    }
}

#[test]
fn hardware_mirrors_and_noncanonical_o32_ranges_are_not_independent_storage() {
    let kseg0 = FrozenSpan::text(0xffff_ffff_8000_1000, 0, [0; 8]);
    assert!(FrozenCode::<N64>::from_spans(vec![kseg0.clone(), FrozenSpan::rodata(0xffff_ffff_a000_1004, [7; 8])]).is_err());
    assert!(FrozenCode::<N64>::from_spans(vec![kseg0, FrozenSpan::rodata(0xffff_ffff_a000_1008, [7; 8])]).is_ok());
    assert!(FrozenCode::<N64>::from_spans(vec![FrozenSpan::text(0x8000_1000, 0, [0; 4])]).is_err());
    assert!(FrozenCode::<Gba>::from_spans(vec![FrozenSpan::text(0x0300_0010, 1, [0x70, 0x47]), FrozenSpan::rodata(0x0300_8011, [0])]).is_err());
    assert!(FrozenCode::<Gba>::from_spans(vec![FrozenSpan::text(0x0200_0001, 1, [0; 2])]).is_err());
    assert!(FrozenCode::<Gba>::from_spans(vec![FrozenSpan::text(0x0300_7ffe, 1, [0; 4])]).is_err());
}
