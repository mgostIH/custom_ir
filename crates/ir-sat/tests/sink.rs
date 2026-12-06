//! Reachability and target values at direct calls to register trampolines.
use std::{borrow::Cow, collections::BTreeMap};

use ir_analysis::view::PreparedFunction;
use ir_core::{
    ast::{Bits, BlockId, RegId, Width},
    provenance::Site,
    text::parse,
};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{Scope, Unknown},
    path::Limits,
    sink::{Report, Selector, Values, Verdict, analyze},
};

fn analyze_call(text: &str) -> Result<Report, String> {
    let function = parse(text)?;
    let readonly = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Owned(function), &readonly, None, false)?;
    let scope = Scope::new(&prepared, Limits::default());
    let trampolines = BTreeMap::from([(BlockId(0), (RegId(0), "veneer".to_owned()))]);
    let [report] = analyze(&scope, Selector::Indirect, &trampolines, |_| false)?
        .try_into().map_err(|reports: Vec<_>| format!("expected one sink, got {reports:?}"))?;
    assert_eq!(report.site, Site::Term(BlockId(0)));
    assert_eq!(report.kind, "indirect call via trampoline veneer (r0)");
    Ok(report)
}

#[test]
fn direct_trampoline_call_reports_register_values() -> Result<(), String> {
    let report = analyze_call("fn @caller(%pick: bv1) -> () {
      entry:
        %pointer: bv32 = select %pick, 0x08000101:bv32, 0x08000201:bv32
        write_reg[0, bv32] %pointer
        call 1:bv32, 0x08001000:bv32, after
      after:
        ret
    }")?;
    let Verdict::Reachable { witness, operands } = report.result else { return Err(format!("{:?}", report.result)) };
    let pointers = [0x08000101, 0x08000201].map(|pointer| Bits::from_u64(Width::B32, pointer));
    let [(label, values)] = operands.as_slice() else { return Err(format!("{operands:?}")) };
    assert_eq!(*label, "target (r0)");
    assert!(matches!(witness.values.as_slice(), [value] if pointers.contains(value)));
    assert_eq!(values, &Values::Constants(pointers.into()));
    Ok(())
}

#[test]
fn unresolved_trampoline_register_preserves_reachability_without_a_value() -> Result<(), String> {
    let report = analyze_call("fn @caller() -> () {
      entry:
        call 1:bv32, 0x08001000:bv32, after
      after:
        ret
    }")?;
    let Verdict::Reachable { witness, operands } = report.result else { return Err(format!("{:?}", report.result)) };
    assert!(witness.values.is_empty());
    let [(label, values)] = operands.as_slice() else { return Err(format!("{operands:?}")) };
    assert_eq!(*label, "target (r0)");
    assert_eq!(values, &Values::Unknown(Unknown::Unsupported));
    Ok(())
}
