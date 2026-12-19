//! Optional SAT evidence for the neutral, read-only analysis dossier. Rendering a
//! saved dossier does not run this sampler. No ABI-private memory is assumed here.
use std::borrow::Cow;

use ir_analysis::{Analysis, value::SatSample, value::SatStatus, stride::IndexKind, view::PreparedFunction};
use ir_core::{ast::{BlockId, Function, Operand, Term}, provenance::{Address, Site}};
use ir_passes::ReadOnlyImage;
use crate::{check::Scope, path::Limits, symabs::{self, Status}};

/// Up to three non-singleton scalar observations per function: value indices at
/// strided accesses first, then branch/return/indirect operands in block order.
/// Skip Top-only wide values. Record limits and lack of progress as such; this is
/// a reproducible sample, not a claim that the rest of the IR cannot be tightened.
pub fn sample_facts(
    function: Address, body: &Function, analysis: &Analysis, image: &ReadOnlyImage<'_>,
) -> Result<Vec<SatSample>, String> {
    const SAMPLE: usize = 3;
    let limits = Limits { max_blocks: 24, max_ops: 128, max_gates: 8192, max_calls: 32,
        max_ticks: 2_000_000, max_table_cells: 1 << 12 };
    if !analysis.ranges.contains_key(&function) { return Err("missing function value analysis".into()); }
    let mut samples = Vec::new();
    let mut prepared = None;
    let mut consider = |at, arg: &Operand| -> Result<bool, String> {
        if samples.len() == SAMPLE { return Ok(false); }
        if matches!(arg, Operand::Value(_))
            && !samples.iter().any(|s: &SatSample| s.block == at && s.operand == *arg)
        {
            // Choose non-singletons in the *sampling* contract. Module-only
            // entry-SP alignment must not hide a variable raw alignment check.
            if prepared.is_none() {
                prepared = Some(PreparedFunction::new(Cow::Borrowed(body), image, None, false)?);
            }
            let scope = Scope::new(prepared.as_ref().expect("prepared for SAT sampling"), limits);
            let base = scope.facts().operand(at, arg);
            if base.and_then(|v| v.unsigned()).is_none_or(|(lo, hi)| lo == hi) { return Ok(true); }
            let report = symabs::tighten(&scope, at, arg)?;
            samples.push(SatSample {
                function, block: at, operand: arg.clone(), baseline: base, outer: report.outer,
                status: match report.status {
                    Status::Unreachable => SatStatus::Unreachable,
                    Status::NotProjected => SatStatus::NotProjected,
                    Status::Partial | Status::OuterOnly => SatStatus::Partial,
                    Status::Complete => SatStatus::Complete,
                },
                calls: report.calls, projection_exact: report.projection_exact, witnesses: report.witnesses,
                stopped: report.stopped.map(|reason| reason.to_string()),
            });
        }
        Ok(samples.len() < SAMPLE)
    };
    let start = (function, Site::Inst(BlockId(0), 0));
    for (&(entry, site), access) in analysis.strided.range(start..) {
        if entry != function { break; }
        if access.index_kind == IndexKind::Value && let Site::Inst(b, _) = site
            && !consider(b, &Operand::Value(access.index))? { return Ok(samples); }
    }
    'blocks: for (n, block) in body.blocks.iter().enumerate() {
        let b = BlockId(n as u32);
        let args = match &block.term {
            Term::BranchIf { cond, .. } => std::slice::from_ref(cond),
            Term::IndirectJump { target, .. } => std::slice::from_ref(target),
            Term::Return(args) => args,
            Term::Jump(_) | Term::TrapExit(_) | Term::Call { .. } => continue,
        };
        for arg in args {
            if !consider(b, arg)? { break 'blocks; }
        }
    }
    Ok(samples)
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::{Abi, PointerDisplacement};
    use ir_core::{ast::{ContextId, RegId, Width}, text::parse};
    use std::collections::BTreeMap;

    fn sample(f: Function) -> Result<Vec<SatSample>, String> {
        let pc = Address { context: ContextId(0), pc: 0x1000 };
        let functions = BTreeMap::from([(pc, f)]);
        let abi = Abi { stack_pointer: RegId(13), stack_alignment: 4, call_return_stack_adjust: 0,
            entry_stack: None, open_call_flags: &[],
            name: "test",
            program_counter: None,
            call_stack_home: 0, pointer_width: Width::B32, pointer_displacement: PointerDisplacement::Native,
            return_address: arch_common::ReturnAddress::None,
            literal_pool_address: None, code_pointer: arch_common::CodePointerKind::None,
            args: &[], results: &[], fp_args: &[], fp_results: &[],
            arg_banks: arch_common::ArgBankLayout::Independent, callee_saved: &[] };
        let a = ir_analysis::analyze(&functions, &abi)?;
        sample_facts(pc, &functions[&pc], &a, &ReadOnlyImage::new(&[])?)
    }

    #[test]
    fn sampled_correlated_return_has_proved_outer_and_concrete_inner() -> Result<(), String> {
        let f = parse("fn @correlation(%x: bv8, %y: bv8) -> bv8 {
            entry:
              %mix: bv8 = xor %x, %y
              %x2: bv8 = xor %mix, %y
              %out: bv8 = xor %x2, %x
              ret %out
        }")?;
        let s = sample(f)?;
        let [row] = s.as_slice() else { panic!("expected one correlated return sample") };
        assert_eq!(row.baseline.and_then(|v| v.unsigned()), Some((0, 255)));
        assert_eq!(row.outer.and_then(|v| v.unsigned()), Some((0, 0)));
        assert_eq!(row.witnesses, [0]);
        assert!(row.projection_exact);
        assert!(row.stopped.is_none());
        Ok(())
    }

    #[test]
    fn sampled_projection_preserves_its_block_limit_reason() -> Result<(), String> {
        use std::fmt::Write as _;
        let mut text = String::from("fn @long_path(%arg: bv8) -> bv8 {");
        for i in 0..25 {
            write!(text, "\n  bb{i}:\n    jump bb{}", i + 1).map_err(|e| e.to_string())?;
        }
        text.push_str("\n  bb25:\n    ret %arg\n}");
        let s = sample(parse(&text)?)?;
        let [row] = s.as_slice() else { panic!("expected one return sample") };
        assert_eq!(row.status, SatStatus::NotProjected);
        assert_eq!(row.stopped.as_deref(), Some("block limit"));
        assert_eq!(row.baseline, row.outer);
        assert!(row.witnesses.is_empty());
        Ok(())
    }
}
