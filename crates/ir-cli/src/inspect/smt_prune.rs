//! Opt-in presentation proofs over the selected L1, before any report analysis.
use std::{borrow::Cow, collections::BTreeMap};

use ir_analysis::{frame::FrameContract, view::{IrView, PreparedFunction, PreparedModule}};
use ir_core::{provenance::{Address, Provenance}, verify::verify};
use ir_passes::ReadOnlyImage;
use ir_report::pseudo::FunctionProofs;
use ir_sat::{check::Scope, prune::{self, Budget}};

#[derive(Clone, Copy, Default)]
pub(crate) struct Premises {
    pub declared: bool,
    pub proved_receipts: bool,
    pub empirical_receipts: bool,
}

pub(crate) fn prepare(module: &mut PreparedModule<'_>, abi: &arch_common::Abi<'_>, view: IrView,
    frame: FrameContract, readonly: &[(u64, &[u8])], roots: Option<&[Address]>, premises: Premises,
) -> Result<BTreeMap<Address, FunctionProofs>, String> {
    let mut notes = BTreeMap::new();
    if premises.declared || premises.empirical_receipts || module.summary.as_ref().is_some_and(|log|
        log.bound.iter().any(|(_, summary)| !summary.record.verification.is_exact()))
    {
        return Ok(notes);
    }
    let mut receipt_premises = String::new();
    if premises.proved_receipts { receipt_premises.push_str("proved-receipt body/postcondition premises"); }
    if let Some(log) = &module.summary {
        if !receipt_premises.is_empty() { receipt_premises.push_str(", "); }
        receipt_premises.push_str("proved-receipt L3 summary premises: ");
        receipt_premises.push_str(log.contract());
    }
    let readonly = ReadOnlyImage::new(readonly)?;
    let budget = Budget::default();
    let private = matches!(frame, FrameContract::AbiPrivateLocals).then_some(abi);
    let proof_contract = |context| prune::Contract { readonly: &readonly, abi, context: Some(context), frame,
        ordinary_ram: false };
    // Plan against the same original CFG. Apply only after releasing its borrow;
    // in the common no-change case the prepared module can stay borrowed.
    let mut patches = Vec::new();
    let mut empty_provenance = Provenance::new();
    for (&entry, f) in module.functions.iter() {
        if roots.is_some_and(|roots| !roots.contains(&entry)) || f.blocks.len() > 256
            || f.blocks.iter().map(|b| b.insts.len()).sum::<usize>() > 4096
        { continue; }
        let prepared = PreparedFunction::new(Cow::Borrowed(f), &readonly, private, false)?;
        let scope = Scope::new(&prepared, budget.per_site);
        let provenance = module.provenance.get(&entry).unwrap_or(&empty_provenance);
        let contract = proof_contract(entry.context);
        let proof = prune::plan(&scope, provenance, contract.abi, budget.sites, contract.context)?;
        if proof.changes_cfg() { patches.push((entry, proof)); }
        else if proof.has_constants() {
            let constants = proof.into_constants(f, provenance, contract)?;
            notes.insert(entry, FunctionProofs { constants, branches: Vec::new(), receipt_premises: receipt_premises.clone() });
        }
    }
    if !patches.is_empty() {
        let functions = module.functions.to_mut();
        let provenance = module.provenance.to_mut();
        let mut contract = format!("{view:?}, {frame:?}, admitted immutable image ranges");
        if !receipt_premises.is_empty() { contract.push_str(", "); contract.push_str(&receipt_premises); }
        for (entry, proof) in patches {
            let f = functions.get_mut(&entry).ok_or("prune plan lost its function")?;
            let src = provenance.get_mut(&entry).unwrap_or(&mut empty_provenance);
            let applied = proof.apply(f, src, proof_contract(entry.context))?;
            let branches = applied.branches.into_iter().map(|branch| {
                let from = branch.source.map_or_else(|| format!("pre-prune bb{}", branch.original_block.0), |at| format!("@{:#x}", at.pc));
                let mut target = format!("pre-prune bb{}", branch.original_dead_target.0);
                if let Some(at) = branch.dead_target_source { target.push_str(&format!(" @{:#x}", at.pc)); }
                format!("sat-smt pruned: branch {from} -> {target} unreachable (UNSAT under {contract})")
            }).collect();
            verify(f)?;
            notes.insert(entry, FunctionProofs { branches, constants: applied.constants, receipt_premises: receipt_premises.clone() });
        }
    }
    Ok(notes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_analysis::discover::{Discovery, Limits};
    use ir_core::{ast::{BlockId, ContextId, Term}, provenance::{Site, SourceInst}, text::parse};
    use ir_report::{dossier::{Image, Input, Supplements}, pseudo::{PseudoOptions, render_pseudo_to_string}};

    const ENTRY: Address = Address { context: ContextId(0), pc: 0x1000 };
    const ABI: &arch_common::Abi<'static> = &arch_x86::SYSV;
    const FRAME: FrameContract = FrameContract::StrictFlatMemory;
    const OPAQUE: &str = "fn @opaque(%x: bv32) -> bv32 { entry:
        %y: bv32 = add %x, 1:bv32
        %prod: bv32 = mul %x, %y
        %odd: bv1 = trunc[bv1] %prod
        br_if %odd, dead, alive
      dead:
        call 0:bv32, 0x3000:bv64, alive
      alive:
        ret 42:bv32
    }";

    fn fixture(text: &str) -> Result<PreparedModule<'static>, String> {
        let bundle = |pc| std::sync::Arc::from([SourceInst { address: Address { pc, ..ENTRY }, bytes: Box::new([0x90]) }]);
        let f = parse(text)?;
        let p: Provenance = f.blocks.iter().enumerate().map(|(n, _)| (Site::Term(BlockId(n as u32)), bundle(ENTRY.pc + n as u64))).collect();
        Ok(PreparedModule { functions: Cow::Owned(BTreeMap::from([(ENTRY, f)])),
            provenance: Cow::Owned(BTreeMap::from([(ENTRY, p)])), summary: None })
    }

    fn render(module: &PreparedModule<'_>, proofs: Option<&BTreeMap<Address, FunctionProofs>>) -> Result<String, String> {
        let analysis = module.analyze(ABI, 1000, FRAME, &[])?;
        let names = BTreeMap::from([(Address { pc: 0x3000, ..ENTRY }, "dead_call".into())]);
        let input = Input { module: "test", isa: "x86", abi_name: "sysv", abi: ABI,
            image: Image { origin: "test", digest: None, mappings: &[], readonly: &[], placement: ir_index::ImagePlacement::Unmapped, readonly_contract: Default::default() },
            discovery: &Discovery::default(), view: IrView::Canonical, functions: &module.functions,
            provenance: &module.provenance, analysis: &analysis, memory: ir_passes::MemoryContract::Normal,
            frame: FRAME, limits: Limits::default(), supplements: Supplements { names: Some(&names), ..Default::default() } };
        render_pseudo_to_string(&input, &PseudoOptions { proofs, ..Default::default() }, None).map_err(|e| e.to_string())
    }

    #[test]
    fn smt_prune_opaque_branch_and_keep_surviving_provenance() -> Result<(), String> {
        let mut module = fixture(OPAQUE)?;
        let original = render(&module, None)?;
        assert!(original.contains("dead_call("), "{original}");
        let proofs = prepare(&mut module, ABI, IrView::Canonical, FRAME, &[], None, Premises::default())?;
        let output = render(&module, Some(&proofs))?;
        assert!(output.contains("sat-smt pruned: branch @0x1000 -> pre-prune bb1 @0x1001 unreachable (UNSAT")
            && !output.contains("dead_call("), "{output}");
        assert_eq!(module.provenance[&ENTRY][&Site::Term(BlockId(1))][0].address.pc, 0x1002);
        Ok(())
    }

    #[test]
    fn smt_prune_correlated_guard_removes_only_the_dead_phi_incoming_edge() -> Result<(), String> {
        let mut module = fixture("fn @correlated(%a: bv32) -> bv32 { entry:
            %lo: bv1 = ult %a, 5:bv32
            br_if %lo, inner, exit(%a)
          inner:
            %hi: bv1 = ult 10:bv32, %a
            br_if %hi, dead, exit(5:bv32)
          dead:
            call 0:bv32, 0x3000:bv64, exit(99:bv32)
          exit(%ret: bv32):
            ret %ret
        }")?;
        let proofs = prepare(&mut module, ABI, IrView::Canonical, FRAME, &[], None, Premises::default())?;
        let f = &module.functions[&ENTRY];
        assert_eq!(f.blocks.len(), 3);
        assert!(matches!(f.blocks[0].term, Term::BranchIf { .. }));
        assert!(matches!(&f.blocks[1].term, Term::Jump(edge) if edge.block == BlockId(2) && edge.args.len() == 1));
        assert_eq!(f.blocks[2].params.len(), 1);
        let output = render(&module, Some(&proofs))?;
        assert!(output.contains("sat-smt pruned: branch @0x1001") && !output.contains("dead_call("), "{output}");
        Ok(())
    }

    #[test]
    fn smt_prune_folds_a_unique_nonliteral_mba_result() -> Result<(), String> {
        let mut module = fixture("fn @mba(%x: bv32, %y: bv32) -> bv32 { entry:
            %xor: bv32 = xor %x, %y
            %and: bv32 = and %x, %y
            %twice: bv32 = mul %and, 2:bv32
            %mixed: bv32 = add %xor, %twice
            %sum: bv32 = add %x, %y
            %zero: bv32 = sub %mixed, %sum
            %value: bv32 = add %zero, 42:bv32
            ret %value
        }")?;
        let proofs = prepare(&mut module, ABI, IrView::Canonical, FRAME, &[], None, Premises::default())?;
        let output = render(&module, Some(&proofs))?;
        assert!(output.contains("return (0x2a:bv32 /* proved by sat-smt */)"), "{output}");
        Ok(())
    }

    #[test]
    fn smt_prune_rejects_live_budget_exhausted_and_inexact_projections() -> Result<(), String> {
        let default = Budget::default().per_site;
        for (text, limits) in [
            ("fn @live(%x: bv1) -> bv32 { entry: br_if %x, yes, no\n yes: ret 1:bv32\n no: ret 0:bv32 }", default),
            (OPAQUE, ir_sat::path::Limits { max_ticks: 0, ..default }),
            ("fn @mutable(%ptr: bv64) -> bv32 { entry:
                %x: bv32 = read_mem[bv32, le, align=1] %ptr
                %y: bv32 = add %x, 1:bv32
                %prod: bv32 = mul %x, %y
                %odd: bv1 = trunc[bv1] %prod
                br_if %odd, yes, no
              yes: ret 1:bv32
              no: ret 0:bv32
            }", default),
        ] {
            let f = parse(text)?;
            let readonly = ReadOnlyImage::new(&[])?;
            let prepared = PreparedFunction::new(Cow::Borrowed(&f), &readonly, None, false)?;
            let proofs = prune::plan(&Scope::new(&prepared, limits), &Provenance::new(), ABI, 4, None)?;
            assert!(!proofs.changes_cfg() && !proofs.has_constants(), "{text}");
        }
        Ok(())
    }

    #[test]
    fn smt_prune_refuses_open_jump_that_can_reenter_with_different_registers() -> Result<(), String> {
        // RDI can point at join: taking escape then executing join makes EAX odd.
        // The explicit CFG alone sees only normal -> join, where EAX is even.
        let text = "fn @reentry(%choose_escape: bv1) -> bv32 { entry:
            br_if %choose_escape, escape, normal
          escape:
            write_reg[0, bv32] 1:bv32
            %rdi: bv64 = read_reg[7, bv64]
            indirect_jump 0:bv32, %rdi
          normal:
            %edx: bv32 = read_reg[2, bv32]
            %next: bv32 = add %edx, 1:bv32
            %even: bv32 = mul %edx, %next
            write_reg[0, bv32] %even
            jump joined
          joined:
            %eax: bv32 = read_reg[0, bv32]
            %odd: bv1 = trunc[bv1] %eax
            br_if %odd, yes, no
          yes:
            ret 1:bv32
          no:
            ret 0:bv32
        }";
        let mut open = fixture(text)?;
        let before = open.functions[&ENTRY].clone();
        let proofs = prepare(&mut open, ABI, IrView::Canonical, FRAME, &[], None, Premises::default())?;
        assert!(proofs.is_empty());
        assert_eq!(open.functions[&ENTRY], before);
        let mut closed = fixture(&text.replace("indirect_jump 0:bv32, %rdi", "ret 1:bv32"))?;
        let proofs = prepare(&mut closed, ABI, IrView::Canonical, FRAME, &[], None, Premises::default())?;
        assert_eq!(proofs[&ENTRY].branches.len(), 1);
        Ok(())
    }

    #[test]
    fn smt_prune_refuses_synthetic_bailouts_on_other_paths() -> Result<(), String> {
        let text = "fn @partial(%unsupported: bv1, %x: bv32) -> bv32 { entry:
            br_if %unsupported, unknown, known
          unknown:
            TRAP
          known:
            %y: bv32 = add %x, 1:bv32
            %p: bv32 = mul %x, %y
            %odd: bv1 = trunc[bv1] %p
            br_if %odd, yes, no
          yes:
            ret 1:bv32
          no:
            ret 0:bv32
        }";
        for reason in ["unimplemented", "fp_control_state", "fp_subnormal", "fp_rounding_mode"] {
            for trap in [format!("trap_exit[{reason}]"), format!("trap[{reason}]\nret 7:bv32")] {
                let mut module = fixture(&text.replace("TRAP", &trap))?;
                let before = module.functions[&ENTRY].clone();
                let proofs = prepare(&mut module, ABI, IrView::Canonical, FRAME, &[], None, Premises::default())?;
                assert!(proofs.is_empty() && module.functions[&ENTRY] == before, "{trap}");
            }
        }
        let mut closed = fixture(&text.replace("TRAP", "trap_exit[42]"))?;
        let proofs = prepare(&mut closed, ABI, IrView::Canonical, FRAME, &[], None, Premises::default())?;
        assert_eq!(proofs[&ENTRY].branches.len(), 1);
        Ok(())
    }

    #[test]
    fn strict_memory_allows_pruning_with_a_proved_stackless_bx_lr() -> Result<(), String> {
        let mut module = fixture("fn @leaf(%x: bv32) -> () { entry:
            %y: bv32 = add %x, 1:bv32
            %p: bv32 = mul %x, %y
            %odd: bv1 = trunc[bv1] %p
            br_if %odd, dead, alive
          dead:
            trap_exit[42]
          alive:
            %lr: bv32 = read_reg[14, bv32]
            %thumb: bv1 = trunc[bv1] %lr
            %mode: bv32 = zext[bv32] %thumb
            %mask: bv32 = select %thumb, 0xfffffffe:bv32, 0xfffffffc:bv32
            %pc: bv32 = and %lr, %mask
            indirect_jump %mode, %pc
        }")?;
        let proofs = prepare(&mut module, &arch_gba::AAPCS, IrView::Canonical, FrameContract::StrictFlatMemory,
            &[], None, Premises::default())?;
        assert_eq!(proofs[&ENTRY].branches.len(), 1);
        assert!(matches!(module.functions[&ENTRY].blocks[1].term, Term::IndirectJump { .. }));
        Ok(())
    }

    #[test]
    fn smt_prune_rejects_declared_bodies_and_identifies_exact_receipt_premises() -> Result<(), String> {
        let mut declared = fixture(OPAQUE)?;
        let before = declared.functions[&ENTRY].clone();
        let proofs = prepare(&mut declared, ABI, IrView::Canonical, FRAME, &[], None,
            Premises { declared: true, ..Premises::default() })?;
        assert!(proofs.is_empty());
        assert_eq!(declared.functions[&ENTRY], before);

        let bound = ir_analysis::project::BoundSummaries::default();
        let mut exact = fixture(OPAQUE)?;
        exact.summary = Some(ir_analysis::view::SummaryLog {
            bound: &bound, applied: Vec::new(), retained: Vec::new(), frame: FRAME, support: Default::default(),
        });
        let proofs = prepare(&mut exact, ABI, IrView::Canonical, FRAME, &[], None,
            Premises { proved_receipts: true, ..Premises::default() })?;
        let note = &proofs[&ENTRY].branches[0];
        assert!(note.contains("proved-receipt body/postcondition premises")
            && note.contains("proved-receipt L3 summary premises"), "{note}");
        Ok(())
    }

    #[test]
    fn smt_prune_differential_l3_receipt_cannot_supply_a_premise() -> Result<(), Box<dyn std::error::Error>> {
        use ir_analysis::project::{Project, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack, Verification, VerifiedSummary};
        use serde_json::json;
        use std::{fs, path::PathBuf};
        struct Scratch(PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
        }
        let parent = std::env::temp_dir().join(format!("custom-ir-prune-differential-{}", std::process::id()));
        fs::create_dir(&parent)?;
        let scratch = Scratch(parent);
        let bytes = [0xc3]; // ret
        let spec = "fn @void() -> () { entry: ret }";
        let record = VerifiedSummary::seal(ENTRY.into(), &bytes, &bytes, "specs/void.ir".into(), spec, SummaryContract {
            domain: "returns".into(), test_domain: "fixture".into(), parameters: Vec::new(), results: Vec::new(),
            preserved: ABI.callee_saved.iter().map(|reg| reg.0).collect(), clobbers: Vec::new(), preconditions: Vec::new(),
            stack: SummaryStack::None, bus: SummaryBus::OrdinaryMemory,
        }, Verification::CraneliftDifferential { cases: 1, seed: 0 }, SummaryFootprint::default(), ABI)?;
        fs::create_dir_all(scratch.0.join("facts/specs"))?;
        fs::write(scratch.0.join("manifest.json"), serde_json::to_vec(&json!({
            "version":1,"isa":"x86","abi":ABI.name,"sha1":record.image_sha1,
        }))?)?;
        fs::write(scratch.0.join("facts/specs/void.ir"), spec)?;
        fs::write(scratch.0.join("facts/summaries.jsonl"), serde_json::to_vec(&record)?)?;
        let bound = Project::load(&scratch.0)?.bind_summaries(&bytes, "x86", ABI.name, ABI, |_, _| Ok(&bytes))?;
        let mut module = fixture(OPAQUE)?;
        let before = module.functions[&ENTRY].clone();
        module.summary = Some(ir_analysis::view::SummaryLog {
            bound: &bound, applied: Vec::new(), retained: Vec::new(), frame: FRAME, support: Default::default(),
        });
        let proofs = prepare(&mut module, ABI, IrView::Canonical, FRAME, &[], None, Premises::default())?;
        assert!(proofs.is_empty());
        assert_eq!(module.functions[&ENTRY], before);
        Ok(())
    }
}
