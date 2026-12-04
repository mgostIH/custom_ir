//! Construct a call-aware analysis view from machine windows. The executable L0/L1 artifacts
//! are unchanged. Only direct calls explicitly classified by an architecture become `Call`.
use arch_common::{Abi, Lifted};
use ir_core::{
    ast::*,
    provenance::{Address, Provenance, Site},
};
use std::collections::BTreeMap;

use crate::frame::FrameContract;

mod module;
pub use module::{PreparedModule, SUPPORT_LIMITS, SummaryLog, SupportInputs, prepare_module, support_inputs};

/// In addition to the ABI frame contract, required by any client observing the promoted IR.
pub const PRIVATE_STACK_CONTRACT: &str = "private stack bytes are mapped, nonfaulting, plain RAM; only their exact slot accesses observe them (no bus trace, aliases, host/interrupt inspection, or post-exit observations of these bytes)";

/// The exact L1 view used for the function analysis and its separate provenance table.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IrView {
    Canonical,
    Unconditional,
    FactGuided,
    Clean { packs: ir_passes::saturate::RulePacks, private_stack: bool },
}

impl IrView {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Canonical => "canonical_discovery_l1",
            Self::Unconditional => "unconditional_l1",
            Self::FactGuided => "fact_guided_l1",
            Self::Clean { private_stack: false, .. } => "clean_l1",
            Self::Clean { private_stack: true, .. } => "clean_private_stack_l1",
        }
    }
}

/// Build an independent presentation IR and its site map. Neither changes the discovery
/// graph. Simplify guards first (including ABI-aligned stack-address guards) before
/// classifying webs in the resulting CFG. Never feed an edge-local refinement
/// back into a definition. All surviving event source PCs refer to the supplied image.
pub fn prepare(
    canonical: &Function, source: &Provenance, abi: &Abi<'_>, frame: FrameContract, view: IrView,
) -> Result<(Function, Provenance), String> {
    let mut f = canonical.clone();
    let sources = match view {
        IrView::Canonical => source.clone(),
        IrView::Unconditional => ir_passes::saturate_with_fact_sources(&mut f, source, &Default::default())?.provenance,
        IrView::FactGuided => crate::value::optimize_with_fact_sources(&mut f, source)?,
        IrView::Clean { packs, private_stack } => {
            if private_stack && frame != FrameContract::AbiPrivateLocals {
                return Err("private-stack mem2reg requires AbiPrivateLocals".into());
            }
            let clean = crate::value::clean_with_fact_sources(&mut f, source, abi, frame, packs)?;
            if private_stack { crate::mem2reg::promote(&mut f, &clean, abi)? } else { clean }
        }
    };
    Ok((f, sources))
}

pub(crate) type Location = (Address, BlockId);

pub(crate) struct Linked {
    pub function: Function,
    pub provenance: Provenance,
    pub terminators: Vec<Location>,
}

pub(crate) fn with_sources(
    entry: Address,
    units: &BTreeMap<Address, Lifted>,
    image: &ir_passes::ReadOnlyImage<'_>,
) -> Result<Linked, String> {
    let (mut function, source, locations) = ir_passes::cfg::link_with_sources(entry, units)?;
    let view = ir_passes::canonicalize_with_sources(&mut function, &source, image)?;
    Ok(Linked {
        function,
        provenance: view.provenance,
        terminators: view.terminators.into_iter().map(|id| locations[id.0 as usize]).collect(),
    })
}

pub(crate) fn fits(width: Width, pc: u64) -> bool {
    width.bits() <= 64 && pc.checked_shr(u32::from(width.bits())).unwrap_or(0) == 0
}

pub(crate) fn address_operands(width: Width, address: Address) -> (Operand, Operand) {
    (
        Operand::Imm(Bits::from_u64(Width::B32, address.context.0.into())),
        Operand::Imm(Bits::from_u64(width, address.pc)),
    )
}

pub(crate) fn source_address(provenance: &Provenance, site: Site, fallback: Address) -> Address {
    provenance.get(&site).and_then(|b| b.last()).map_or(fallback, |i| i.address)
}

pub fn link_calls(
    entry: Address,
    mut units: BTreeMap<Address, Lifted>,
    abi: &Abi<'_>,
) -> Result<Function, String> {
    for unit in units.values_mut() {
        attach_call(unit, abi)?;
    }
    ir_passes::canonicalize(&ir_passes::cfg::link(entry, &units)?)
}

pub(crate) fn attach_call(unit: &mut Lifted, abi: &Abi<'_>) -> Result<(), String> {
    let Some(call) = unit.direct_call.take() else {
        return Ok(());
    };
    let width = abi.pointer_width;
    if !fits(width, call.target.pc) || !fits(width, call.resume.pc) {
        return Err("call address outside ABI pointer width".into());
    }
    let (context, target) = address_operands(width, call.target);
    let (resume_ctx, resume_pc) = address_operands(width, call.resume);
    let blocks = &mut unit.function.blocks;
    let resume = BlockId(u32::try_from(blocks.len()).map_err(|_| "too many blocks")?);
    let b = blocks.get_mut(call.block.0 as usize).ok_or("invalid call site block")?;
    if !matches!(b.term, Term::IndirectJump { .. }) {
        return Err("call site does not end in a machine jump".into());
    }
    b.term = Term::Call {
        context,
        target,
        continuation: Edge { block: resume, args: vec![] },
    };
    blocks.push(Block {
        params: vec![],
        insts: vec![],
        term: Term::IndirectJump { context: resume_ctx, target: resume_pc },
    });
    if let Some(bundle) = unit.provenance.get(&Site::Term(call.block)).cloned() {
        unit.provenance.insert(Site::Term(resume), bundle);
    }
    Ok(())
}
