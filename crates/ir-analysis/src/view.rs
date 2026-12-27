//! Construct a call-aware analysis view from machine windows. The executable L0/L1 artifacts
//! are unchanged. Only calls explicitly classified by an architecture become `Call`.
use arch_common::{Abi, Lifted, Transfer};
use ir_core::{
    ast::*,
    observation::{CommitPoint, ObservationContract, ReadPolicy},
    provenance::{Address, Provenance, Site},
};
use std::collections::BTreeMap;

use crate::frame::FrameContract;

mod module;
pub use module::{CheckContract, CheckDiscovery, ExecutableMap, PreparedFunction, PreparedModule, SUPPORT_LIMITS, SupportInputs, prepare_module, support_inputs};

/// In addition to the ABI frame contract, required by any client observing the promoted IR.
pub const PRIVATE_STACK_CONTRACT: &str = "private stack bytes are mapped, nonfaulting, plain RAM; only their exact slot accesses observe them (no bus trace, aliases, host/interrupt inspection, or post-exit observations of these bytes)";

/// Lift and memory-view policy for an admitted image. Distinct policies can
/// yield identical L1 while still describing different inspection subjects.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LiftDiscipline {
    /// Concrete numeric evaluation view.
    Numeric,
    /// Conservative static-dispatch view.
    StaticDispatch,
    /// Exception-inclusive proof lifting (retains address and undefined-flag guards).
    ProofLossless,
    /// Canonicalized IR export for Lean 4 semantics.
    LeanCanonical,
    /// Matched cartridge ROM + ELF evidence for GBA claims.
    MatchedCartridge,
}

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
    let input = ir_passes::VerifiedBody::canonical(canonical.clone(), source.clone())?;
    Ok(prepare_verified(input, abi, frame, view)?.into_parts())
}

fn prepare_verified(input: ir_passes::VerifiedBody, abi: &Abi<'_>, frame: FrameContract, view: IrView)
    -> Result<ir_passes::VerifiedBody, String> {
    Ok(match view {
        IrView::Canonical => input,
        IrView::Unconditional => ir_passes::saturate_with_fact_sources(input, &Default::default())?.transformed.body,
        IrView::FactGuided => crate::value::optimize_with_fact_sources(input)?.body,
        IrView::Clean { packs, private_stack } => {
            if private_stack && frame != FrameContract::AbiPrivateLocals {
                return Err("private-stack mem2reg requires AbiPrivateLocals".into());
            }
            let clean = crate::value::clean_with_fact_sources(input, abi, frame, packs)?.body;
            if private_stack { crate::mem2reg::promote(clean, abi)?.body } else { clean }
        }
    })
}

pub(crate) type Location = (Address, BlockId);

pub(crate) struct Linked {
    pub body: ir_passes::VerifiedBody,
    pub terminators: Vec<Location>,
    pub readonly_transfers: std::collections::HashSet<BlockId>,
    pub folded_writes: BTreeMap<Site, ValueId>,
}

/// Single-step analysis observes the original architectural effect order.
pub static INSTRUCTION: std::sync::LazyLock<ObservationContract> = std::sync::LazyLock::new(|| {
    use ir_core::observation::*;
    ObservationContract::instruction(ExecutionPolicy::new(ir_core::MemoryContract::PreciseFaults,
        ReadPolicy::Fallible, Addressing::Flat, IoPolicy::Ordinary, HostBus::GenericBus))
        .expect("ordinary instruction policy")
});

pub(crate) fn with_sources(
    entry: Address,
    units: &BTreeMap<Address, Lifted>,
    image: &ir_passes::ReadOnlyImage<'_>,
    link_static: impl Fn(Address, BlockId) -> bool,
    observation: &ObservationContract,
) -> Result<Linked, String> {
    let (function, source, locations) = if observation.commits() == CommitPoint::Instruction
        || observation.reads() == ReadPolicy::Fallible {
        ir_passes::cfg::link_with_phase_sources(entry, units, link_static)?
    } else {
        ir_passes::cfg::link_with_sources(entry, units, link_static)?
    };
    let input = ir_passes::VerifiedBody::new(function, source, observation)?;
    let view = ir_passes::canonicalize(input, image)?;
    Ok(Linked {
        body: view.transformed.body,
        readonly_transfers: view.readonly_transfers,
        folded_writes: view.folded_writes,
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
        attach_call(unit, abi.pointer_width)?;
    }
    ir_passes::canonical_body(&ir_passes::cfg::link(entry, &units)?, &ir_passes::CANONICAL)
}

/// Consumes a window's call metadata into `Term::Call`, returning the synthesized resume
/// block (an empty jump to the return address labeled with the call's bundle).
pub fn attach_call(unit: &mut Lifted, width: Width) -> Result<Option<BlockId>, String> {
    let Some((block, resume)) = unit.exits.call_site() else {
        return Ok(None);
    };
    let direct = unit.exits.direct_call().map(|call| call.target);
    if !fits(width, resume.pc) || direct.is_some_and(|target| !fits(width, target.pc)) {
        return Err("call address outside ABI pointer width".into());
    }
    let (resume_ctx, resume_pc) = address_operands(width, resume);
    let blocks = &mut unit.function.blocks;
    let next = BlockId(u32::try_from(blocks.len()).map_err(|_| "too many blocks")?);
    let b = blocks.get_mut(block.0 as usize).ok_or("invalid call site block")?;
    let Term::IndirectJump { context: jump_context, target: jump_target } = &b.term else {
        return Err("call site does not end in a machine jump".into());
    };
    // A computed call transfers through the jump's own operands.
    let (context, target) = direct.map(|at| address_operands(width, at))
        .unwrap_or_else(|| (jump_context.clone(), jump_target.clone()));
    b.term = Term::Call { context, target, continuation: Edge { block: next, args: vec![] } };
    unit.exits.transfer = Transfer::Other;
    blocks.push(Block {
        params: vec![],
        insts: vec![],
        term: Term::IndirectJump { context: resume_ctx, target: resume_pc },
    });
    unit.provenance.derive_exit(block, next, Some(ir_core::provenance::ExitRole::Resume));
    Ok(Some(next))
}
