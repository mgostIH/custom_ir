//! Complete effect inventory collected directly over all region body blocks.
//! Effects are never dropped because they are absent from a payload slice, and
//! disjointness is never inferred from distinct pointer origins alone.
use ir_core::{
    ast::{Access, Function, Op, Operand, Term},
    provenance::{Provenance, Site},
};
use ir_passes::correspondence::SiteMap;

use super::{boundary::SiteOrigin, region::RecurrentRegion};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AliasStatus {
    /// Conservative default: distinct pointer origins do NOT establish disjointness.
    Unknown,
    MayAlias,
    ProvenDisjoint,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemoryEffect {
    pub origin: SiteOrigin,
    pub is_write: bool,
    pub access: Access,
    pub address: Option<Operand>,
    pub alias_status: AliasStatus,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallEffect {
    pub origin: SiteOrigin,
    pub target: Operand,
    /// Immediate target syntax only; never claims callee resolution/effects are known.
    pub target_is_immediate: bool,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EffectSummary {
    pub memory: Vec<MemoryEffect>,
    pub reg_reads: Vec<SiteOrigin>,
    pub reg_writes: Vec<SiteOrigin>,
    pub input_reads: Vec<SiteOrigin>,
    pub device_ops: Vec<SiteOrigin>,
    pub calls: Vec<CallEffect>,
    pub indirect_jumps: Vec<SiteOrigin>,
    pub traps: Vec<SiteOrigin>,
    pub barriers: Vec<SiteOrigin>,
    pub havocs: Vec<SiteOrigin>,
    pub fp_ops: Vec<SiteOrigin>,
    pub observations: Vec<SiteOrigin>,
    pub has_opaque_effect: bool,
}

/// Collects every architectural and host effect in `region.body` in block/instruction order.
pub fn collect_effects(
    function: &Function,
    region: &RecurrentRegion,
    origins: Option<&Provenance>,
    site_map: Option<&SiteMap>,
) -> EffectSummary {
    let mut summary = EffectSummary::default();
    for &block_id in &region.body {
        let Some(block) = function.blocks.get(block_id.0 as usize) else {
            continue;
        };
        for (i, inst) in block.insts.iter().enumerate() {
            let origin = SiteOrigin::from_maps(Site::Inst(block_id, i), origins, site_map);
            match inst.op {
                Op::ReadMem(access) => {
                    summary.memory.push(MemoryEffect {
                        origin,
                        is_write: false,
                        access,
                        address: inst.args.first().cloned(),
                        alias_status: AliasStatus::Unknown,
                    });
                }
                Op::WriteMem(access) => {
                    summary.memory.push(MemoryEffect {
                        origin,
                        is_write: true,
                        access,
                        address: inst.args.first().cloned(),
                        alias_status: AliasStatus::Unknown,
                    });
                }
                Op::ReadReg(..) => {
                    summary.reg_reads.push(origin);
                }
                Op::WriteReg(..) => {
                    summary.reg_writes.push(origin);
                }
                Op::ReadInput(..) => {
                    summary.input_reads.push(origin);
                    summary.has_opaque_effect = true;
                }
                Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                    summary.device_ops.push(origin);
                    summary.has_opaque_effect = true;
                }
                Op::Trap(_) => {
                    summary.traps.push(origin);
                    summary.has_opaque_effect = true;
                }
                Op::Barrier(_) => {
                    summary.barriers.push(origin);
                    summary.has_opaque_effect = true;
                }
                Op::Havoc(_) => {
                    summary.havocs.push(origin);
                    summary.has_opaque_effect = true;
                }
                Op::Observe(_) => {
                    summary.observations.push(origin);
                }
                Op::Fp(_) => {
                    // Implicit rounding/subnormal traps can exit the host in ir-eval.
                    summary.fp_ops.push(origin);
                    summary.has_opaque_effect = true;
                }
                Op::Const(_)
                | Op::Unary(_)
                | Op::Binary(_)
                | Op::Adc
                | Op::Sbb
                | Op::Select
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::LaneMap { .. }
                | Op::ByteSelect => {}
            }
        }
        let term_origin = SiteOrigin::from_maps(Site::Term(block_id), origins, site_map);
        match &block.term {
            Term::Call { target, .. } => {
                summary.calls.push(CallEffect {
                    origin: term_origin,
                    target: target.clone(),
                    target_is_immediate: matches!(target, Operand::Imm(_)),
                });
                summary.has_opaque_effect = true;
            }
            Term::IndirectJump { .. } => {
                summary.indirect_jumps.push(term_origin);
                summary.has_opaque_effect = true;
            }
            Term::TrapExit(_) => {
                summary.traps.push(term_origin);
                summary.has_opaque_effect = true;
            }
            Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) => {}
        }
    }
    summary
}
