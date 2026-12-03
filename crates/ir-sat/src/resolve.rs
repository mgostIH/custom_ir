//! Optional path-sensitive recovery of indirect machine transfers.

use arch_common::Abi;
use ir_analysis::{
    discover::{IndirectRequest, IndirectResolver, IndirectTargets, ResolverProofKind},
    frame, value,
};
use ir_core::{ast::ContextId, provenance::Address};
use ir_passes::ReadOnlyImage;

use crate::{
    Lit, Model,
    path::{self, Encode, Limits},
    query::{Answer, Queries},
};

/// Outcome of an indirect-target query. Incomplete queries publish no candidates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Resolution {
    /// All context/PC pairs in the supported path projection, in address order.
    Complete(Vec<Address>),
    /// The slice needs semantics outside the current path or memory contract.
    Unsupported,
    /// Encoding or solving reached a resource limit before proving completeness.
    BudgetExhausted,
    /// More distinct context/PC pairs exist than the requested cap permits.
    TargetLimit,
}

/// Enumerates context and PC together over a bounded entry-to-exit path slice.
/// By default, mutable host reads (including stack accesses) are not modeled as RAM.
#[derive(Default)]
pub struct PathSatResolver<'abi> {
    limits: Limits,
    plain_stack: Option<Abi<'abi>>,
}

impl<'abi> PathSatResolver<'abi> {
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            plain_stack: None,
        }
    }

    /// Opt in to ordinary byte-addressed stack RAM and ABI-private locals. The
    /// caller must uphold [`frame::FrameContract::AbiPrivateLocals`], and stack
    /// callbacks must not provide MMIO, translation, or other non-RAM semantics.
    /// The frame is recovered from the exact analysis view in each request.
    pub fn with_plain_stack(mut self, abi: Abi<'abi>) -> Self {
        self.plain_stack = Some(abi);
        self
    }

    /// Return the reason for an unresolved transfer as well as complete results.
    /// Like discovery, `request.readonly` must contain genuinely immutable bytes.
    pub fn resolve_with_status(&self, request: IndirectRequest<'_>) -> Result<Resolution, String> {
        if self.limits.max_calls == 0 {
            return Ok(Resolution::BudgetExhausted);
        }
        let facts = value::analyze(request.function)?;
        let image = ReadOnlyImage::new(request.readonly)?;
        let frame = self
            .plain_stack
            .as_ref()
            .map(|abi| frame::recover(request.function, abi))
            .transpose()?;
        let projection = match path::encode_detailed(
            request.function,
            &facts,
            request.block,
            &[request.context, request.target],
            &image,
            frame.as_ref(),
            self.limits,
        )? {
            Encode::Projected(projection) => projection,
            Encode::Unsupported => return Ok(Resolution::Unsupported),
            Encode::Limit => return Ok(Resolution::BudgetExhausted),
        };
        let [context, pc] = projection.outputs.as_slice() else {
            return Err("indirect path projection did not return context and PC".into());
        };
        if context.len() != 32 || pc.len() > 64 {
            return Ok(Resolution::Unsupported);
        }

        let mut queries = Queries::new(
            &projection.aig,
            self.limits.max_calls,
            self.limits.max_conflicts,
        )?;
        if !projection.exact {
            // A hole outside every represented path does not compromise exactness.
            // Charge proving that to the same budget as target enumeration.
            match queries.solve(&[projection.imprecise])? {
                Answer::Sat(_) => return Ok(Resolution::Unsupported),
                Answer::Unsat => {}
                Answer::Limit => return Ok(Resolution::BudgetExhausted),
            }
        }
        let mut targets = Vec::new();
        let mut exclude = [Lit::FALSE; 32 + 64];
        loop {
            match queries.solve(&[projection.guard])? {
                Answer::Sat(model) => {
                    if targets.len() == request.max_targets {
                        return Ok(Resolution::TargetLimit);
                    }
                    let (mode, ctx_bits) = read_and_block(&model, context, &mut exclude);
                    let (pc, pc_bits) = read_and_block(&model, pc, &mut exclude[ctx_bits..]);
                    targets.push(Address {
                        context: ContextId(mode as u32),
                        pc,
                    });
                    queries.add_clause(&exclude[..ctx_bits + pc_bits])?;
                }
                Answer::Unsat => {
                    targets.sort_unstable();
                    return Ok(Resolution::Complete(targets));
                }
                Answer::Limit => return Ok(Resolution::BudgetExhausted),
            }
        }
    }
}

impl IndirectResolver for PathSatResolver<'_> {
    fn proof_kind(&self) -> ResolverProofKind {
        ResolverProofKind::SatProjection
    }

    fn resolve(&mut self, request: IndirectRequest<'_>) -> Result<IndirectTargets, String> {
        match self.resolve_with_status(request)? {
            Resolution::Complete(targets) => Ok(IndirectTargets {
                targets,
                exhaustive: true,
            }),
            Resolution::Unsupported | Resolution::BudgetExhausted | Resolution::TargetLimit => {
                Ok(IndirectTargets::default())
            }
        }
    }
}

fn read_and_block(model: &Model, word: &[Lit], exclude: &mut [Lit]) -> (u64, usize) {
    let mut value = 0;
    let mut len = 0;
    for (index, &bit) in word.iter().enumerate() {
        let set = if let Some(value) = bit.as_const() {
            value
        } else {
            let set = model.get(bit);
            exclude[len] = if set { !bit } else { bit };
            len += 1;
            set
        };
        value |= u64::from(set) << index;
    }
    (value, len)
}
