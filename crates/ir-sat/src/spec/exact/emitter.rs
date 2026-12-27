//! Bounded integer SysV leaves. The original, lossless machine body must execute
//! an authentic near RET. Its only memory operation is the return-token load;
//! the spec is pure. Thus the two final memories are extensionally identical
//! for *every* entry memory, without introducing any RAM difference witness.
//! The exact miter checks successful coverage, RAX and nonvolatile registers.

use crate::{
    receipt::{self, ExactMethod, MachineKind, Program},
    spec::{
        self, Byte, Contract, Counterexample, DifferentialOptions, ExactLimits, Observations,
        Output, Source, Verdict, WordInit,
    },
};
use arch_common::{abi::SYSV, registers::x86};
use ir_core::{
    ast::{Bits, BlockId, Function, Op, Term, Width},
    provenance::Site,
};

/// Maximum size of the entire frozen fetch window, including any padding.
pub const MAX_EMITTED_BYTES: usize = 256;
/// Maximum number of concrete invocations per differential check.
pub const MAX_EMITTER_CASES: usize = 4096;
const MAX_BLOCKS: usize = 512;
const RETURN_BYTES: usize = 8;

/// Sampling never authorizes an exact verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EmitterCheck {
    Exact,
    Differential { cases: usize },
}

/// A solver result, not a machine receipt. The fetch premise is bound by the
/// snapshot owner, never discharged by this miter.
#[derive(Debug)]
pub enum EmitterOutcome {
    Conditional {
        method: ExactMethod,
    },
    DifferentialPassed {
        cases: usize,
    },
    /// Both observations were reproduced by the interpreter on the original bodies.
    Counterexample(Box<Counterexample>),
}

/// An ephemeral, register-only subject. Neither the program nor an unscoped
/// verification certificate escapes through the result.
pub struct Leaf {
    program: Program,
}

impl Leaf {
    pub fn new(program: Program) -> Result<Self, String> {
        if program.machine() != MachineKind::X86SysVElf64
            || program.lift_policy() != Default::default()
        {
            return Err("emitted leaf requires lossless x86-64 SysV lifting".into());
        }
        let machine = program
            .machine_body()
            .ok_or("emitted leaf requires decoded machine bytes")?;
        if machine.mapped_len > MAX_EMITTED_BYTES as u64 {
            return Err("emitted fetch window exceeds the leaf byte limit".into());
        }
        let body = program.original().function();
        let mut returns = 0;
        for (i, block) in body.blocks.iter().enumerate() {
            let at = BlockId(i as u32);
            match block.term {
                Term::Call { .. } => return Err("emitted leaf cannot call another routine".into()),
                Term::IndirectJump { .. } if machine.ordinary_ret(Site::Term(at)) => returns += 1,
                Term::IndirectJump { .. } | Term::Return(_) => {
                    return Err("emitted leaf transfer is not an ordinary near RET".into());
                }
                Term::TrapExit(_) | Term::Jump(_) | Term::BranchIf { .. } => {}
            }
            for (j, inst) in block.insts.iter().enumerate() {
                match inst.op {
                    Op::ReadMem(_) if machine.ordinary_ret(Site::Inst(at, j)) => {}
                    Op::WriteMem(_) => {
                        return Err("emitted leaf cannot store or modify code".into());
                    }
                    Op::ReadMem(_) => return Err("emitted leaf cannot load data".into()),
                    Op::ReadReg(..)
                    | Op::WriteReg(..)
                    | Op::Trap(_)
                    | Op::ReadInput(0, Width::B16) => {}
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
                    Op::ReadInput(..)
                    | Op::Observe(_)
                    | Op::Havoc(_)
                    | Op::Fp(_)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..)
                    | Op::Barrier(_) => {
                        return Err("unsupported emitted leaf effect".into());
                    }
                }
            }
        }
        if returns == 0 {
            return Err("emitted leaf has no ordinary near RET".into());
        }
        Ok(Self { program })
    }

    fn contract(&self, spec: &Function) -> Result<Contract, String> {
        if spec.params.len() > SYSV.args.len()
            || spec.params.iter().any(|p| p.width != Width::B64)
            || spec.returns != [Width::B64]
        {
            return Err("SysV leaf spec requires 0..=6 bv64 parameters and one bv64 return".into());
        }
        if spec.blocks.len() > MAX_BLOCKS
            || spec.blocks.iter().map(|b| b.insts.len()).sum::<usize>() > 2048
        {
            return Err("emitted leaf spec exceeds the local IR budget".into());
        }
        // Validate edge and argument geometry before traversing the user-supplied CFG.
        ir_core::verify::verify(spec)?;
        spec::pure_acyclic(spec)?;
        let args = &SYSV.args[..spec.params.len()];
        let rax = SYSV.results[0];
        let mut contract = Contract {
            registers: args
                .iter()
                .copied()
                .chain([rax])
                .map(|r| (r, WordInit::Full(Width::B64)))
                .collect(),
            spec_args: args.iter().copied().map(Source::Register).collect(),
            outputs: vec![(Output::Register(rax), Output::Return(0))],
            ..Contract::default()
        };
        // Supplies the symbolic stack, ABI congruence, valid live return token,
        // all other read registers, and preservation of written nonvolatiles.
        receipt::bind_machine(&self.program, &mut contract, RETURN_BYTES)?;
        // SysV psABI requires DF = 0 on function entry and exit.
        contract
            .registers
            .insert(x86::DF, WordInit::Fixed(Bits::from_u64(Width::B1, 0)));
        if !contract.preserved.contains(&x86::DF) {
            contract.preserved.push(x86::DF);
        }
        Ok(contract)
    }

    pub fn check(&self, spec: &Function, check: EmitterCheck) -> Result<EmitterOutcome, String> {
        let mut contract = self.contract(spec)?;
        let binary = self.program.original().function();
        let verdict = match check {
            EmitterCheck::Exact => spec::exact(
                binary,
                spec,
                &contract,
                ExactLimits {
                    max_blocks: MAX_BLOCKS,
                    max_bytes: RETURN_BYTES,
                    ..ExactLimits::default()
                },
            )?,
            EmitterCheck::Differential { cases } => {
                if !(1..=MAX_EMITTER_CASES).contains(&cases) {
                    return Err(format!(
                        "expected 1..={MAX_EMITTER_CASES} differential cases"
                    ));
                }
                // Random bv64s rarely form valid call frames. Sample a congruent
                // stack and lower canonical return PCs only; exact() never uses
                // these restrictions. The spec cannot observe the stack slot.
                contract.registers.insert(
                    x86::RSP,
                    WordInit::Fixed(Bits::from_u64(Width::B64, 0x7fff_fff8)),
                );
                let slot = &mut contract.regions[0].bytes;
                slot[5].free = 0x7f;
                slot[6..].fill(Byte::fixed(0));
                spec::differential(
                    binary,
                    spec,
                    &contract,
                    DifferentialOptions {
                        cases,
                        block_budget: MAX_BLOCKS as u64,
                        ..DifferentialOptions::default()
                    },
                )?
            }
        };
        match verdict {
            Verdict::ProvedEquivalent { certificate } => Ok(EmitterOutcome::Conditional {
                method: (&certificate).into(),
            }),
            Verdict::DifferentialPassed { cases, .. } => {
                Ok(EmitterOutcome::DifferentialPassed { cases })
            }
            Verdict::Counterexample(witness) => Ok(EmitterOutcome::Counterexample(witness)),
            Verdict::ProvedPartial { .. } | Verdict::InvariantFailed(_) => {
                Err("incomplete emitted leaf proof".into())
            }
        }
    }

    /// Check the full witness against the unrestricted ABI contract, including
    /// the dynamic undefined-flag choice tape and both original observations.
    pub fn replay(
        &self,
        spec: &Function,
        witness: &Counterexample,
    ) -> Result<(Observations, Observations), String> {
        let outputs = spec::replay_with_choices(
            self.program.original().function(),
            spec,
            &self.contract(spec)?,
            &witness.inputs,
            MAX_BLOCKS as u64,
            &witness.undef_flags,
        )?;
        if outputs.0 == outputs.1
            || outputs.0 != witness.binary_outputs
            || outputs.1 != witness.spec_outputs
        {
            return Err("emitted leaf witness did not reproduce the recorded difference".into());
        }
        Ok(outputs)
    }
}
