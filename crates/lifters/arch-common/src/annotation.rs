//! Machine facts indexed by sites in the lifted body, not executable IR operations.
use std::collections::BTreeMap;

use ir_core::{ast::{ValueId, Width}, provenance::Site};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MachineAnnotation {
    /// This division is protected by a machine check for a zero divisor.
    /// Operands are SSA bindings in the original body at the annotated division site.
    DivisionCheck {
        signed: bool,
        divisor: ValueId,
        dividend: Option<ValueId>,
        width: Width,
    },
}

pub type Annotations = BTreeMap<Site, Vec<MachineAnnotation>>;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Lifted;
    use ir_core::{ast::BlockId, provenance::{Address, SourceInst}, text::parse};

    #[test]
    fn attaching_machine_facts_keeps_the_lifted_artifact_intact() -> Result<(), String> {
        let function = parse("fn @div(%n:bv32, %d:bv32) -> (bv32) { entry: %q:bv32 = sdiv %n, %d\n ret %q }")?;
        let site = Site::Inst(BlockId(0), 0);
        let provenance = [(site, [SourceInst {
            address: Address { context: ir_core::ast::ContextId(1), pc: 0x1000 },
            bytes: Box::new([1, 2, 3, 4]),
        }].into())].into();
        let lifted = Lifted::new(function, provenance, 4);
        assert!(lifted.annotations.is_empty());
        let fact = MachineAnnotation::DivisionCheck {
            signed: true, divisor: lifted.function.params[1].id,
            dividend: Some(lifted.function.params[0].id), width: Width::B32,
        };
        let annotated = lifted.clone().with_annotations([(site, vec![fact.clone()])].into());
        assert_eq!(annotated.function, lifted.function);
        assert_eq!(annotated.provenance, lifted.provenance);
        assert_eq!(annotated.annotations[&site], [fact]);
        Ok(())
    }
}
