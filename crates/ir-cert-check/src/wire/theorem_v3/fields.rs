//! Ordered v3r3 record layouts. Every nested count, term, declaration and
//! proof reference goes through the same bounded Field decoder as v2.
use super::*;

impl Field for ProofTables {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.faults.put(w)?;
        self.derivations.put(w)?;
        self.product.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            faults: Field::get(r, b)?,
            derivations: Field::get(r, b)?,
            product: Field::get(r, b)?,
        })
    }
}

impl Field for Contract {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.plan.put(w)?;
        self.updates.put(w)?;
        self.relation.put(w)?;
        self.stream.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            plan: Field::get(r, b)?,
            updates: Field::get(r, b)?,
            relation: Field::get(r, b)?,
            stream: Field::get(r, b)?,
        })
    }
}

impl Field for ContractPlan {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.requested.put(w)?;
        self.required.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            requested: Field::get(r, b)?,
            required: Field::get(r, b)?,
        })
    }
}

impl Field for Predicate {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.scalar.put(w)?;
        self.universal.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            scalar: Field::get(r, b)?,
            universal: Field::get(r, b)?,
        })
    }
}

impl Field for Forall {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.index_sort.put(w)?;
        self.binder.put(w)?;
        self.guard.put(w)?;
        self.body.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            index_sort: Field::get(r, b)?,
            binder: Field::get(r, b)?,
            guard: Field::get(r, b)?,
            body: Field::get(r, b)?,
        })
    }
}

impl Field for GhostUpdate {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.block.put(w)?;
        self.ordinal.put(w)?;
        self.slot.put(w)?;
        self.parameters.put(w)?;
        self.value.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            block: Field::get(r, b)?,
            ordinal: Field::get(r, b)?,
            slot: Field::get(r, b)?,
            parameters: Field::get(r, b)?,
            value: Field::get(r, b)?,
        })
    }
}

impl Field for Relation {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.registers.put(w)?;
        self.ram.put(w)?;
        self.exports.put(w)?;
        self.ensures.put(w)?;
        self.frame.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            registers: Field::get(r, b)?,
            ram: Field::get(r, b)?,
            exports: Field::get(r, b)?,
            ensures: Field::get(r, b)?,
            frame: Field::get(r, b)?,
        })
    }
}

impl Field for StreamMonitor {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.entry_snapshot.put(w)?;
        self.base.put(w)?;
        self.length.put(w)?;
        self.initial.put(w)?;
        self.state.put(w)?;
        self.byte.put(w)?;
        self.step.put(w)?;
        self.observe.put(w)?;
        self.result.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            entry_snapshot: Field::get(r, b)?,
            base: Field::get(r, b)?,
            length: Field::get(r, b)?,
            initial: Field::get(r, b)?,
            state: Field::get(r, b)?,
            byte: Field::get(r, b)?,
            step: Field::get(r, b)?,
            observe: Field::get(r, b)?,
            result: Field::get(r, b)?,
        })
    }
}

impl Field for Fact {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.term.put(w)?;
        self.evidence.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            term: Field::get(r, b)?,
            evidence: Field::get(r, b)?,
        })
    }
}

impl Field for Instance {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.premise.put(w)?;
        self.index.put(w)?;
        self.implication.put(w)?;
        self.guard.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            premise: Field::get(r, b)?,
            index: Field::get(r, b)?,
            implication: Field::get(r, b)?,
            guard: Field::get(r, b)?,
        })
    }
}

impl Field for Generalization {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.eigen.put(w)?;
        self.guard.put(w)?;
        self.instances.put(w)?;
        self.body.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            eigen: Field::get(r, b)?,
            guard: Field::get(r, b)?,
            instances: Field::get(r, b)?,
            body: Field::get(r, b)?,
        })
    }
}

impl Field for Entailment {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.scalar.put(w)?;
        self.universal.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            scalar: Field::get(r, b)?,
            universal: Field::get(r, b)?,
        })
    }
}

impl Field for Inhabitation {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.kind.put(w)?;
        self.seed.put(w)?;
        self.scalar.put(w)?;
        self.requested.put(w)?;
        self.instances.put(w)?;
        self.required.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            kind: Field::get(r, b)?,
            seed: Field::get(r, b)?,
            scalar: Field::get(r, b)?,
            requested: Field::get(r, b)?,
            instances: Field::get(r, b)?,
            required: Field::get(r, b)?,
        })
    }
}

impl Field for CutSample {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.kind.put(w)?;
        self.assignment.put(w)?;
        self.instances.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            kind: Field::get(r, b)?,
            assignment: Field::get(r, b)?,
            instances: Field::get(r, b)?,
        })
    }
}

impl Field for Derivation {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.inhabitation.put(w)?;
        self.phases.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            inhabitation: Field::get(r, b)?,
            phases: Field::get(r, b)?,
        })
    }
}

impl Field for PhaseProof {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.universal.put(w)?;
        self.instances.put(w)?;
        self.sample.put(w)?;
        self.rank.put(w)?;
        self.stream.put(w)?;
        self.arms.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            universal: Field::get(r, b)?,
            instances: Field::get(r, b)?,
            sample: Field::get(r, b)?,
            rank: Field::get(r, b)?,
            stream: Field::get(r, b)?,
            arms: Field::get(r, b)?,
        })
    }
}

impl Field for ArmProof {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.universal.put(w)?;
        self.call.put(w)?;
        self.returned.put(w)?;
        self.ensures.put(w)?;
        self.frame.put(w)?;
        self.rank.put(w)?;
        self.stream.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            universal: Field::get(r, b)?,
            call: Field::get(r, b)?,
            returned: Field::get(r, b)?,
            ensures: Field::get(r, b)?,
            frame: Field::get(r, b)?,
            rank: Field::get(r, b)?,
            stream: Field::get(r, b)?,
        })
    }
}

impl Field for StackProof {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.token.put(w)?;
        self.valid.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            token: Field::get(r, b)?,
            valid: Field::get(r, b)?,
        })
    }
}

impl Field for ReturnProof {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.stack.put(w)?;
        self.restored.put(w)?;
        self.preserved.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            stack: Field::get(r, b)?,
            restored: Field::get(r, b)?,
            preserved: Field::get(r, b)?,
        })
    }
}

impl Field for Application {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.requested.put(w)?;
        self.slices.put(w)?;
        self.footprint.put(w)?;
        self.stack.put(w)?;
        self.resume.put(w)?;
        self.restored.put(w)?;
        self.preserved.put(w)?;
        self.ensures.put(w)?;
        self.instances.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            requested: Field::get(r, b)?,
            slices: Field::get(r, b)?,
            footprint: Field::get(r, b)?,
            stack: Field::get(r, b)?,
            resume: Field::get(r, b)?,
            restored: Field::get(r, b)?,
            preserved: Field::get(r, b)?,
            ensures: Field::get(r, b)?,
            instances: Field::get(r, b)?,
        })
    }
}

impl Field for Unsigned {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.value.put(w)?;
        self.nonnegative.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            value: Field::get(r, b)?,
            nonnegative: Field::get(r, b)?,
        })
    }
}

impl Field for ProductGraph {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.nodes.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            nodes: Field::get(r, b)?,
        })
    }
}

impl Field for ProductNode {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.left.put(w)?;
        self.right.put(w)?;
        self.cut.put(w)?;
        self.movement.put(w)?;
        self.rank.put(w)?;
        self.edges.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            left: Field::get(r, b)?,
            right: Field::get(r, b)?,
            cut: Field::get(r, b)?,
            movement: Field::get(r, b)?,
            rank: Field::get(r, b)?,
            edges: Field::get(r, b)?,
        })
    }
}

impl Field for ProductEdge {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.target.put(w)?;
        self.rank.put(w)?;
        self.descent.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            target: Field::get(r, b)?,
            rank: Field::get(r, b)?,
            descent: Field::get(r, b)?,
        })
    }
}

impl Field for StreamPoint {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.cursor.put(w)?;
        self.state.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            cursor: Field::get(r, b)?,
            state: Field::get(r, b)?,
        })
    }
}

impl Field for Consume {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.actual.put(w)?;
        self.snapshot_byte.put(w)?;
        self.equal.put(w)?;
        self.next.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            actual: Field::get(r, b)?,
            snapshot_byte: Field::get(r, b)?,
            equal: Field::get(r, b)?,
            next: Field::get(r, b)?,
        })
    }
}

impl Field for Absorbing {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.byte.put(w)?;
        self.next.put(w)?;
        self.fixed.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            byte: Field::get(r, b)?,
            next: Field::get(r, b)?,
            fixed: Field::get(r, b)?,
        })
    }
}

impl Field for Finish {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.absorbing.put(w)?;
        self.consumed.put(w)?;
        self.observe.put(w)?;
        self.result.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            absorbing: Field::get(r, b)?,
            consumed: Field::get(r, b)?,
            observe: Field::get(r, b)?,
            result: Field::get(r, b)?,
        })
    }
}

impl Field for StreamAdvance {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.consume.put(w)?;
        self.cursor.put(w)?;
        self.bounds.put(w)?;
        self.finish.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            consume: Field::get(r, b)?,
            cursor: Field::get(r, b)?,
            bounds: Field::get(r, b)?,
            finish: Field::get(r, b)?,
        })
    }
}
