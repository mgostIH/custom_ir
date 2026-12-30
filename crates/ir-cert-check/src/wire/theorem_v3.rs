//! v3r3: contract templates are part of the independent statement. Seed,
//! eigenvariables, openings, phase sequents and product are proof-only.
use super::theorem_v2::{self, Field};
use super::{Bounds, Reader, Writer};
use crate::call::{Application, Relation, ReturnProof, StackProof};
use crate::error::{ErrorLocation, Result};
use crate::induction::{
    ArmProof, Contract, ContractPlan, CutSample, Derivation, Entailment, Fact, Forall,
    Generalization, GhostUpdate, Inhabitation, Instance, PhaseProof, Predicate, ProductEdge,
    ProductGraph, ProductNode, Unsigned, WitnessKind,
};
use crate::machine::{Coverage, FaultProof, MachineContract, Ram, Slice};
use crate::monitor::{Absorbing, Consume, Finish, StreamAdvance, StreamMonitor, StreamPoint};
use crate::slr1::LratProfile;
use crate::theorem_v3::{Artifact, PROFILE, Problem};
use crate::{CheckerBudget, ErrorKind, Section, Sort};

#[derive(Default)]
pub(super) struct ProofTables {
    faults: Vec<FaultProof>,
    derivations: Vec<Derivation>,
    product: Option<ProductGraph>,
}

mod fields;

impl Field for Sort {
    fn put(&self, w: &mut Writer) -> Result<()> {
        w.sort(*self);
        Ok(())
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        r.sort(b.limits.max_width)
    }
}
impl Field for WitnessKind {
    fn put(&self, w: &mut Writer) -> Result<()> {
        w.0.push(match self {
            Self::Entry => 0,
            Self::GroundCut => 1,
            Self::SampledCut => 2,
        });
        Ok(())
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        match r.byte()? {
            0 => Ok(Self::Entry),
            1 => Ok(Self::GroundCut),
            2 => Ok(Self::SampledCut),
            _ => Err(r.at().malformed("unknown witness kind")),
        }
    }
}

impl Field for MachineContract {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.ram.put(w)?;
        self.responses.put(w)
    }

    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            ram: Option::get(r, b)?,
            responses: Vec::get(r, b)?,
        })
    }
}

impl Field for Ram {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.slices.put(w)?;
        self.post.put(w)
    }

    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            slices: Vec::get(r, b)?,
            post: Option::get(r, b)?,
        })
    }
}

impl Field for Slice {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.base.put(w)?;
        self.length.put(w)?;
        self.read.put(w)?;
        self.write.put(w)
    }

    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            base: r.expr()?,
            length: r.expr()?,
            read: bool::get(r, b)?,
            write: bool::get(r, b)?,
        })
    }
}

impl Field for FaultProof {
    fn put(&self, w: &mut Writer) -> Result<()> {
        w.0.push(match self.coverage {
            Coverage::Single => 0,
            Coverage::Union => 1,
            Coverage::Layout => 2,
        });
        self.safe.put(w)?;
        self.evidence.put(w)
    }

    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            coverage: match r.byte()? {
                0 => Coverage::Single,
                1 => Coverage::Union,
                2 => Coverage::Layout,
                _ => return Err(r.at().malformed("unknown RAM safety obligation")),
            },
            safe: r.expr()?,
            evidence: crate::theorem_v3::Evidence::get(r, b)?,
        })
    }
}

pub fn encode_problem(
    statement: &Problem,
    image_namespaces: &[u32],
    machines: &[MachineContract],
    contracts: &[Contract],
    profile: LratProfile,
) -> Result<Vec<u8>> {
    let mut w = Writer(vec![match profile {
        LratProfile::RupOnly => 0,
        LratProfile::RupRat => 1,
    }]);
    w.count(image_namespaces.len())?;
    for &id in image_namespaces {
        w.uint(id);
    }
    w.section(&statement.declarations, Writer::declaration)?;
    w.section(&statement.expressions, Writer::expression)?;
    statement.subjects.put(&mut w)?;
    statement.goal.put(&mut w)?;
    w.count(machines.len())?;
    for m in machines {
        m.put(&mut w)?;
    }
    w.count(contracts.len())?;
    for c in contracts {
        c.put(&mut w)?;
    }
    Ok(w.0)
}

pub fn encode(a: &Artifact) -> Result<Vec<u8>> {
    let mut w = Writer(PROFILE.as_bytes().to_vec());
    let t = &a.theorem;
    let statement = encode_problem(
        &t.problem,
        &a.image_namespaces,
        &a.machines,
        &a.contracts,
        a.lrat_profile,
    )?;
    w.count(statement.len())?;
    w.0.extend_from_slice(&statement);
    w.section(&a.proof_declarations, Writer::declaration)?;
    w.count(t.extension.len())?;
    for e in &t.extension {
        w.expression(e)?;
    }
    w.section(&t.contexts, Writer::context)?;
    w.section(&t.proofs, Writer::step)?;
    a.faults.put(&mut w)?;
    a.derivations.put(&mut w)?;
    a.product.put(&mut w)?;
    t.inductions.put(&mut w)?;
    t.equation.put(&mut w)?;
    Ok(w.0)
}

pub fn decode(bytes: &[u8], budget: &mut CheckerBudget) -> Result<Artifact> {
    packet(None, bytes, budget)
}

pub(crate) fn packet(
    expected: Option<&[u8]>,
    bytes: &[u8],
    b: &mut CheckerBudget,
) -> Result<Artifact> {
    let at = ErrorLocation::new(Section::Header);
    b.input(bytes.len(), at)?;
    let mut r = Reader {
        remaining: bytes,
        end: bytes.len(),
        location: at,
        bounds: Bounds::default(),
    };
    if r.take(PROFILE.len())? != PROFILE.as_bytes() {
        return Err(at.malformed("not a symbolic theorem-v3r3 proof"));
    }
    let n = r.count(1)?;
    let body = r.take(n)?;
    let at = ErrorLocation::new(Section::Statement);
    if expected.is_some_and(|x| x != body) {
        return Err(at.error(ErrorKind::ExpectedMismatch, "symbolic statement differs"));
    }
    let mut s = Reader {
        remaining: body,
        end: bytes.len() - r.remaining.len(),
        location: at,
        bounds: Bounds::default(),
    };
    let lrat_profile = match s.byte()? {
        0 => LratProfile::RupOnly,
        1 => LratProfile::RupRat,
        _ => return Err(at.malformed("unknown SLR1 profile")),
    };
    let image_namespaces = s.list(1, b.limits.max_work, b, Reader::uint)?;
    s.bounds.symbolic = true;
    let problem = theorem_v2::read_problem(&mut s, b)?;
    let machines = Vec::get(&mut s, b)?;
    let contracts = Vec::get(&mut s, b)?;
    s.finish()?;
    if image_namespaces.len() != problem.subjects.len() || machines.len() != problem.subjects.len()
    {
        return Err(at.malformed("one image namespace and machine contract required per subject"));
    }
    // All statement references were bounded before reading this suffix.
    r.bounds = s.bounds;
    let left = b.limits.max_declarations.min(u32::MAX as usize) - r.bounds.declarations;
    let proof_declarations = r.section(Section::Declarations, left, b, Reader::declaration)?;
    r.bounds.declarations += proof_declarations.len();
    let mut tables = ProofTables::default();
    let theorem = theorem_v2::read_proof(problem, r, b, Some(&mut tables))?;
    let ProofTables {
        faults,
        derivations,
        product,
    } = tables;
    if contracts.len() != derivations.len()
        || (!contracts.is_empty() && contracts.len() != machines.len())
    {
        return Err(at.malformed("incomplete symbolic contracts or derivations"));
    }
    Ok(Artifact {
        theorem,
        image_namespaces,
        machines,
        contracts,
        derivations,
        product,
        faults,
        lrat_profile,
        proof_declarations,
    })
}
