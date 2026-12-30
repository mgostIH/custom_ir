//! Local slice consequences. The only proof product is `guard => conclusion`.
//! Even the exact frame instance and the footprint inclusion are antecedents:
//! neither a layout declaration nor a source ID establishes a fact.

use super::{
    AttemptBudget, ContextId, Error, Goal, Layout, LiveExpr, ObligationId, Origin,
    PremiseOccurrenceId, QueryKind, Slice, Snapshot, Solver, Term, Terms, Universal, lemma, logic,
    memory::{Permission, RAM, expect},
    segment::{boolean, frame_at},
    telemetry,
};
use arch_common::MachineTarget;
use ir_core::ast::BlockId;
use sat_smt::{SolveResult, UnsatCert};

/// IDs identify occurrences in the enclosing VC, not expressions or labels.
/// `path` is the actual local guard, including any branch/direction condition.
#[derive(Clone, Copy, Debug)]
pub struct Scope<'a> {
    pub origin: Origin,
    pub state: ContextId,
    pub path: Term,
    pub source_fact_ids: &'a [PremiseOccurrenceId],
    pub proof_dependencies: &'a [ObligationId],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Access {
    Read,
    Write,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Coverage {
    /// A sufficient single-slice check, never a necessary condition.
    Span,
    /// Permission for every lane in the union, even across adjacent slices.
    Lanes,
}

/// `observed.ram()` is the pre-state. The physical universal must be the
/// actual frame for these arrays and this write set at the requested byte.
#[derive(Clone, Copy, Debug)]
pub struct Frame<'a> {
    pub observed: Slice,
    pub after: Term,
    pub address: Term,
    pub writes: &'a [Slice],
    pub fact: &'a Universal,
}

#[derive(Debug)]
pub enum Claim<'a> {
    Disjoint {
        observed: Slice,
        written: Slice,
        address: Term,
    },
    Frame(Frame<'a>),
    Callee {
        site: BlockId,
        frame: Frame<'a>,
        caller_writes: &'a [Slice],
    },
    Mapped {
        slice: Slice,
        offset: Term,
    },
    Lane {
        transfer: Slice,
        bytes: u16,
        lane: u16,
        access: Access,
        coverage: Coverage,
        layout: &'a Layout,
    },
    /// Prove preservation directly from the path and the actual array terms,
    /// e.g. a store chain with a separately established copy direction.
    Preserve {
        input: Slice,
        after: Term,
        offset: Term,
    },
    Immutable {
        input: Snapshot,
        after: Term,
        offset: Term,
        preservation: Option<&'a CheckedConsequence>,
    },
}

#[derive(Debug)]
pub enum Derivation {
    Disjoint(Slice),
    Frame(Box<[Slice]>),
    Callee {
        site: BlockId,
        writes: Box<[Slice]>,
        caller_writes: Box<[Slice]>,
    },
    Mapped,
    Lane {
        access: Access,
        coverage: Coverage,
        bytes: u16,
        permitted: Box<[Slice]>,
    },
    Preserve,
    Immutable {
        preservation: Option<LiveExpr>,
    },
}

/// Exact ingredients of the checked ground sequent, before conjunction
/// folding. `slice` retains the base, length and pre-state array; `address`
/// is always physical bv64. A physical frame uses a bv64 offset too.
#[derive(Debug)]
pub struct Provenance {
    pub derivation: Derivation,
    pub origin: Origin,
    pub state: ContextId,
    pub source_fact_ids: Box<[PremiseOccurrenceId]>,
    pub proof_dependencies: Box<[ObligationId]>,
    pub target: MachineTarget,
    pub slice: Slice,
    pub after: Term,
    pub pointer_width: u32,
    pub offset: Term,
    pub address: Term,
    pub index_substitution: Option<(Term, Term)>,
    pub path: Term,
    pub side_conditions: Box<[Term]>,
    pub guard: Term,
    pub conclusion: Term,
    /// The two unasserted assumptions used for independent replay.
    pub refutation: [Term; 2],
}

#[derive(Debug)]
pub struct CheckedConsequence {
    consequence: LiveExpr,
    provenance: Provenance,
    certificate: UnsatCert,
}

impl CheckedConsequence {
    pub fn consequence(&self) -> LiveExpr {
        self.consequence
    }

    pub fn provenance(&self, s: &Terms) -> Result<&Provenance, Error> {
        self.consequence.term(s)?;
        Ok(&self.provenance)
    }

    pub fn certificate(&self) -> &UnsatCert {
        &self.certificate
    }
}

fn compatible(s: &Terms, span: Slice, others: &[Slice]) -> Result<(), Error> {
    for &other in others {
        other.check(s)?;
        if other.target() != span.target() {
            return Err(Error::AbiMismatch);
        }
    }
    Ok(())
}

fn separate(s: &mut Terms, observed: Slice, written: Slice) -> Result<Term, Error> {
    let disjoint = observed.disjoint(s, written)?;
    if s.bool_value(disjoint) == Some(false) {
        return Err(Error::Unsupported("no disjoint slice shortcut".into()));
    }
    Ok(disjoint)
}

fn same_byte(s: &mut Terms, before: Term, after: Term, address: Term) -> Result<Term, Error> {
    expect(s, after, RAM)?;
    let old = s.select(before, address);
    let new = s.select(after, address);
    Ok(s.eq(old, new))
}

struct Ground {
    derivation: Derivation,
    slice: Slice,
    after: Term,
    offset: Term,
    address: Term,
    substitution: Option<(Term, Term)>,
    conditions: Vec<Term>,
    conclusion: Term,
}

impl Frame<'_> {
    fn ground(self, s: &mut Terms, call: Option<(BlockId, &[Slice])>) -> Result<Ground, Error> {
        let Self {
            observed,
            after,
            address,
            writes,
            fact,
        } = self;
        let (_, offset, _) = observed.coordinates(s, address)?;
        compatible(s, observed, writes)?;
        let allowed = Layout::covers(s, writes, address)?;
        let expected = frame_at(s, observed.ram(), after, address, allowed)?;
        fact.independent(s, &[address])?;
        let (_, instance) = fact.instance(s, address)?;
        if fact.bounds().1.is_some() || instance != expected {
            return Err(Error::InvalidContext);
        }
        let mut conditions = vec![observed.contains(s, address)?, instance];
        let derivation = if let Some((site, caller_writes)) = call {
            if fact.label() != Universal::call_label(site, Universal::FRAME_LABEL) {
                return Err(Error::InvalidContext);
            }
            compatible(s, observed, caller_writes)?;
            let caller = Layout::covers(s, caller_writes, address)?;
            // Exactly the caller's inclusion obligation instantiated at j.
            conditions.push(s.implies(allowed, caller));
            conditions.push(s.not(caller));
            Derivation::Callee {
                site,
                writes: writes.into(),
                caller_writes: caller_writes.into(),
            }
        } else {
            if fact.label() != Universal::FRAME_LABEL {
                return Err(Error::InvalidContext);
            }
            for &written in writes {
                conditions.push(separate(s, observed, written)?);
            }
            Derivation::Frame(writes.into())
        };
        Ok(Ground {
            derivation,
            slice: observed,
            after,
            offset,
            address,
            substitution: Some((fact.binder(), address)),
            conditions,
            conclusion: same_byte(s, observed.ram(), after, address)?,
        })
    }
}

impl Claim<'_> {
    fn ground(self, s: &mut Terms, scope: Scope<'_>) -> Result<Ground, Error> {
        match self {
            Self::Frame(frame) => frame.ground(s, None),
            Self::Callee {
                site,
                frame,
                caller_writes,
            } => frame.ground(s, Some((site, caller_writes))),
            Self::Disjoint {
                observed,
                written,
                address,
            } => {
                let (_, offset, _) = observed.coordinates(s, address)?;
                let apart = separate(s, observed, written)?;
                let inside = observed.contains(s, address)?;
                let hit = written.contains(s, address)?;
                Ok(Ground {
                    derivation: Derivation::Disjoint(written),
                    slice: observed,
                    after: observed.ram(),
                    offset,
                    address,
                    substitution: None,
                    conditions: vec![apart, inside],
                    conclusion: s.not(hit),
                })
            }
            Self::Mapped { slice, offset } => {
                let address = slice.address(s, offset)?;
                let inside = s.bvult(offset, slice.length());
                // Compare native pointer addition to mathematical addition,
                // including the carry bit even on a bv64 target.
                let extra = 65 - s.width(offset);
                let base = s.zext(slice.base(), extra);
                let delta = s.zext(offset, extra);
                let sum = s.bvadd(base, delta);
                let physical = s.zext(address, 1);
                let exact = s.eq(sum, physical);
                let flat = s.extract(sum, 63, 0);
                let native_byte = s.select(slice.ram(), address);
                let flat_byte = s.select(slice.ram(), flat);
                let same = s.eq(native_byte, flat_byte);
                let member = slice.contains(s, address)?;
                Ok(Ground {
                    derivation: Derivation::Mapped,
                    slice,
                    after: slice.ram(),
                    offset,
                    address,
                    substitution: None,
                    conditions: vec![slice.valid(), inside],
                    conclusion: s.and(&[exact, member, same]),
                })
            }
            Self::Lane {
                transfer,
                bytes,
                lane,
                access,
                coverage,
                layout,
            } => {
                transfer.check(s)?;
                if lane >= bytes {
                    return Err(Error::InvalidTerm);
                }
                let permission = Permission {
                    address: transfer.base(),
                    bytes,
                    write: access == Access::Write,
                };
                let permitted = permission.spans(layout);
                compatible(s, transfer, permitted)?;
                let width = s.width(transfer.base());
                let size = s.bv_u64(u64::from(bytes), width);
                let length = s.eq(transfer.length(), size);
                let offset = s.bv_u64(u64::from(lane), width);
                let address = transfer.address(s, offset)?;
                let covered = match coverage {
                    Coverage::Span => permission.allowed(s, layout)?,
                    Coverage::Lanes => {
                        let failed = permission.failed_lanes(s, layout)?;
                        let any = s.or(&failed);
                        s.not(any)
                    }
                };
                Ok(Ground {
                    derivation: Derivation::Lane {
                        access,
                        coverage,
                        bytes,
                        permitted: permitted.into(),
                    },
                    slice: transfer,
                    after: transfer.ram(),
                    offset,
                    address,
                    substitution: None,
                    conditions: vec![transfer.valid(), length, covered],
                    conclusion: Layout::covers(s, permitted, address)?,
                })
            }
            Self::Preserve {
                input,
                after,
                offset,
            } => {
                let address = input.address(s, offset)?;
                let inside = s.bvult(offset, input.length());
                Ok(Ground {
                    derivation: Derivation::Preserve,
                    slice: input,
                    after,
                    offset,
                    address,
                    substitution: None,
                    conditions: vec![input.valid(), inside],
                    conclusion: same_byte(s, input.ram(), after, address)?,
                })
            }
            Self::Immutable {
                input,
                after,
                offset,
                preservation,
            } => {
                let input = input.slice();
                let mut read = Self::Preserve {
                    input,
                    after,
                    offset,
                }
                .ground(s, scope)?;
                if let Some(proof) = preservation {
                    let p = proof.provenance(s)?;
                    if !matches!(
                        p.derivation,
                        Derivation::Frame(_) | Derivation::Callee { .. } | Derivation::Preserve
                    ) || p.origin != scope.origin
                        || p.state != scope.state
                        || p.target != input.target()
                        || p.slice.ram() != input.ram()
                        || p.after != after
                        || p.address != read.address
                        || !p
                            .source_fact_ids
                            .iter()
                            .all(|id| scope.source_fact_ids.contains(id))
                        || !p
                            .proof_dependencies
                            .iter()
                            .all(|id| scope.proof_dependencies.contains(id))
                    {
                        return Err(Error::InvalidContext);
                    }
                    // Carry the entire old path, not just the equality or the
                    // tautology (old_path => equality), into the new guard.
                    read.conditions.push(p.guard);
                } else if after != input.ram() {
                    return Err(Error::InvalidContext);
                }
                read.derivation = Derivation::Immutable {
                    preservation: preservation.map(CheckedConsequence::consequence),
                };
                Ok(read)
            }
        }
    }

    /// Check the exact guarded negation in a clean solver. In particular no
    /// existing assertions, disjointness declarations or witnesses are used.
    pub fn prove(
        self,
        s: &mut Solver,
        budget: &mut AttemptBudget,
        scope: Scope<'_>,
    ) -> Result<CheckedConsequence, Error> {
        lemma::reserve(s, budget, 0)?;
        boolean(s, scope.path)?;
        if scope
            .source_fact_ids
            .iter()
            .any(|id| id.0 != scope.state.arena)
            || scope
                .proof_dependencies
                .iter()
                .any(|id| id.0 != scope.state.arena)
            || !scope
                .source_fact_ids
                .is_sorted_by(|a, b| a.index() < b.index())
            || !scope
                .proof_dependencies
                .is_sorted_by(|a, b| a.index() < b.index())
        {
            return Err(Error::InvalidContext);
        }
        budget.with_node_batch(s, |s, budget| {
            let g = self.ground(s, scope)?;
            logic::validate(s, &[scope.path, g.conclusion], None)?;
            logic::validate(s, &g.conditions, None)?;
            let conditions = s.and(&g.conditions);
            let guard = s.and2(scope.path, conditions);
            let consequence = s.implies(guard, g.conclusion);
            let refutation = [guard, s.not(g.conclusion)];
            telemetry::kind(QueryKind::Lemma);
            let certificate = match budget.query(s, &refutation)? {
                SolveResult::Unsat(proof) => proof,
                SolveResult::Unknown(reason) => return Err(Error::Solver(reason)),
                SolveResult::Sat(_) => {
                    return Err(Error::Refuted {
                        from: scope.origin,
                        goal: Goal::Frame,
                    });
                }
            };
            Ok(CheckedConsequence {
                consequence: LiveExpr::new(s, consequence),
                certificate,
                provenance: Provenance {
                    derivation: g.derivation,
                    origin: scope.origin,
                    state: scope.state,
                    source_fact_ids: scope.source_fact_ids.into(),
                    proof_dependencies: scope.proof_dependencies.into(),
                    target: g.slice.target(),
                    slice: g.slice,
                    after: g.after,
                    pointer_width: s.width(g.slice.base()),
                    offset: g.offset,
                    address: g.address,
                    index_substitution: g.substitution,
                    path: scope.path,
                    side_conditions: g.conditions.into(),
                    guard,
                    conclusion: g.conclusion,
                    refutation,
                },
            })
        })?
    }
}
