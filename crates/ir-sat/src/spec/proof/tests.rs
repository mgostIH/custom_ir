use super::*;

// A fresh CDCL run of these small formulas produces DRUP (the RUP subset of text DRAT).
// Replay it from the serialized formula without using the AIG, solver, or its models.
fn read_dimacs(input: &[u8]) -> Result<(usize, Vec<Vec<i32>>), String> {
    let mut lines = str::from_utf8(input).map_err(|e| e.to_string())?.lines();
    let mut header = lines.next().ok_or("missing DIMACS header")?.split_whitespace();
    if header.next() != Some("p") || header.next() != Some("cnf") {
        return Err("invalid DIMACS header".into());
    }
    let mut number = || -> Result<usize, String> {
        header.next().ok_or("missing DIMACS count")?.parse().map_err(|_| "invalid DIMACS count".into())
    };
    let (variables, count) = (number()?, number()?);
    if header.next().is_some() || variables > i32::MAX as usize {
        return Err("invalid DIMACS header".into());
    }
    let clauses = lines.map(|line| read_clause(line, variables)).collect::<Result<Vec<_>, _>>()?;
    if clauses.len() != count {
        return Err("incorrect DIMACS clause count".into());
    }
    Ok((variables, clauses))
}

fn read_clause(line: &str, variables: usize) -> Result<Vec<i32>, String> {
    let mut clause = line.split_whitespace().map(str::parse::<i32>)
        .collect::<Result<Vec<_>, _>>().map_err(|e| e.to_string())?;
    if clause.pop() != Some(0) || clause.iter().any(|lit| *lit == 0 || lit.unsigned_abs() as usize > variables) {
        return Err("invalid clause".into());
    }
    clause.sort_unstable();
    clause.dedup();
    Ok(clause)
}

fn rup(variables: usize, clauses: &[Vec<i32>], candidate: &[i32]) -> bool {
    let mut values = vec![0; variables + 1];
    for &lit in candidate {
        let slot = &mut values[lit.unsigned_abs() as usize];
        if *slot == lit.signum() {
            return true;
        }
        *slot = -lit.signum();
    }
    loop {
        let mut changed = false;
        'next_clause: for clause in clauses {
            let (mut unassigned, mut unit) = (0, 0);
            for &lit in clause {
                let value = values[lit.unsigned_abs() as usize];
                if value == lit.signum() {
                    continue 'next_clause;
                }
                if value == 0 {
                    unassigned += 1;
                    unit = lit;
                }
            }
            if unassigned == 0 {
                return true;
            }
            if unassigned == 1 {
                values[unit.unsigned_abs() as usize] = unit.signum();
                changed = true;
            }
        }
        if !changed {
            return false;
        }
    }
}

fn replay_drup(variables: usize, mut clauses: Vec<Vec<i32>>, proof: &[u8]) -> Result<(), String> {
    let mut empty = false;
    for line in str::from_utf8(proof).map_err(|e| e.to_string())?.lines() {
        if let Some(deletion) = line.strip_prefix("d ") {
            let clause = read_clause(deletion, variables)?;
            let index = clauses.iter().position(|old| *old == clause).ok_or("unknown deletion")?;
            clauses.swap_remove(index);
        } else {
            let clause = read_clause(line, variables)?;
            if !rup(variables, &clauses, &clause) {
                return Err(format!("not RUP: {line}"));
            }
            empty |= clause.is_empty();
            clauses.push(clause);
        }
    }
    if !empty {
        return Err("proof did not derive the empty clause".into());
    }
    Ok(())
}

fn miter() -> (Aig, [Lit; 2]) {
    let mut aig = Aig::default();
    let (x, y) = (aig.input(), aig.input());
    let xor = aig.xor(x, y);
    let either = aig.or(x, y);
    let both = aig.and(x, y);
    let alternative = aig.and(either, !both);
    (aig, [xor, !alternative])
}

#[test]
fn nontrivial_miter_replays_offline() -> Result<(), String> {
    let (aig, assertions) = miter();
    let Certified::Unsat(proof) = query(&aig, &assertions, 1_000_000)? else {
        return Err("equivalent Boolean expressions produced SAT".into());
    };
    let (variables, mut clauses) = read_dimacs(&proof.dimacs)?;
    assert!(!rup(variables, &clauses, &[]), "miter should require learning");
    replay_drup(variables, clauses.clone(), &proof.drat)?;
    assert!(replay_drup(variables, clauses.clone(), b"0\n").is_err());

    let last = clauses.last_mut().ok_or("missing last assertion")?;
    assert_eq!(last.len(), 1);
    last[0] = -last[0]; // A correct proof cannot certify the now-satisfiable formula.
    assert!(replay_drup(variables, clauses, &proof.drat).is_err());
    let matching = [assertions[0], !assertions[1]];
    let Certified::Sat(model) = query(&aig, &matching, 1_000_000)? else {
        return Err("matching assertions should be SAT".into());
    };
    assert!(matching.into_iter().all(|literal| model.get(literal)));
    Ok(())
}

#[test]
fn folded_false_assertion_is_a_real_empty_clause() -> Result<(), String> {
    let Certified::Unsat(proof) = query(&Aig::default(), &[Lit::TRUE, Lit::FALSE], 1_000_000)? else {
        return Err("false assertion produced SAT".into());
    };
    assert_eq!(proof.dimacs, b"p cnf 0 1\n0\n");
    let (variables, clauses) = read_dimacs(&proof.dimacs)?;
    replay_drup(variables, clauses, &proof.drat)
}

#[test]
fn resource_exhaustion_is_not_a_certificate() {
    let (aig, assertions) = miter();
    assert_eq!(query(&aig, &assertions, 1).err().as_deref(), Some("SAT proof query tick limit exhausted"));

    let mut aig = Aig::bounded(0);
    let _ = aig.input();
    assert_eq!(query(&aig, &[Lit::FALSE], 1_000_000).err().as_deref(), Some("AIG construction budget exhausted"));
}

#[test]
fn proof_flush_error_is_not_a_certificate() -> Result<(), String> {
    struct FailsFlush;
    impl Write for FailsFlush {
        fn write(&mut self, data: &[u8]) -> io::Result<usize> {
            Ok(data.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Err(io::Error::other("test flush failure"))
        }
    }
    let mut solver = Cdcl::with_proof(0, FailsFlush)?;
    solver.add_clause(&[])?;
    assert_eq!(solver.search_with_proof(1_000_000).err().as_deref(), Some("writing DRAT proof: test flush failure"));
    Ok(())
}
