use ir_sat::{Aig, Cdcl, Lit};

#[test]
fn shared_gates_and_incremental_assumptions() -> Result<(), String> {
    let mut aig = Aig::default();
    let x = aig.input();
    let y = aig.input();
    let z = aig.and(x, y);
    assert_eq!(aig.and(y, x), z);
    assert_eq!(aig.and(x, !x), Lit::FALSE);
    assert_eq!(aig.node_count(), 3);
    let mut cnf = aig.encode::<Cdcl>()?;
    for a in [false, true] {
        for b in [false, true] {
            let inputs = [if a { x } else { !x }, if b { y } else { !y }];
            let model = cnf.solve(&inputs)?.ok_or("missing satisfying assignment")?;
            assert_eq!(model.get(z), a && b);
            let wrong = if a && b { !z } else { z };
            assert!(cnf.solve(&[inputs[0], inputs[1], wrong])?.is_none());
        }
    }
    assert!(aig.solve(&[Lit::FALSE])?.is_none());
    Ok(())
}
