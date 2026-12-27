use ir_sdk::{Gba, Program, check::Outcome};
fn checkout() -> Option<Program<Gba>> {
    let dir = std::path::PathBuf::from(std::env::var_os("POKEEMERALD_DIR")?);
    Some(
        Program::<Gba>::open_gba(
            dir.join("pokeemerald.gba"),
            Some(&dir.join("pokeemerald.elf")),
        )
        .expect("reference pair"),
    )
}
type Test = Result<(), Box<dyn std::error::Error>>;
#[test]
fn real_bios_div_lifts_swi_as_arch_barrier() -> Test {
    let Some(p) = checkout() else { return Ok(()) };
    let (report, ir) = p
        .function_by_name("Div")?
        .check()
        .sink("trap")
        .run_with_subject(|s, _| Ok(s.prepared.function().to_string()))?;
    assert_eq!(report.outcome(), Outcome::Unknown);
    assert!(
        ir.contains("barrier[6]")
            && !ir.contains("trap[unimplemented]")
            && !ir.contains("trap_exit[unimplemented]"),
        "{ir}"
    );
    let detail = report.results()[0].detail();
    assert!(
        detail.contains("0 sites") && detail.contains("open CFG"),
        "{detail}"
    );
    Ok(())
}
#[test]
fn real_dependence_checks_on_emerald_helpers() -> Test {
    let Some(p) = checkout() else { return Ok(()) };
    let sanitize = p.function_by_name("SanitizeItemId")?;
    let run = || sanitize.check().private_stack();
    assert_eq!(
        run().assert("return", "r0 <= 376").run()?.outcome(),
        Outcome::Holds
    );
    let r = run().assert("return", "r0 < 376").run_one()?.into_record();
    assert_eq!(r["witness"]["values"][0], "0x178");
    assert_eq!(
        run()
            .depends_on("bb2", "%136", "reg0[16+16]")
            .run()?
            .outcome(),
        Outcome::Holds
    );
    for q in [
        run().sink("indirect"),
        sanitize
            .check()
            .sink("indirect")
            .limits(ir_sat::path::Limits {
                max_ticks: 1,
                ..Default::default()
            }),
    ] {
        let s = q.run_one()?;
        assert_eq!(s.outcome(), Outcome::Holds);
        assert!(s.detail().contains("0 sites"));
    }
    let getter = p.function_by_name("GetItemHoldEffect")?;
    let checksum = p.function_by_name("CalculateChecksum")?;
    let random = p.function_by_name("Random")?;
    for q in [
        run().depends_on("bb1", "%9", "reg0[0+16]"),
        getter
            .check()
            .private_stack()
            .depends_on("bb0", "%11", "reg0[0+16]"),
        checksum
            .check()
            .private_stack()
            .depends_on("bb0", "%21", "reg1[2+14]"),
        random
            .check()
            .ordinary_ram()
            .depends_on("bb0", "r0", "mem:0x03005d80:4"),
    ] {
        let d = q.run_one()?;
        assert_eq!(d.outcome(), ir_sdk::Outcome::Refuted);
        assert!(d.detail().contains("DEPENDENT"));
    }
    let result = getter
        .check()
        .private_stack()
        .inline_depth(1)
        .depends_on("bb1", "%257", "reg0[0+16]")
        .run_one()?;
    assert_eq!(result.outcome(), Outcome::Unknown);
    assert!(result.detail().contains("table byte limit"));
    let result = checksum
        .check()
        .private_stack()
        .depends_on("bb2", "%73", "reg1[0+16]")
        .run_one()?;
    assert_eq!(result.outcome(), Outcome::Unknown);
    assert!(result.detail().contains("loop"));
    assert_eq!(
        random
            .check()
            .ordinary_ram()
            .depends_on("bb0", "r0", "mem:0x020249c0:4")
            .run()?
            .outcome(),
        Outcome::Holds
    );
    let calls = p
        .function_by_name("CallCallbacks")?
        .check()
        .private_stack()
        .sink("indirect")
        .run_one()?;
    assert_eq!(
        calls
            .detail()
            .matches("indirect call via trampoline _call_via_r0 (r0)")
            .count(),
        2
    );
    let (_, blocks) = p
        .function_by_name("CalculateMonStats")?
        .check()
        .inline_depth(6)
        .reach("bb0")
        .run_with_subject(|s, _| {
            assert!(
                s.retained
                    .iter()
                    .any(|c| c.to_string().contains("expansion budget"))
            );
            Ok(s.prepared.function().blocks.len())
        })?;
    assert!(blocks <= 512);
    Ok(())
}
