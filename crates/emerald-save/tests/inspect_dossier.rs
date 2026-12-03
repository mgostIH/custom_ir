// Exercise the actual example adapter under ordinary workspace tests without spawning Cargo.
#[path = "../examples/inspect_module.rs"]
mod inspect_driver;

#[test]
fn dossier_cli_rejects_missing_hardware_inputs() {
    for args in [["--dossier", "--hardware", ""], ["--dossier", "--hardware", "checkout"]] {
        let result = inspect_driver::run(args.into_iter().filter(|arg| !arg.is_empty()).map(str::to_owned));
        assert!(result.expect_err("incomplete hardware arguments").starts_with("inspect_module [--dossier]"));
    }
}
