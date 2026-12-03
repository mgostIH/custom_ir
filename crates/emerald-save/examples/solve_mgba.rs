//! Solve an imported KEYINPUT window, optionally comparing an independent mGBA capture.
use arch_gba::trace::Trace;
use emerald_save::button::{solve, verify_counterfactual};
use std::{env, ffi::OsStr, fs::File, io::BufReader};

fn load(path: &OsStr) -> Result<Trace, String> {
    let file = File::open(path).map_err(|error| format!("{path:?}: {error}"))?;
    Trace::parse(BufReader::new(file)).map_err(|error| format!("{path:?}: {error}"))
}

fn main() -> Result<(), String> {
    const USAGE: &str = "solve_mgba ORIGINAL.trace [COUNTERFACTUAL.trace]";
    let mut args = env::args_os().skip(1);
    let original = args.next().ok_or(USAGE)?;
    let counterfactual = args.next();
    if args.next().is_some() {
        return Err(USAGE.into());
    }
    if original == "--help" && counterfactual.is_none() {
        println!("{USAGE}");
        return Ok(());
    }
    let trace = load(&original)?;
    let solution = solve(&trace)?;
    if let Some(path) = counterfactual {
        verify_counterfactual(&trace, &load(&path)?, &solution)?;
        println!("counterfactual=verified");
    }
    println!("override-keys={:03x}", solution.override_keys);
    println!("branch-pc={:08x}", solution.branch.pc);
    println!("baseline-destination={:08x}", solution.baseline_destination.pc);
    println!("solved-destination={:08x}", solution.solved_destination.pc);
    Ok(())
}
