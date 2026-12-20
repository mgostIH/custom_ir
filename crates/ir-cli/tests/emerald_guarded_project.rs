//! Opt-in binary-only test for exact export and composition on paired Emerald images.
use std::{error::Error, fs, path::{Path, PathBuf}, process::Command};

use object::{Object, ObjectSymbol};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn path(p: &Path) -> &str { p.to_str().expect("UTF-8 test path") }

#[path="support/guarded.rs"] mod guarded;

#[test]
#[ignore = "requires IR_TEST_GUARDED_PROJECT and POKEEMERALD_DIR"]
fn guarded_project_consumer_observations() -> Result<()> {
    guarded::consume(Path::new(&std::env::var("POKEEMERALD_DIR")?),Path::new(&std::env::var("IR_TEST_GUARDED_PROJECT")?))
}

#[test]
#[ignore = "inspect/index consumer gate requires project cutover and POKEEMERALD_DIR"]
fn guarded_project_index_observations() -> Result<()> {
    use ir_analysis::value::{RemainderEvidence, RemainderObligations, RemainderTrust};
    let project = std::env::var("IR_TEST_GUARDED_PROJECT")?;
    let receipts = PathBuf::from(project);
    let checkout = PathBuf::from(std::env::var("POKEEMERALD_DIR")?);
    let root = Scratch(std::env::temp_dir().join(format!("emerald-guarded-consumers-{}",std::process::id())));
    fs::create_dir(&root.0)?;
    let bytes = fs::read(checkout.join("pokeemerald.elf"))?;
    let elf = gba_image::parse_elf(&bytes)?;
    let helper = elf.symbol_by_name("__umodsi3").ok_or("missing remainder helper")?;
    let entry = ir_analysis::Pc(arch_gba::THUMB.0,helper.address() & !1);
    let pseudo = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args([
        "inspect", "--real", path(&checkout), "--symbol", "GetNatureFromPersonality",
        "--project", path(&receipts), "--root-only", "--max-functions", "1", "--format", "pseudo", "--smt-prune",
    ]).output()?;
    assert!(pseudo.status.success(), "{}", String::from_utf8_lossy(&pseudo.stderr));
    println!("Emerald guarded-receipt pseudo:\n{}", String::from_utf8(pseudo.stdout)?);

    let inspect = |out: &Path, project: Option<&Path>, jobs: &str| -> Result<()> {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_custom-ir"));
        cmd.args(["inspect", "--real", "--checkout", path(&checkout), "--symbol", "GetNatureFromPersonality",
            "--symbol", "ScrCmd_random", "--max-functions", "64", "--jobs", jobs, "--index-all", "--index-out", path(out)]);
        if let Some(project) = project { cmd.args(["--project", path(project)]); }
        let run = cmd.output()?;
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        Ok(())
    };
    let baseline = root.0.join("baseline.index");
    let after = root.0.join("guarded.index");
    inspect(&baseline, None, "1")?;
    inspect(&after, Some(&receipts), "1")?;
    let bytes = fs::read(&after)?;
    for jobs in ["4", "8", "12"] {
        let parallel = root.0.join(format!("guarded-{jobs}.index"));
        inspect(&parallel, Some(&receipts), jobs)?;
        assert_eq!(fs::read(parallel)?, bytes, "jobs={jobs}");
    }
    let before = ir_index::Index::read(fs::read(baseline)?.as_slice())?;
    let after = ir_index::Index::read(bytes.as_slice())?;
    let nature = |index: &ir_index::Index| -> Result<_> {
        let row = index.functions.iter().find(|row| row.name == "GetNatureFromPersonality").ok_or("missing nature caller")?;
        Ok((row.returns.iter().find(|fact| fact.register == 0).ok_or("no r0 interval")?.unsigned, row.remainder_uses.clone()))
    };
    let (old, _) = nature(&before)?;
    let (new, uses) = nature(&after)?;
    assert_eq!((old, new), ((0, 255), (0, 24)));
    let use_ = uses.iter().find(|site| site.callee == entry).ok_or("no discharged receipt at nature call")?;
    assert_eq!(use_.claim.scoped.obligations, RemainderObligations::EntryDivisorAtLeast { min: 4 });
    assert_eq!(use_.claim.scoped.basis.trust, RemainderTrust::ProvedReceipt);
    assert_eq!(use_.claim.scoped.basis.evidence, RemainderEvidence::Exact);
    let random = after.functions.iter().find(|row| row.name == "ScrCmd_random").ok_or("missing variable-divisor caller")?;
    assert!(random.failure.is_none() && random.remainder_uses.iter().all(|site| site.callee != entry), "{random:?}");
    println!("GetNatureFromPersonality r0: {old:?} -> {new:?}; ScrCmd_random: divisor may be zero, no guarded conclusion");
    Ok(())
}
