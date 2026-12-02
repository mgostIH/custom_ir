mod execute;
mod host;
mod image;
mod types;
use image::Image;
use std::{
    env, fs, io,
    path::{Path, PathBuf},
};

const ROM: u64 = 0x0800_0000;
const SECTOR: u64 = 0x0200_0000;
const TABLE: u64 = 0x0200_2000;
const SP: u64 = 0x0300_7f00;
const SENTINEL: u64 = 0x080f_f000;

fn real(dir: &Path) -> Result<Option<Image>, String> {
    let read = |name| {
        let path = dir.join(name);
        match fs::read(&path) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(format!("{}: {e}", path.display())),
        }
    };
    let (Some(elf), Some(rom)) = (read("pokeemerald.elf")?, read("pokeemerald.gba")?) else {
        return Ok(None);
    };
    Image::real(&elf, rom).map(Some)
}

fn main() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let mut dir = None;
    let mut output = None;
    let mut iterations = 20;
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--real") => {
                dir = Some(PathBuf::from(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../Github/pokeemerald"
                )))
            }
            Some("--checkout") => {
                dir = Some(PathBuf::from(
                    args.next().ok_or("--checkout needs directory")?,
                ))
            }
            Some("--oracle-out") => {
                output = Some(PathBuf::from(
                    args.next().ok_or("--oracle-out needs directory")?,
                ))
            }
            Some("--iterations") => {
                iterations = args
                    .next()
                    .and_then(|n| n.to_str()?.parse().ok())
                    .filter(|&n| n > 0)
                    .ok_or("--iterations needs a positive integer")?;
            }
            Some("--help" | "-h") => {
                println!(
                    "emerald-save [--real | --checkout DIR] [--iterations N] [--oracle-out DIR]\nDefault: self-contained Thumb fixture. --real: use the sibling pokeemerald ELF and ROM."
                );
                return Ok(());
            }
            _ => return Err(format!("unknown option {arg:?}")),
        }
    }
    let (image, name) = if let Some(dir) = dir {
        let Some(image) = real(&dir)? else {
            println!(
                "SKIP: missing pokeemerald.elf or pokeemerald.gba in {}",
                dir.display()
            );
            return Ok(());
        };
        (image, "pokeemerald")
    } else {
        (Image::fixture()?, "offline fixture")
    };
    println!(
        "{name}: CalculateChecksum={:#010x}; sector predicate=[{:#010x}, {:#010x}); pointer cell={:#010x}",
        image.checksum, image.validator, image.stop, image.gptr
    );
    let pipeline = image.pipeline()?;
    let m = &pipeline.metrics;
    for (stage, windows, bytes, sites, folds, stats, function) in [
        (
            "CalculateChecksum",
            m.checksum_windows,
            m.checksum_bytes,
            pipeline.checksum_l0.provenance.len(),
            m.checksum_rom_folds,
            &m.checksum_egglog,
            &pipeline.checksum,
        ),
        (
            "sector predicate + callee",
            m.validator_windows,
            m.validator_bytes,
            pipeline.validator_l0.provenance.len() + pipeline.resume_l0.provenance.len(),
            m.validator_rom_folds,
            &m.validator_egglog,
            &pipeline.validator,
        ),
    ] {
        println!(
            "{stage}: {windows} windows, {bytes} code bytes, {sites} mapped L0 sites; {folds} ROM substitutions, {} egglog matches; {} L1 blocks, {} ops",
            stats.matches.values().sum::<usize>(),
            function.blocks.len(),
            function.blocks.iter().map(|b| b.insts.len()).sum::<usize>()
        );
    }
    println!(
        "call-aware L2 input: {} ROM substitutions, {} egglog matches",
        m.analysis_rom_folds,
        m.analysis_egglog.matches.values().sum::<usize>()
    );
    types::report(&image, &pipeline)?;
    let sector = execute::showcase(&image, &pipeline, iterations)?;
    if let Some(dir) = output {
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        fs::write(dir.join("sector.bin"), sector).map_err(|e| e.to_string())?;
        fs::write(dir.join("rom.bin"), &image.rom).map_err(|e| e.to_string())?;
        fs::write(
            dir.join("entry.txt"),
            format!(
                "{:x} {:x} {:x} {:x} {ROM:x} {SECTOR:x} {TABLE:x} {SP:x} {SENTINEL:x}\n",
                image.checksum, image.validator, image.stop, image.gptr
            ),
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sector_predicate_pipeline_without_external_rom() -> Result<(), String> {
        let image = Image::fixture()?;
        let p = image.pipeline()?;
        types::report(&image, &p)?;
        let sector = execute::showcase(&image, &p, 1)?;
        assert_eq!(&sector[4088..4092], &0x0801_2025u32.to_le_bytes());
        Ok(())
    }
}
