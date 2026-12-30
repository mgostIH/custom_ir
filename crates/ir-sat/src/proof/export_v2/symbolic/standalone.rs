//! Process isolation for release gates. The verifier is built from two
//! explicit rustc invocations, with exactly one --extern and no -L search
//! path into the workspace. Neither live SMT state nor an rlib can cross.
use super::*;
use std::{
    env, fs,
    io::{self, Write},
    path::PathBuf,
    process::{self, Command, Stdio},
    time::{Duration, Instant},
};

pub struct Standalone {
    dir: PathBuf,
}
impl Drop for Standalone {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}
impl Standalone {
    pub fn build() -> io::Result<Self> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static RUN: AtomicU64 = AtomicU64::new(0);
        let dir = env::temp_dir().join(format!(
            "ir-cert-check-{}-{}",
            process::id(),
            RUN.fetch_add(1, Ordering::Relaxed)
        ));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        builder.create(&dir)?;
        let result = Self { dir };
        let src = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../ir-cert-check/src");
        let rustc = || {
            let mut cmd = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
            cmd.args(["--edition=2024", "-Dwarnings", "-O"])
                .current_dir(&result.dir);
            cmd
        };
        if !rustc()
            .args(["--crate-name=ir_cert_check", "--crate-type=rlib"])
            .arg(src.join("lib.rs"))
            .status()?
            .success()
            || !rustc()
                .arg(src.join("bin/ir-cert-check.rs"))
                .args([
                    "--extern",
                    "ir_cert_check=libir_cert_check.rlib",
                    "-o",
                    "check",
                ])
                .status()?
                .success()
        {
            return Err(io::Error::other("rustc standalone verifier"));
        }
        Ok(result)
    }
    fn verify(&self, packet: &Packet, grade: &str) -> io::Result<()> {
        let mut child = Command::new(self.dir.join("check"))
            .arg(grade)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let mut input = child
            .stdin
            .take()
            .ok_or_else(|| io::Error::other("missing checker pipe"))?;
        let (result, sent) = std::thread::scope(|scope| {
            let sender = std::thread::Builder::new()
                .spawn_scoped(scope, move || {
                    input.write_all(&(packet.expected.len() as u64).to_le_bytes())?;
                    input.write_all(&packet.expected)?;
                    input.write_all(&packet.certificate)
                })
                .inspect_err(|_| {
                    // Spawn failure drops the closure and its stdin handle.
                    let _ = child.kill();
                    let _ = child.wait();
                })?;
            // Drain both streams even if a diagnostic filled a pipe before
            // the verifier could finish consuming the certificate.
            Ok::<_, io::Error>((child.wait_with_output(), sender.join()))
        })?;
        let result = result?;
        if !result.status.success() {
            return Err(io::Error::other(format!(
                "ir-cert-check: {}: {}",
                result.status,
                String::from_utf8_lossy(&result.stderr)
            )));
        }
        sent.map_err(|_| io::Error::other("checker input thread panicked"))?
    }
    pub fn lifted(&self, packet: &Packet) -> io::Result<()> {
        self.verify(packet, "lifted")
    }
    pub fn mathematical(&self, packet: &Packet) -> io::Result<()> {
        self.verify(packet, "math")
    }
    pub fn gate(
        &self,
        name: &str,
        prove: Duration,
        export: impl FnOnce() -> Result<Packet>,
    ) -> io::Result<()> {
        let start = Instant::now();
        let packet = export().map_err(|why| io::Error::other(format!("{name} export: {why:?}")))?;
        let elaboration = start.elapsed();
        let start = Instant::now();
        self.lifted(&packet)?;
        let replay = start.elapsed();
        let digest = arch_common::hex_bytes(&arch_common::sha256::digest(&packet.certificate));
        println!(
            "{name} {PROFILE}: {} bytes, SHA-256 {digest}; prove={prove:?}, export+SLR1={elaboration:?}, standalone ir-cert-check={replay:?}",
            packet.certificate.len()
        );
        Ok(())
    }
}
