use std::{env, fs, io::{self, BufReader, BufWriter, Read, Write}, net::Shutdown, os::{fd::OwnedFd, unix::{fs::DirBuilderExt, net::UnixStream}}, path::{Path, PathBuf}, process::{Child, Command, Stdio}, sync::atomic::{AtomicU64, Ordering}, thread, time::{Duration, Instant}};

use ir_runtime::{ImageContract, RuntimeError, transport::TransportMachine};

const SOURCE: &str = include_str!("../../../../tools/runtime/linux_ptrace_adapter.c");
const ADAPTER: &str = "linux_ptrace_adapter";
static NEXT_BUILD: AtomicU64 = AtomicU64::new(0);

pub(super) fn locate(explicit: Option<&Path>, deadline: Instant) -> Result<PathBuf, String> {
    if let Some(path) = explicit.map(Path::to_owned).or_else(|| env::var_os("CUSTOM_IR_PTRACE_ADAPTER").map(Into::into)) {
        return fs::canonicalize(&path).map_err(|e| format!("adapter {}: {e}", path.display()));
    }
    if let Ok(exe) = env::current_exe()
        && let Some(path) = exe.parent().map(|directory| directory.join(ADAPTER)).filter(|path| path.is_file())
    {
        return Ok(path);
    }
    let cache = env::var_os("XDG_CACHE_HOME").map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|home| PathBuf::from(home).join(".cache")))
        .ok_or("set XDG_CACHE_HOME or use --adapter to locate the Linux adapter")?.join("custom-ir");
    let digest = crate::inspect::target::hex_digest(arch_common::image_sha1(SOURCE.as_bytes()));
    let binary = cache.join(format!("{ADAPTER}-{digest}"));
    if binary.is_file() { return Ok(binary); }
    fs::create_dir_all(&cache).map_err(|e| format!("adapter cache {}: {e}", cache.display()))?;
    struct BuildDirectory(PathBuf);
    impl Drop for BuildDirectory {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let build = loop {
        if Instant::now() >= deadline { return Err("runtime setup deadline elapsed".into()); }
        let id = NEXT_BUILD.fetch_add(1, Ordering::Relaxed);
        let path = cache.join(format!("adapter-build-{}-{id}", std::process::id()));
        match fs::DirBuilder::new().mode(0o700).create(&path) {
            Ok(()) => break BuildDirectory(path),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("adapter build directory: {e}")),
        }
    };
    let source = build.0.join("adapter.c");
    let output = build.0.join(ADAPTER);
    fs::write(&source, SOURCE).map_err(|e| format!("adapter source: {e}"))?;
    // Bound the entire compiler process group, including assembler/linker.
    let remaining = deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero() { return Err("runtime setup deadline elapsed".into()); }
    let result = Command::new("timeout").arg("--signal=KILL").arg(format!("{:.9}", remaining.as_secs_f64())).arg("gcc").args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&source).arg("-o").arg(&output).output().map_err(|e| format!("building Linux adapter with gcc: {e}; use --adapter for a prebuilt adapter"))?;
    if Instant::now() >= deadline { return Err("runtime setup deadline elapsed".into()); }
    if !result.status.success() { return Err(format!("building Linux adapter: {}", String::from_utf8_lossy(&result.stderr).trim())); }
    fs::rename(output, &binary).map_err(|e| format!("installing cached adapter: {e}"))?;
    Ok(binary)
}

// A socket pair implements the same stdio byte stream as pipes but lets safe
// Rust put a real deadline on both read and write, including the handshake.
pub(super) struct DeadlineIo { stream: UnixStream, deadline: Instant }
impl DeadlineIo {
    fn remaining(&self) -> io::Result<Duration> {
        self.deadline.checked_duration_since(Instant::now()).filter(|d| !d.is_zero())
            .ok_or_else(|| io::Error::new(io::ErrorKind::TimedOut, "runtime observation deadline elapsed"))
    }

    fn timeout<T>(result: io::Result<T>) -> io::Result<T> {
        result.map_err(|e| if matches!(e.kind(), io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock) {
            io::Error::new(io::ErrorKind::TimedOut, "runtime observation deadline elapsed")
        } else { e })
    }
}
impl Read for DeadlineIo {
    fn read(&mut self, data: &mut [u8]) -> io::Result<usize> {
        self.stream.set_read_timeout(Some(self.remaining()?))?;
        Self::timeout(self.stream.read(data))
    }
}
impl Write for DeadlineIo {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        self.stream.set_write_timeout(Some(self.remaining()?))?;
        Self::timeout(self.stream.write(data))
    }
    fn flush(&mut self) -> io::Result<()> { Ok(()) }
}

type Machine = TransportMachine<BufReader<DeadlineIo>, BufWriter<DeadlineIo>>;

pub(super) struct AdapterProcess { child: Child, machine: Option<Machine> }
impl AdapterProcess {
    pub(super) fn start(adapter: &Path, image: &Path, args: &[String], deadline: Instant, max_events: usize,
        expected: &ImageContract) -> Result<Self, RuntimeError> {
        if Instant::now() >= deadline { return Err(io::Error::new(io::ErrorKind::TimedOut, "runtime setup deadline elapsed").into()); }
        let (stream, peer) = UnixStream::pair()?;
        let stdin = Stdio::from(OwnedFd::from(peer.try_clone()?));
        let stdout = Stdio::from(OwnedFd::from(peer));
        let reader = BufReader::new(DeadlineIo { stream: stream.try_clone()?, deadline });
        let writer = BufWriter::new(DeadlineIo { stream, deadline });
        let child = Command::new(adapter).arg(image).args(args).stdin(stdin).stdout(stdout)
            .stderr(Stdio::inherit()).env("IRPB_EVENT_LIMIT", max_events.to_string()).spawn()?;
        let mut process = Self { child, machine: None };
        process.machine = Some(TransportMachine::connect(reader, writer, expected)?);
        Ok(process)
    }

    pub(super) fn machine(&mut self) -> &mut Machine { self.machine.as_mut().expect("connected adapter") }
}
impl Drop for AdapterProcess {
    fn drop(&mut self) {
        if let Some(machine) = self.machine.take() {
            let (reader, writer) = machine.into_streams();
            let _ = writer.get_ref().stream.shutdown(Shutdown::Write);
            drop((writer, reader));
        }
        let deadline = Instant::now() + Duration::from_millis(100);
        while Instant::now() < deadline {
            match self.child.try_wait() {
                Ok(Some(_)) => return,
                Ok(None) => thread::sleep(Duration::from_millis(2)),
                Err(_) => break,
            }
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
