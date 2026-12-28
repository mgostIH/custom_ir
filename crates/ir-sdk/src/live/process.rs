//! Out-of-process adapter spawning, deadline-bounded IPC, stderr capture, and
//! race-free input validation for live runtime sessions.
//!
//! All live backends (`ir-linux-adapter`, `ir-gdb-adapter`, `ir-mgba-adapter`)
//! communicate over a Unix socket pair carrying framed `IRPB` messages so
//! safe Rust can enforce real read and write deadlines across the handshake and
//! every subsequent operation.

use std::path::{Path, PathBuf};
#[cfg(unix)]
use std::{
    env, fs,
    io::{self, BufReader, BufWriter, Read, Write},
    net::Shutdown,
    os::{fd::OwnedFd, unix::net::UnixStream},
    process::{Child, Command, Stdio},
    sync::{
        Arc, Condvar, Mutex,
        atomic::{AtomicBool, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

#[cfg(unix)]
use ir_protocol::{ImageContract, IrpbVersion, RuntimeError, transport::{TransportMachine, protocol::IRPB_MAX_VERSION}};

use crate::error::{Result, SdkError};

/// Adapter stderr forwarding policy on session/collector close.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum StderrPolicy {
    /// Do not forward adapter stderr tail on close.
    Suppress,
    /// Forward the bounded adapter stderr tail on close.
    #[default]
    Forward,
}

impl StderrPolicy {
    /// Convert a configuration flag into an explicit [`StderrPolicy`].
    pub const fn from_forward_flag(forward: bool) -> Self {
        if forward {
            Self::Forward
        } else {
            Self::Suppress
        }
    }
}

/// Executable name of the Linux x86-64 `ptrace` adapter.
pub const LINUX_ADAPTER: &str = "ir-linux-adapter";
/// Environment variable overriding [`LINUX_ADAPTER`] discovery.
pub const LINUX_ADAPTER_ENV: &str = "CUSTOM_IR_PTRACE_ADAPTER";
/// Executable name of the GDB Remote Serial Protocol adapter.
pub const GDB_ADAPTER: &str = "ir-gdb-adapter";
/// Environment variable overriding [`GDB_ADAPTER`] discovery.
pub const GDB_ADAPTER_ENV: &str = "CUSTOM_IR_GDB_ADAPTER";
/// Executable name of the headless mGBA adapter.
pub const MGBA_ADAPTER: &str = "ir-mgba-adapter";
/// Environment variable overriding [`MGBA_ADAPTER`] discovery.
pub const MGBA_ADAPTER_ENV: &str = "CUSTOM_IR_MGBA_ADAPTER";

#[cfg(unix)]
const MAX_STDERR_BYTES: usize = 8192;
#[cfg(unix)]
const MAX_POST_STDERR_BYTES: usize = 64 * 1024;

/// Locate the Linux `ptrace` adapter (`ir-linux-adapter`).
pub fn locate_linux_adapter(explicit: Option<&Path>) -> Result<PathBuf> {
    locate_named(LINUX_ADAPTER, LINUX_ADAPTER_ENV, explicit)
}

/// Locate a named adapter executable via explicit path, environment override,
/// or sibling lookup beside the current executable (including `deps/` test runs).
#[cfg(unix)]
pub fn locate_named(binary_name: &str, env_var: &str, explicit: Option<&Path>) -> Result<PathBuf> {
    if let Some(path) = explicit {
        return fs::canonicalize(path).map_err(|e| {
            SdkError::analysis(format!(
                "cannot resolve --adapter {}: {e}; pass the {binary_name} executable or omit --adapter and set {env_var}=PATH",
                path.display()
            ))
        });
    }
    if let Some(path) = env::var_os(env_var).map(PathBuf::from) {
        return fs::canonicalize(&path).map_err(|e| {
            SdkError::analysis(format!(
                "cannot resolve {binary_name} at {}: {e}; correct or unset {env_var}",
                path.display()
            ))
        });
    }
    let exe = env::current_exe()
        .map_err(|e| SdkError::analysis(format!("locating current executable: {e}")))?;
    if let Some(dir) = exe.parent() {
        let sibling = dir.join(binary_name);
        if sibling.is_file() {
            return Ok(sibling);
        }
        if dir.ends_with("deps")
            && let Some(profile) = dir.parent()
        {
            let binary = profile.join(binary_name);
            if binary.is_file() {
                return Ok(binary);
            }
        }
    }
    Err(SdkError::analysis(format!(
        "{binary_name} not found next to {}; build it with `cargo build --locked -p {binary_name}`, set {env_var}=PATH, or pass --adapter PATH",
        exe.display()
    )))
}

/// Non-Unix stub returning a clear platform error.
#[cfg(not(unix))]
pub fn locate_named(binary_name: &str, _env_var: &str, _explicit: Option<&Path>) -> Result<PathBuf> {
    Err(SdkError::analysis(format!(
        "{binary_name} requires a Unix host"
    )))
}

/// Enforce race-free no-symlink, non-blocking regular-file admission up to `limit` bytes.
pub fn validate_no_symlink_regular_file(path: &Path, limit: usize, flag: &str) -> Result<()> {
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    )))]
    {
        let _ = limit;
        Err(SdkError::analysis(format!(
            "{flag} {}: unsupported platform for race-free no-symlink/non-blocking open",
            path.display()
        )))
    }
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    ))]
    {
        use std::io::Read as _;
        use std::os::unix::fs::OpenOptionsExt;

        #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
        const LINUX_O_NOFOLLOW: i32 = 0o400000;
        #[cfg(target_arch = "aarch64")]
        const LINUX_O_NOFOLLOW: i32 = 0o100000;

        let mut opts = std::fs::OpenOptions::new();
        // O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC
        opts.read(true).custom_flags(LINUX_O_NOFOLLOW | 0o4000 | 0o2000000);
        let mut file = match opts.open(path) {
            Ok(f) => f,
            Err(e) => {
                if std::fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink()) {
                    return Err(SdkError::invalid_argument(format!(
                        "{flag} {}: refusing symlink",
                        path.display()
                    )));
                }
                return Err(SdkError::invalid_argument(format!(
                    "{flag} {}: {e}",
                    path.display()
                )));
            }
        };
        let meta = file
            .metadata()
            .map_err(|e| SdkError::invalid_argument(format!("{flag} {}: {e}", path.display())))?;
        if !meta.file_type().is_file() {
            return Err(SdkError::invalid_argument(format!(
                "{flag} {}: expected a regular file",
                path.display()
            )));
        }
        if meta.len() > limit as u64 {
            return Err(SdkError::invalid_argument(format!(
                "{flag} {}: file exceeds {limit}-byte limit",
                path.display()
            )));
        }
        // Stream into a fixed stack buffer to enforce the byte cap without large allocations.
        let mut scratch = [0u8; 64 * 1024];
        let mut total = 0u64;
        loop {
            let n = file.read(&mut scratch).map_err(|e| {
                SdkError::invalid_argument(format!("{flag} {}: {e}", path.display()))
            })?;
            if n == 0 {
                break;
            }
            total = total.saturating_add(n as u64);
            if total > limit as u64 {
                return Err(SdkError::invalid_argument(format!(
                    "{flag} {}: file exceeds {limit}-byte limit",
                    path.display()
                )));
            }
        }
        Ok(())
    }
}

/// Race-free no-symlink, non-blocking regular-file read up to `limit` bytes.
pub fn read_no_symlink_regular_file(path: &Path, limit: usize, flag: &str) -> Result<Vec<u8>> {
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    )))]
    {
        let _ = limit;
        Err(SdkError::analysis(format!(
            "{flag} {}: unsupported platform for race-free no-symlink/non-blocking open",
            path.display()
        )))
    }
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    ))]
    {
        use std::io::Read as _;
        use std::os::unix::fs::OpenOptionsExt;

        #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
        const LINUX_O_NOFOLLOW: i32 = 0o400000;
        #[cfg(target_arch = "aarch64")]
        const LINUX_O_NOFOLLOW: i32 = 0o100000;

        let mut opts = std::fs::OpenOptions::new();
        opts.read(true).custom_flags(LINUX_O_NOFOLLOW | 0o4000 | 0o2000000);
        let mut file = match opts.open(path) {
            Ok(f) => f,
            Err(e) => {
                if std::fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink()) {
                    return Err(SdkError::invalid_argument(format!(
                        "{flag} {}: refusing symlink",
                        path.display()
                    )));
                }
                return Err(SdkError::invalid_argument(format!(
                    "{flag} {}: {e}",
                    path.display()
                )));
            }
        };
        let meta = file
            .metadata()
            .map_err(|e| SdkError::invalid_argument(format!("{flag} {}: {e}", path.display())))?;
        if !meta.file_type().is_file() {
            return Err(SdkError::invalid_argument(format!(
                "{flag} {}: expected a regular file",
                path.display()
            )));
        }
        if meta.len() > limit as u64 {
            return Err(SdkError::invalid_argument(format!(
                "{flag} {}: file exceeds {limit}-byte limit",
                path.display()
            )));
        }
        let mut bytes = Vec::with_capacity(meta.len() as usize);
        (&mut file).take(limit as u64).read_to_end(&mut bytes).map_err(|e| {
            SdkError::invalid_argument(format!("{flag} {}: {e}", path.display()))
        })?;
        if bytes.len() == limit {
            let mut extra = [0u8; 1];
            match file.read(&mut extra) {
                Ok(0) => {}
                Ok(_) => {
                    return Err(SdkError::invalid_argument(format!(
                        "{flag} {}: file exceeds {limit}-byte limit",
                        path.display()
                    )));
                }
                Err(e) => {
                    return Err(SdkError::invalid_argument(format!(
                        "{flag} {}: {e}",
                        path.display()
                    )));
                }
            }
        }
        Ok(bytes)
    }
}

/// Summary of shutting down and reaping an out-of-process adapter child.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReapReport {
    /// Whether the child process was confirmed reaped (`wait`/`try_wait` completed).
    pub reaped: bool,
    /// Whether the child exited with a zero exit status without needing a kill.
    pub clean_exit: bool,
    /// Bounded sanitized tail of adapter stderr, when non-empty.
    pub stderr_tail: Option<String>,
}

#[cfg(unix)]
struct StderrCapture {
    connected: Arc<AtomicBool>,
    stop: Arc<AtomicBool>,
    done: Arc<(Mutex<bool>, Condvar)>,
    buffer: Arc<Mutex<Vec<u8>>>,
    post_buffer: Arc<Mutex<Vec<u8>>>,
}

#[cfg(unix)]
fn spawn_stderr_drain(stderr: UnixStream) -> StderrCapture {
    let _ = stderr.set_read_timeout(Some(Duration::from_millis(50)));
    let connected = Arc::new(AtomicBool::new(false));
    let stop = Arc::new(AtomicBool::new(false));
    let done = Arc::new((Mutex::new(false), Condvar::new()));
    let buffer = Arc::new(Mutex::new(Vec::new()));
    let post_buffer = Arc::new(Mutex::new(Vec::new()));
    let conn = Arc::clone(&connected);
    let stop_flag = Arc::clone(&stop);
    let done_flag = Arc::clone(&done);
    let buf_shared = Arc::clone(&buffer);
    let post_shared = Arc::clone(&post_buffer);
    thread::spawn(move || {
        let mut stderr = stderr;
        let mut buf = [0u8; 1024];
        let mut post_stop_bytes = 0usize;
        loop {
            match stderr.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    if conn.load(Ordering::Acquire) {
                        // Never block this background reader on the parent's stderr pipe;
                        // retain a bounded rolling tail and flush it on the caller thread at close.
                        if let Ok(mut guard) = post_shared.lock() {
                            if n >= MAX_POST_STDERR_BYTES {
                                guard.clear();
                                guard.extend_from_slice(&buf[n - MAX_POST_STDERR_BYTES..n]);
                            } else {
                                let overflow = (guard.len() + n).saturating_sub(MAX_POST_STDERR_BYTES);
                                if overflow > 0 {
                                    guard.drain(..overflow);
                                }
                                guard.extend_from_slice(&buf[..n]);
                            }
                        }
                    } else if let Ok(mut guard) = buf_shared.lock()
                        && guard.len() < MAX_STDERR_BYTES
                    {
                        let take = n.min(MAX_STDERR_BYTES - guard.len());
                        guard.extend_from_slice(&buf[..take]);
                    }
                    // Keep draining past the cap so a noisy child can never deadlock on a full buffer,
                    // but bound reads after shutdown so a spamming grandchild cannot pin the thread.
                    if stop_flag.load(Ordering::Acquire) {
                        post_stop_bytes = post_stop_bytes.saturating_add(n);
                        if post_stop_bytes >= MAX_STDERR_BYTES {
                            break;
                        }
                    }
                }
                Err(e) if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut) => {
                    if stop_flag.load(Ordering::Acquire) {
                        break;
                    }
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(_) => break,
            }
        }
        if let Ok(mut finished) = done_flag.0.lock() {
            *finished = true;
            done_flag.1.notify_all();
        }
    });
    StderrCapture {
        connected,
        stop,
        done,
        buffer,
        post_buffer,
    }
}

#[cfg(unix)]
impl StderrCapture {
    fn mark_connected(&self) {
        self.connected.store(true, Ordering::Release);
        let mut pending = self
            .buffer
            .lock()
            .ok()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();
        if !pending.is_empty()
            && let Ok(mut post) = self.post_buffer.lock()
        {
            pending.extend_from_slice(&post);
            let keep_from = pending.len().saturating_sub(MAX_POST_STDERR_BYTES);
            post.clear();
            post.extend_from_slice(&pending[keep_from..]);
        }
    }

    fn finish(&self) -> Option<String> {
        self.stop.store(true, Ordering::Release);
        let guard = self.buffer.lock().ok()?;
        format_stderr_snippet(&guard)
    }

    fn stop_after_close(&self, forward: bool) -> Option<String> {
        self.mark_connected();
        if let Ok(mut finished) = self.done.0.lock() {
            let deadline = Instant::now() + Duration::from_millis(150);
            while !*finished {
                let rem = deadline.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    break;
                }
                match self.done.1.wait_timeout(finished, rem) {
                    Ok((guard, _)) => finished = guard,
                    Err(_) => break,
                }
            }
        }
        self.stop.store(true, Ordering::Release);
        let bytes = self
            .post_buffer
            .lock()
            .ok()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default();
        if forward && !bytes.is_empty() {
            let _ = io::stderr().write_all(&bytes);
            let _ = io::stderr().flush();
        }
        format_stderr_snippet(&bytes)
    }
}

#[cfg(unix)]
fn format_stderr_snippet(raw: &[u8]) -> Option<String> {
    let text = String::from_utf8_lossy(raw);
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return None;
    }
    let clean: String = trimmed
        .chars()
        .map(|ch| if ch.is_control() && ch != '\n' { ' ' } else { ch })
        .collect();
    Some(clean)
}

/// Unix socket stream wrapper enforcing an absolute monotonic deadline on both
/// reads and writes (including the initial `IRPB v8` handshake).
#[cfg(unix)]
pub struct DeadlineIo {
    stream: UnixStream,
    deadline: Instant,
}

#[cfg(unix)]
impl DeadlineIo {
    fn remaining(&self) -> io::Result<Duration> {
        self.deadline
            .checked_duration_since(Instant::now())
            .filter(|d| !d.is_zero())
            .ok_or_else(|| io::Error::new(io::ErrorKind::TimedOut, "runtime observation deadline elapsed"))
    }

    fn map_timeout<T>(result: io::Result<T>) -> io::Result<T> {
        result.map_err(|e| {
            if matches!(e.kind(), io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock) {
                io::Error::new(io::ErrorKind::TimedOut, "runtime observation deadline elapsed")
            } else {
                e
            }
        })
    }
}

#[cfg(unix)]
impl Read for DeadlineIo {
    fn read(&mut self, data: &mut [u8]) -> io::Result<usize> {
        self.stream.set_read_timeout(Some(self.remaining()?))?;
        Self::map_timeout(self.stream.read(data))
    }
}

#[cfg(unix)]
impl Write for DeadlineIo {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        self.stream.set_write_timeout(Some(self.remaining()?))?;
        Self::map_timeout(self.stream.write(data))
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Negotiated IRPB transport client bound to [`DeadlineIo`].
#[cfg(unix)]
pub type AdapterMachine = TransportMachine<BufReader<DeadlineIo>, BufWriter<DeadlineIo>>;

/// Owned child adapter process communicating over a deadline-bounded Unix socket pair.
///
/// Dropping an [`AdapterProcess`] always closes its IPC write side, waits briefly
/// for graceful exit/detach, kills the child if still running, and reaps it.
#[cfg(unix)]
pub struct AdapterProcess {
    child: Option<Child>,
    machine: Option<AdapterMachine>,
    stderr: Option<StderrCapture>,
    forward_stderr: bool,
}

#[cfg(unix)]
impl AdapterProcess {
    /// Start a local Linux `ptrace` adapter for `image` with `args`.
    pub fn start(
        adapter: &Path,
        image: &Path,
        args: &[String],
        deadline: Instant,
        max_events: usize,
        expected: &ImageContract,
    ) -> std::result::Result<Self, RuntimeError> {
        let mut cmd = Command::new(adapter);
        cmd.arg(image)
            .args(args)
            .env("IRPB_EVENT_LIMIT", max_events.to_string());
        Self::start_command(cmd, deadline, expected)
    }

    /// Spawn `cmd` with socket-pair stdio and complete the IRPB handshake
    /// against `expected` before `deadline`.
    pub fn start_command(
        mut cmd: Command,
        deadline: Instant,
        expected: &ImageContract,
    ) -> std::result::Result<Self, RuntimeError> {
        if Instant::now() >= deadline {
            return Err(io::Error::new(io::ErrorKind::TimedOut, "runtime setup deadline elapsed").into());
        }
        let (stream, peer) = UnixStream::pair()?;
        let stdin = Stdio::from(OwnedFd::from(peer.try_clone()?));
        let stdout = Stdio::from(OwnedFd::from(peer));
        let (err_read, err_write) = UnixStream::pair()?;
        let stderr_stdio = Stdio::from(OwnedFd::from(err_write));
        let reader = BufReader::new(DeadlineIo {
            stream: stream.try_clone()?,
            deadline,
        });
        let writer = BufWriter::new(DeadlineIo { stream, deadline });
        let child = cmd.env(IRPB_MAX_VERSION, "9").stdin(stdin).stdout(stdout).stderr(stderr_stdio).spawn()?;
        let stderr = Some(spawn_stderr_drain(err_read));
        // Release parent's `peer` stdio handles immediately so an early child exit
        // delivers EOF to `TransportMachine::connect` instead of waiting until timeout.
        drop(cmd);
        let mut process = Self {
            child: Some(child),
            machine: None,
            stderr,
            forward_stderr: true,
        };
        match TransportMachine::connect_negotiated(reader, writer, expected, IrpbVersion::V9) {
            Ok(machine) => {
                if let Some(cap) = process.stderr.as_ref() {
                    cap.mark_connected();
                }
                process.machine = Some(machine);
                Ok(process)
            }
            Err(err) => {
                let diag = process.reap_and_take_stderr(Duration::from_millis(250));
                if let Some(text) = diag {
                    Err(RuntimeError::Trace(format!("{err}; adapter stderr: {text}")))
                } else {
                    Err(err)
                }
            }
        }
    }

    /// Wrap an already connected in-process mock IRPB transport for unit tests.
    #[cfg(test)]
    pub(crate) fn from_mock_machine(
        stream: UnixStream,
        deadline: Instant,
        expected: &ImageContract,
    ) -> std::result::Result<Self, RuntimeError> {
        let reader = BufReader::new(DeadlineIo {
            stream: stream.try_clone()?,
            deadline,
        });
        let writer = BufWriter::new(DeadlineIo { stream, deadline });
        let machine = TransportMachine::connect_negotiated(reader, writer, expected, IrpbVersion::V9)?;
        Ok(Self {
            child: None,
            machine: Some(machine),
            stderr: None,
            forward_stderr: false,
        })
    }

    fn reap_and_take_stderr(&mut self, grace: Duration) -> Option<String> {
        if let Some(child) = self.child.as_mut() {
            let deadline = Instant::now() + grace;
            let mut exited = false;
            while Instant::now() < deadline {
                match child.try_wait() {
                    Ok(Some(_)) => {
                        exited = true;
                        break;
                    }
                    Ok(None) => thread::sleep(Duration::from_millis(2)),
                    Err(_) => break,
                }
            }
            if !exited {
                let _ = child.kill();
                let _ = child.wait();
            }
        }
        // Brief grace so the drain thread reads final stderr bytes without hanging on grandchildren.
        thread::sleep(Duration::from_millis(25));
        self.stderr.take().and_then(|cap| cap.finish())
    }

    /// Configure whether the adapter's rolling stderr tail is forwarded on close.
    pub fn set_forward_stderr(&mut self, policy: StderrPolicy) {
        self.forward_stderr = policy == StderrPolicy::Forward;
    }

    /// Borrow the connected IRPB transport machine.
    pub fn machine(&mut self) -> &mut AdapterMachine {
        self.machine.as_mut().expect("connected adapter")
    }

    /// Update the monotonic read/write deadline applied to subsequent IPC calls.
    pub fn set_deadline(&mut self, deadline: Instant) {
        if let Some(machine) = self.machine.as_mut() {
            let (reader, writer) = machine.streams_mut();
            reader.get_mut().deadline = deadline;
            writer.get_mut().deadline = deadline;
        }
    }

    /// Close stdin to trigger graceful adapter shutdown (including GDB `z*` + `D`)
    /// and return a [`ReapReport`] describing exit and stderr state.
    pub fn close_and_reap_report(mut self) -> ReapReport {
        if let Some(machine) = self.machine.take() {
            let (reader, writer) = machine.into_streams();
            let _ = writer.get_ref().stream.shutdown(Shutdown::Write);
            drop((writer, reader));
        }
        let (reaped, clean_exit) = match self.child.as_mut() {
            None => (true, true),
            Some(child) => {
                let deadline = Instant::now() + Duration::from_millis(1000);
                loop {
                    match child.try_wait() {
                        Ok(Some(status)) => break (true, status.success()),
                        Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(2)),
                        Ok(None) => {
                            let _ = child.kill();
                            let waited = child.wait().is_ok();
                            break (waited, false);
                        }
                        Err(_) => break (false, false),
                    }
                }
            }
        };
        let stderr_tail = self
            .stderr
            .take()
            .and_then(|cap| cap.stop_after_close(self.forward_stderr));
        ReapReport {
            reaped,
            clean_exit,
            stderr_tail,
        }
    }
}

#[cfg(unix)]
impl Drop for AdapterProcess {
    fn drop(&mut self) {
        if let Some(machine) = self.machine.take() {
            let (reader, writer) = machine.into_streams();
            let _ = writer.get_ref().stream.shutdown(Shutdown::Write);
            drop((writer, reader));
        }
        if let Some(child) = self.child.as_mut() {
            let deadline = Instant::now() + Duration::from_millis(700);
            while Instant::now() < deadline {
                match child.try_wait() {
                    Ok(Some(_)) => {
                        if let Some(cap) = self.stderr.take() {
                            cap.stop_after_close(self.forward_stderr);
                        }
                        return;
                    }
                    Ok(None) => thread::sleep(Duration::from_millis(2)),
                    Err(_) => break,
                }
            }
            let _ = child.kill();
            let _ = child.wait();
        }
        if let Some(cap) = self.stderr.take() {
            cap.stop_after_close(self.forward_stderr);
        }
    }
}
