use std::{env, fs, io::{self, BufReader, BufWriter, Read, Write}, net::Shutdown, os::{fd::OwnedFd, unix::net::UnixStream}, path::{Path, PathBuf}, process::{Child, Command, Stdio}, sync::{Arc, Mutex, atomic::{AtomicBool, Ordering}}, thread, time::{Duration, Instant}};

use ir_protocol::{ImageContract, RuntimeError, transport::TransportMachine};

const ADAPTER: &str = "ir-linux-adapter";
const MAX_STDERR_BYTES: usize = 8192;
const MAX_POST_STDERR_BYTES: usize = 64 * 1024;

struct StderrCapture {
    connected: Arc<AtomicBool>,
    stop: Arc<AtomicBool>,
    buffer: Arc<Mutex<Vec<u8>>>,
    post_buffer: Arc<Mutex<Vec<u8>>>,
}

fn spawn_stderr_drain(stderr: UnixStream) -> StderrCapture {
    let _ = stderr.set_read_timeout(Some(Duration::from_millis(50)));
    let connected = Arc::new(AtomicBool::new(false));
    let stop = Arc::new(AtomicBool::new(false));
    let buffer = Arc::new(Mutex::new(Vec::new()));
    let post_buffer = Arc::new(Mutex::new(Vec::new()));
    let conn = Arc::clone(&connected);
    let stop_flag = Arc::clone(&stop);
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
    });
    StderrCapture { connected, stop, buffer, post_buffer }
}

impl StderrCapture {
    fn mark_connected(&self) {
        self.connected.store(true, Ordering::Release);
        // Move any pre-handshake bytes ahead of post-handshake bytes in the bounded
        // tail buffer without blocking on parent stderr.
        let mut pending = self.buffer.lock().ok().map(|mut g| std::mem::take(&mut *g)).unwrap_or_default();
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

    fn stop_after_close(&self, forward: bool) {
        self.mark_connected();
        if forward {
            // Give the drain thread a short window to pick up the exited child's final write.
            thread::sleep(Duration::from_millis(25));
        }
        self.stop.store(true, Ordering::Release);
        let bytes = self.post_buffer.lock().ok().map(|mut g| std::mem::take(&mut *g)).unwrap_or_default();
        if forward && !bytes.is_empty() {
            let _ = io::stderr().write_all(&bytes);
            let _ = io::stderr().flush();
        }
    }
}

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

pub(super) fn locate(explicit: Option<&Path>) -> Result<PathBuf, String> {
    locate_named(ADAPTER, "CUSTOM_IR_PTRACE_ADAPTER", explicit)
}

pub(super) fn locate_named(binary_name: &str, env_var: &str, explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(path) = explicit.map(Path::to_owned).or_else(|| env::var_os(env_var).map(Into::into)) {
        return fs::canonicalize(&path).map_err(|e| format!("adapter {}: {e}", path.display()));
    }
    let exe = env::current_exe().map_err(|e| format!("locating current executable: {e}"))?;
    if let Some(dir) = exe.parent() {
        let sibling = dir.join(binary_name);
        if sibling.is_file() { return Ok(sibling); }
        if dir.ends_with("deps") && let Some(profile) = dir.parent() {
            let binary = profile.join(binary_name);
            if binary.is_file() { return Ok(binary); }
        }
    }
    Err(format!("{binary_name} not found next to {}; build it with `cargo build --locked -p {binary_name}` or pass --adapter PATH", exe.display()))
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

pub(super) struct AdapterProcess {
    child: Child,
    machine: Option<Machine>,
    stderr: Option<StderrCapture>,
    forward_stderr: bool,
}
impl AdapterProcess {
    pub(super) fn start(adapter: &Path, image: &Path, args: &[String], deadline: Instant, max_events: usize,
        expected: &ImageContract) -> Result<Self, RuntimeError> {
        let mut cmd = Command::new(adapter);
        cmd.arg(image).args(args).env("IRPB_EVENT_LIMIT", max_events.to_string());
        Self::start_command(cmd, deadline, expected)
    }

    pub(super) fn start_command(mut cmd: Command, deadline: Instant, expected: &ImageContract) -> Result<Self, RuntimeError> {
        if Instant::now() >= deadline { return Err(io::Error::new(io::ErrorKind::TimedOut, "runtime setup deadline elapsed").into()); }
        let (stream, peer) = UnixStream::pair()?;
        let stdin = Stdio::from(OwnedFd::from(peer.try_clone()?));
        let stdout = Stdio::from(OwnedFd::from(peer));
        let (err_read, err_write) = UnixStream::pair()?;
        let stderr_stdio = Stdio::from(OwnedFd::from(err_write));
        let reader = BufReader::new(DeadlineIo { stream: stream.try_clone()?, deadline });
        let writer = BufWriter::new(DeadlineIo { stream, deadline });
        let child = cmd.stdin(stdin).stdout(stdout).stderr(stderr_stdio).spawn()?;
        let stderr = Some(spawn_stderr_drain(err_read));
        // Release the parent's `peer` stdio handles immediately so an early child
        // exit delivers EOF to `TransportMachine::connect` instead of timing out.
        drop(cmd);
        let mut process = Self { child, machine: None, stderr, forward_stderr: true };
        match TransportMachine::connect(reader, writer, expected) {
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

    fn reap_and_take_stderr(&mut self, grace: Duration) -> Option<String> {
        let deadline = Instant::now() + grace;
        let mut exited = false;
        while Instant::now() < deadline {
            match self.child.try_wait() {
                Ok(Some(_)) => { exited = true; break; }
                Ok(None) => thread::sleep(Duration::from_millis(2)),
                Err(_) => break,
            }
        }
        if !exited {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
        // Give the drain thread a brief moment to read the adapter's final write without
        // blocking on EOF if a grandchild inherited stderr.
        thread::sleep(Duration::from_millis(25));
        self.stderr.take().and_then(|cap| cap.finish())
    }

    pub(super) fn set_forward_stderr(&mut self, forward: bool) {
        self.forward_stderr = forward;
    }

    pub(super) fn machine(&mut self) -> &mut Machine { self.machine.as_mut().expect("connected adapter") }

    pub(super) fn set_deadline(&mut self, deadline: Instant) {
        if let Some(machine) = self.machine.as_mut() {
            let (reader, writer) = machine.streams_mut();
            reader.get_mut().deadline = deadline;
            writer.get_mut().deadline = deadline;
        }
    }

    pub(super) fn close_and_reap(mut self) -> bool {
        if let Some(machine) = self.machine.take() {
            let (reader, writer) = machine.into_streams();
            let _ = writer.get_ref().stream.shutdown(Shutdown::Write);
            drop((writer, reader));
        }
        let deadline = Instant::now() + Duration::from_millis(650);
        let reaped = loop {
            match self.child.try_wait() {
                Ok(Some(_)) => break true,
                Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(2)),
                Ok(None) => {
                    let _ = self.child.kill();
                    break self.child.wait().is_ok();
                }
                Err(_) => break false,
            }
        };
        if let Some(cap) = self.stderr.take() {
            cap.stop_after_close(self.forward_stderr);
        }
        reaped
    }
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
        let _ = self.child.kill();
        let _ = self.child.wait();
        if let Some(cap) = self.stderr.take() {
            cap.stop_after_close(self.forward_stderr);
        }
    }
}
