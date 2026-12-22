use std::{env, fs, io::{self, BufReader, BufWriter, Read, Write}, net::Shutdown, os::{fd::OwnedFd, unix::net::UnixStream}, path::{Path, PathBuf}, process::{Child, Command, Stdio}, thread, time::{Duration, Instant}};

use ir_protocol::{ImageContract, RuntimeError, transport::TransportMachine};

const ADAPTER: &str = "ir-linux-adapter";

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

pub(super) struct AdapterProcess { child: Child, machine: Option<Machine> }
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
        let reader = BufReader::new(DeadlineIo { stream: stream.try_clone()?, deadline });
        let writer = BufWriter::new(DeadlineIo { stream, deadline });
        let child = cmd.stdin(stdin).stdout(stdout).stderr(Stdio::inherit()).spawn()?;
        // Release the parent's `peer` stdio handles immediately so an early child
        // exit delivers EOF to `TransportMachine::connect` instead of timing out.
        drop(cmd);
        let mut process = Self { child, machine: None };
        process.machine = Some(TransportMachine::connect(reader, writer, expected)?);
        Ok(process)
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
        while Instant::now() < deadline {
            match self.child.try_wait() {
                Ok(Some(_)) => return true,
                Ok(None) => thread::sleep(Duration::from_millis(2)),
                Err(_) => return false,
            }
        }
        let _ = self.child.kill();
        self.child.wait().is_ok()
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
                Ok(Some(_)) => return,
                Ok(None) => thread::sleep(Duration::from_millis(2)),
                Err(_) => break,
            }
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
