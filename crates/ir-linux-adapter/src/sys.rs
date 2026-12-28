//! Linux ABI boundary. Only the child launched here may be traced. The adapter
//! is single-threaded; it owns SIGCHLD and reaps all of its descendants.

use std::{
    env, fs::File, io::{self, BufReader, BufWriter, Read, Write}, mem::{offset_of, zeroed},
    os::{fd::{AsFd, AsRawFd, FromRawFd}, unix::process::CommandExt},
    process::{Command, Stdio}, ptr,
    sync::{Arc, atomic::{AtomicBool, Ordering}},
    time::{Duration, Instant},
};

pub type Gp = libc::user_regs_struct;
pub type Fp = libc::user_fpregs_struct;

#[cfg(target_env = "gnu")]
type PtraceRequest = libc::c_uint;
#[cfg(not(target_env = "gnu"))]
type PtraceRequest = libc::c_int;

type VoidPtr = *mut libc::c_void;

// Callers must supply the buffer type, access and lifetime required by op.
unsafe fn ptrace(op: PtraceRequest, pid: libc::pid_t, addr: VoidPtr, data: VoidPtr) -> io::Result<u64> {
    // SAFETY: libc's varargs are pid_t, void *, void *. The caller validates
    // local pointers. PEEK may return -1 as data; errno is thread-local.
    unsafe {
        *libc::__errno_location() = 0;
        let word = libc::ptrace(op, pid, addr, data);
        if word == -1 && *libc::__errno_location() != 0 { return Err(io::Error::last_os_error()); }
        Ok(word as u64)
    }
}

fn prctl(option: libc::c_int, value: libc::c_ulong) -> io::Result<()> {
    let zero = 0 as libc::c_ulong;
    // SAFETY: both process-control operations take one unsigned long value
    // and three unused unsigned long arguments, never a local pointer.
    if unsafe { libc::prctl(option, value, zero, zero, zero) } < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnsupportedEvent {
    Clone(Option<libc::pid_t>),
    Fork(Option<libc::pid_t>),
    Vfork(Option<libc::pid_t>),
    Exec,
    GroupStop(i32),
    Other,
}

#[derive(Clone, Copy)]
pub struct Syscall {
    pub number: i64,
    pub args: [u64; 6],
}

pub enum SyscallStop {
    Entry(Syscall),
    Exit { result: u64, failed: bool },
    Unknown,
}

pub enum Stop {
    Syscall(SyscallStop),
    Signal { signal: i32, code: i32 },
    ExitEvent,
    Exited(i32),
    Killed(i32),
    Unsupported(UnsupportedEvent),
}

#[derive(Clone, Copy, PartialEq)]
pub enum Resume { Continue, Step, Syscall }

pub struct Tracee {
    pid: libc::pid_t,
    reaped: bool,
    spawned_tids: Vec<libc::pid_t>,
    signals: File,
    cancelled: Arc<AtomicBool>,
}

pub struct ProtocolInput {
    stdin: BufReader<File>,
    signals: File,
    cancelled: Arc<AtomicBool>,
}

pub struct ProtocolOutput {
    stdout: BufWriter<io::StdoutLock<'static>>,
    cancelled: Arc<AtomicBool>,
}

impl Write for ProtocolOutput {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        // A cancelled Run must not wait on a client that isn't reading.
        if self.cancelled.load(Ordering::Relaxed) { return Err(io::ErrorKind::BrokenPipe.into()); }
        self.stdout.write(buf)
    }

    fn flush(&mut self) -> io::Result<()> { self.stdout.flush() }
}

fn signal_fd() -> io::Result<(File, libc::sigset_t)> {
    prctl(libc::PR_SET_CHILD_SUBREAPER, 1 as libc::c_ulong)?;
    // SAFETY: SIG_DFL is the kernel's default disposition. Both signal sets
    // are live locals. signalfd copies the mask and yields a fresh owned FD.
    unsafe {
        let mut mask = zeroed();
        let mut old = zeroed();
        libc::sigemptyset(&mut mask);
        for signal in [libc::SIGCHLD, libc::SIGTERM, libc::SIGINT] {
            libc::sigaddset(&mut mask, signal);
        }
        if libc::signal(libc::SIGCHLD, libc::SIG_DFL) == libc::SIG_ERR
            || libc::sigprocmask(libc::SIG_BLOCK, &mask, &mut old) < 0
            || libc::sigdelset(&mut old, libc::SIGTRAP) < 0 {
            return Err(io::Error::last_os_error());
        }
        let fd = libc::signalfd(-1, &mask, libc::SFD_CLOEXEC);
        if fd < 0 { return Err(io::Error::last_os_error()); }
        Ok((File::from_raw_fd(fd), old))
    }
}

/// During Run, watch for peer shutdown without consuming a future request.
/// During initial exec wait (`watch_stdin = None`), wait only on `signals` so
/// bytes already written before pipe close still reach the protocol decoder.
fn poll(signals: &mut File, watch_stdin: Option<bool>, cancelled: &AtomicBool) -> io::Result<bool> {
    let mut fds = [
        libc::pollfd { fd: signals.as_raw_fd(), events: libc::POLLIN, revents: 0 },
        libc::pollfd {
            fd: libc::STDIN_FILENO,
            events: if watch_stdin == Some(true) { libc::POLLIN } else { libc::POLLRDHUP },
            revents: 0,
        },
    ];
    let count = if watch_stdin.is_some() { 2 } else { 1 };
    // SAFETY: poll has exclusive access to the initialized prefix until it returns.
    if unsafe { libc::poll(fds.as_mut_ptr(), count, -1) } < 0 {
        return Err(io::Error::last_os_error());
    }
    if fds[0].revents != 0 {
        let mut info = [0; size_of::<libc::signalfd_siginfo>()];
        signals.read_exact(&mut info)?;
        let signo = i32::from_ne_bytes(info.first_chunk().copied().expect("ssi_signo"));
        if matches!(signo, libc::SIGTERM | libc::SIGINT) {
            cancelled.store(true, Ordering::Relaxed);
            if watch_stdin != Some(true) { return Err(io::ErrorKind::BrokenPipe.into()); }
            return Ok(false);
        }
    }
    if watch_stdin == Some(false) && fds[1].revents != 0 { return Err(io::ErrorKind::BrokenPipe.into()); }
    Ok(watch_stdin == Some(true) && fds[1].revents != 0)
}

impl Read for ProtocolInput {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        while !self.cancelled.load(Ordering::Relaxed) {
            if !self.stdin.buffer().is_empty() || poll(&mut self.signals, Some(true), &self.cancelled)? {
                return self.stdin.read(buf);
            }
        }
        Ok(0)
    }
}

fn wait(pid: libc::pid_t, options: i32) -> io::Result<(libc::pid_t, i32)> {
    loop {
        let mut status = 0;
        // SAFETY: waitpid writes a single int into the live status slot.
        let result = unsafe { libc::waitpid(pid, &mut status, options | libc::__WALL) };
        if result >= 0 { return Ok((result, status)); }
        let error = io::Error::last_os_error();
        if error.kind() != io::ErrorKind::Interrupted { return Err(error); }
    }
}

impl Tracee {
    pub fn launch(cancelled: Arc<AtomicBool>) -> io::Result<(Self, ProtocolInput, ProtocolOutput)> {
        let mut args = env::args_os().skip(1);
        let path = args.next().ok_or_else(|| io::Error::other("missing executable path; usage: ir-linux-adapter ELF [ARG ...]"))?;
        let (signals, old) = signal_fd()?;
        let input = ProtocolInput {
            stdin: BufReader::new(File::from(io::stdin().as_fd().try_clone_to_owned()?)),
            signals: signals.try_clone()?,
            cancelled: cancelled.clone(),
        };
        let output = ProtocolOutput {
            stdout: BufWriter::new(io::stdout().lock()),
            cancelled: cancelled.clone(),
        };
        // Treat a bare filename as an ELF path, never a PATH search.
        let mut cmd = Command::new(std::path::Path::new(".").join(&path));
        cmd.arg0(path).args(args).stdin(Stdio::null()).stdout(Stdio::from(io::stderr().as_fd().try_clone_to_owned()?));
        let parent = std::process::id();
        // SAFETY: post-fork uses only scalar syscalls and errno, no locks or
        // allocation. The captured mask has SIGTRAP unblocked. TRACEME needs
        // no local buffers; Command already replaced both protocol descriptors.
        unsafe {
            cmd.pre_exec(move || {
                prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL as libc::c_ulong)?;
                if libc::setpgid(0, 0) < 0
                    || libc::syscall(libc::SYS_close_range, 3 as libc::c_ulong, u32::MAX as libc::c_ulong,
                        libc::CLOSE_RANGE_CLOEXEC as libc::c_ulong) < 0
                    || libc::sigprocmask(libc::SIG_SETMASK, &old, ptr::null_mut()) < 0 {
                    return Err(io::Error::last_os_error());
                }
                if libc::getppid() as u32 != parent {
                    return Err(io::Error::from_raw_os_error(libc::ESRCH));
                }
                ptrace(libc::PTRACE_TRACEME, 0, ptr::null_mut(), ptr::null_mut())?;
                Ok(())
            });
        }
        let pid = cmd.spawn()?.id() as libc::pid_t;
        let mut child = Self { pid, reaped: false, spawned_tids: Vec::new(), signals, cancelled };
        let status = child.wait(false)?;
        if !libc::WIFSTOPPED(status) || libc::WSTOPSIG(status) != libc::SIGTRAP {
            return Err(io::Error::other("could not start tracing: the child did not stop at exec as expected"));
        }
        let mut options = libc::PTRACE_O_EXITKILL | libc::PTRACE_O_TRACEFORK | libc::PTRACE_O_TRACEVFORK
            | libc::PTRACE_O_TRACECLONE | libc::PTRACE_O_TRACEEXEC | libc::PTRACE_O_TRACEEXIT;
        if ir_protocol::IrpbVersion::controller_offer() == ir_protocol::IrpbVersion::V9 {
            options |= libc::PTRACE_O_TRACESYSGOOD;
        }
        child.command(libc::PTRACE_SETOPTIONS, 0, options as u64)?;
        Ok((child, input, output))
    }

    pub fn proc(&self, name: &str) -> String { format!("/proc/{}/{name}", self.pid) }

    fn wait(&mut self, watch_stdin: bool) -> io::Result<i32> {
        loop {
            // SAFETY: waitid fills one native siginfo_t without consuming the
            // status. The child PID still pins its process-group ID here.
            let (ready, exited) = unsafe {
                let mut info: libc::siginfo_t = zeroed();
                let flags = libc::WEXITED | libc::WSTOPPED | libc::WNOWAIT | libc::WNOHANG | libc::__WALL;
                if libc::waitid(libc::P_PID, self.pid as _, &mut info, flags) < 0 {
                    let error = io::Error::last_os_error();
                    if error.kind() == io::ErrorKind::Interrupted { continue; }
                    return Err(error);
                }
                (info.si_pid() != 0, matches!(info.si_code, libc::CLD_EXITED | libc::CLD_KILLED | libc::CLD_DUMPED))
            };
            if ready {
                if exited { self.kill_group(); }
                let (_, status) = wait(self.pid, 0)?;
                self.reaped = libc::WIFEXITED(status) || libc::WIFSIGNALED(status);
                return Ok(status);
            }
            poll(&mut self.signals, watch_stdin.then_some(false), &self.cancelled)?;
        }
    }

    pub fn resume(&mut self, mode: Resume, signal: i32) -> io::Result<Stop> {
        let op = match mode {
            Resume::Step => libc::PTRACE_SINGLESTEP,
            Resume::Continue => libc::PTRACE_CONT,
            Resume::Syscall => libc::PTRACE_SYSCALL,
        };
        self.command(op, 0, signal as u64)?;
        let status = self.wait(true)?;
        if libc::WIFEXITED(status) { return Ok(Stop::Exited(libc::WEXITSTATUS(status))); }
        if libc::WIFSIGNALED(status) { return Ok(Stop::Killed(libc::WTERMSIG(status))); }
        if !libc::WIFSTOPPED(status) {
            return Ok(Stop::Unsupported(UnsupportedEvent::Other));
        }
        let event = status >> 16;
        if event == libc::PTRACE_EVENT_EXIT {
            return Ok(Stop::ExitEvent);
        }
        if matches!(event, libc::PTRACE_EVENT_CLONE | libc::PTRACE_EVENT_FORK | libc::PTRACE_EVENT_VFORK) {
            let mut msg: libc::c_ulong = 0;
            // SAFETY: PTRACE_GETEVENTMSG writes one unsigned long into `msg`.
            let new_tid = unsafe {
                ptrace(libc::PTRACE_GETEVENTMSG, self.pid, ptr::null_mut(), (&raw mut msg).cast())
                    .ok()
                    .and_then(|_| libc::pid_t::try_from(msg).ok())
                    .filter(|&tid| tid > 0)
            };
            if let Some(tid) = new_tid && !self.spawned_tids.contains(&tid) {
                self.spawned_tids.push(tid);
            }
            let kind = match event {
                libc::PTRACE_EVENT_CLONE => UnsupportedEvent::Clone(new_tid),
                libc::PTRACE_EVENT_FORK => UnsupportedEvent::Fork(new_tid),
                libc::PTRACE_EVENT_VFORK => UnsupportedEvent::Vfork(new_tid),
                _ => UnsupportedEvent::Other,
            };
            return Ok(Stop::Unsupported(kind));
        }
        if event == libc::PTRACE_EVENT_EXEC {
            return Ok(Stop::Unsupported(UnsupportedEvent::Exec));
        }
        if event != 0 {
            return Ok(Stop::Unsupported(UnsupportedEvent::Other));
        }
        if libc::WSTOPSIG(status) == (libc::SIGTRAP | 0x80) {
            return Ok(Stop::Syscall(self.syscall_stop()));
        }
        // SAFETY: GETSIGINFO writes exactly one siginfo_t; only inspect it on success.
        unsafe {
            let mut info: libc::siginfo_t = zeroed();
            if ptrace(libc::PTRACE_GETSIGINFO, self.pid, ptr::null_mut(), (&raw mut info).cast()).is_err() {
                return Ok(Stop::Unsupported(UnsupportedEvent::GroupStop(libc::WSTOPSIG(status))));
            }
            Ok(Stop::Signal { signal: libc::WSTOPSIG(status), code: info.si_code })
        }
    }

    // Linux UAPI ptrace_syscall_info: common 24-byte header, followed by
    // entry { nr, args[6] } or exit { rval, is_error }. Never infer phase
    // from -ENOSYS (a perfectly valid syscall result) or a toggling flag.
    fn syscall_stop(&self) -> SyscallStop {
        const GET_SYSCALL_INFO: PtraceRequest = 0x420e;
        const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
        let mut data = [0u64; 11];
        // SAFETY: the kernel copies at most the supplied byte count into data.
        let len = unsafe {
            ptrace(GET_SYSCALL_INFO, self.pid, size_of_val(&data) as VoidPtr, data.as_mut_ptr().cast())
        };
        if (data[0] >> 32) as u32 != AUDIT_ARCH_X86_64 { return SyscallStop::Unknown; }
        match (len, data[0] as u8) {
            (Ok(80..), 1) if data[3] < 0x4000_0000 => SyscallStop::Entry(Syscall {
                number: data[3] as i64,
                args: data[4..10].try_into().expect("six syscall arguments"),
            }),
            (Ok(33..), 2) => SyscallStop::Exit { result: data[3], failed: data[4] as u8 != 0 },
            _ => SyscallStop::Unknown,
        }
    }

    fn command(&self, op: PtraceRequest, addr: u64, data: u64) -> io::Result<u64> {
        // SAFETY: these commands accept only tracee addresses or scalar values
        // in pointer-sized slots; none dereferences a local user buffer.
        unsafe { ptrace(op, self.pid, addr as VoidPtr, data as VoidPtr) }
    }

    pub fn gp(&self) -> io::Result<Gp> {
        // SAFETY: GETREGS writes the native x86-64 register struct into local storage.
        unsafe {
            let mut regs: Gp = zeroed();
            ptrace(libc::PTRACE_GETREGS, self.pid, ptr::null_mut(), (&raw mut regs).cast())?;
            Ok(regs)
        }
    }

    pub fn fp(&self) -> io::Result<Fp> {
        // SAFETY: GETFPREGS writes the native FP struct into local storage.
        unsafe {
            let mut regs: Fp = zeroed();
            ptrace(libc::PTRACE_GETFPREGS, self.pid, ptr::null_mut(), (&raw mut regs).cast())?;
            Ok(regs)
        }
    }

    pub fn set_gp(&self, regs: &Gp) -> io::Result<()> {
        // SAFETY: SETREGS reads this initialized Gp only for the duration of the call.
        unsafe { ptrace(libc::PTRACE_SETREGS, self.pid, ptr::null_mut(), ptr::from_ref(regs).cast_mut().cast())?; }
        Ok(())
    }

    pub fn set_fp(&self, regs: &Fp) -> io::Result<()> {
        // SAFETY: SETFPREGS reads this initialized Fp only for the duration of the call.
        unsafe { ptrace(libc::PTRACE_SETFPREGS, self.pid, ptr::null_mut(), ptr::from_ref(regs).cast_mut().cast())?; }
        Ok(())
    }

    pub fn xstate(&self) -> io::Result<Option<Vec<u8>>> {
        // Linux <linux/elf.h>: NT_X86_XSTATE = 0x202.
        const NT_X86_XSTATE: usize = 0x202;
        const MAX_XSTATE_BYTES: usize = 1 << 20;
        // Grow dynamically if a CPU's XSAVE area fills the buffer (e.g. AVX-512/AMX),
        // so we never truncate extended components before a read-modify-write SETREGSET.
        let mut cap = 4096usize;
        loop {
            let mut buf = vec![0u8; cap];
            let mut iov = libc::iovec { iov_base: buf.as_mut_ptr().cast(), iov_len: buf.len() };
            // SAFETY: GETREGSET writes at most iov.iov_len bytes into buf and updates
            // iov.iov_len to the exact kernel-written length.
            let res = unsafe {
                ptrace(
                    libc::PTRACE_GETREGSET,
                    self.pid,
                    NT_X86_XSTATE as VoidPtr,
                    (&raw mut iov).cast(),
                )
            };
            match res {
                Ok(_) => {
                    if iov.iov_len < 576 || iov.iov_len > buf.len() {
                        return Ok(None);
                    }
                    if iov.iov_len == buf.len() {
                        if cap >= MAX_XSTATE_BYTES {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                "NT_X86_XSTATE exceeds 1 MiB buffer cap",
                            ));
                        }
                        cap *= 2;
                        continue;
                    }
                    buf.truncate(iov.iov_len);
                    return Ok(Some(buf));
                }
                Err(err)
                    if matches!(
                        err.raw_os_error(),
                        Some(libc::EINVAL | libc::EIO | libc::ENOSYS | libc::ENODEV)
                    ) =>
                {
                    return Ok(None);
                }
                Err(err) => return Err(err),
            }
        }
    }

    pub fn set_xstate(&self, buf: &[u8]) -> io::Result<()> {
        const NT_X86_XSTATE: usize = 0x202;
        let mut copy = buf.to_vec();
        let mut iov = libc::iovec { iov_base: copy.as_mut_ptr().cast(), iov_len: copy.len() };
        // SAFETY: SETREGSET reads at most iov.iov_len bytes from copy for the call.
        unsafe {
            ptrace(
                libc::PTRACE_SETREGSET,
                self.pid,
                NT_X86_XSTATE as VoidPtr,
                (&raw mut iov).cast(),
            )?;
        }
        if iov.iov_len != buf.len() {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                format!("NT_X86_XSTATE short write: {} of {} bytes", iov.iov_len, buf.len()),
            ));
        }
        Ok(())
    }

    pub fn read(&self, addr: u64, bytes: &mut [u8]) -> usize {
        let local = libc::iovec { iov_base: bytes.as_mut_ptr().cast(), iov_len: bytes.len() };
        let remote = libc::iovec { iov_base: addr as _, iov_len: bytes.len() };
        // SAFETY: the single local iovec is bounded by an exclusive live slice;
        // the kernel checks the remote address in the child's address space.
        let n = unsafe { libc::process_vm_readv(self.pid, &local, 1, &remote, 1, 0) };
        let mut done = n.max(0) as usize;
        // PEEK also supports execute-only mappings. Never read past a page
        // just to fetch a final unaligned instruction byte.
        while done < bytes.len() {
            let Some(at) = addr.checked_add(done as u64) else { break; };
            let Ok(word) = self.command(libc::PTRACE_PEEKDATA, at & !7, 0) else { break; };
            let offset = (at & 7) as usize;
            let count = (8 - offset).min(bytes.len() - done);
            bytes[done..done + count].copy_from_slice(&word.to_ne_bytes()[offset..offset + count]);
            done += count;
        }
        done
    }

    pub fn write(&self, addr: u64, bytes: &[u8]) -> bool {
        let local = libc::iovec { iov_base: bytes.as_ptr().cast_mut().cast(), iov_len: bytes.len() };
        let remote = libc::iovec { iov_base: addr as _, iov_len: bytes.len() };
        // SAFETY: process_vm_writev only reads the local slice. The kernel
        // validates the remote range and enforces the tracee's write permissions.
        unsafe { libc::process_vm_writev(self.pid, &local, 1, &remote, 1, 0) == bytes.len() as isize }
    }

    pub fn patch(&self, addr: u64, expected: u8, byte: u8) -> io::Result<()> {
        let aligned = addr & !7;
        let mut word = self.command(libc::PTRACE_PEEKDATA, aligned, 0)?.to_ne_bytes();
        let slot = &mut word[(addr & 7) as usize];
        if *slot != expected { return Err(io::Error::other("breakpoint byte changed")); }
        *slot = byte;
        self.command(libc::PTRACE_POKEDATA, aligned, u64::from_ne_bytes(word))?;
        Ok(())
    }

    pub fn set_debug(&self, index: usize, value: u64) -> io::Result<()> {
        self.command(libc::PTRACE_POKEUSER, debug_offset(index), value)?;
        Ok(())
    }

    pub fn take_debug_status(&self) -> io::Result<u64> {
        let status = self.command(libc::PTRACE_PEEKUSER, debug_offset(6), 0)?;
        self.set_debug(6, 0)?;
        Ok(status)
    }

    fn kill_group(&self) {
        // SAFETY: setpgid made this unreaped child the leader of a dedicated
        // group. Never signal that numeric group after releasing its PID.
        unsafe {
            libc::kill(-self.pid, libc::SIGKILL);
            libc::kill(self.pid, libc::SIGKILL);
        }
    }

    pub fn terminate(&mut self) {
        if self.pid == 0 { return; }
        // Kill spawned children/threads first so a vfork parent is unblocked
        // immediately before we kill and reap the main tracee and its group.
        for &tid in &self.spawned_tids {
            // SAFETY: tid is an owned traced child/thread reported by PTRACE_GETEVENTMSG;
            // SIGKILL and CONT pass scalar values, never local pointers.
            unsafe {
                libc::kill(tid, libc::SIGKILL);
                let _ = ptrace(libc::PTRACE_CONT, tid, ptr::null_mut(), libc::SIGKILL as VoidPtr);
            }
        }
        if !self.reaped {
            self.kill_group();
            // SAFETY: wake a stopped tracee so SIGKILL takes effect promptly.
            unsafe {
                let _ = ptrace(libc::PTRACE_CONT, self.pid, ptr::null_mut(), libc::SIGKILL as VoidPtr);
            }
        }
        // A subreaper can inherit untraced children, even ones that have left
        // the group. Deterministically reap owned tasks until ECHILD within a
        // bounded deadline.
        let deadline = Instant::now() + Duration::from_millis(500);
        while Instant::now() < deadline {
            match wait(-1, libc::WNOHANG) {
                Err(err) if err.raw_os_error() == Some(libc::ECHILD) => break,
                Err(_) => break,
                Ok((0, _)) => {
                    for &tid in &self.spawned_tids {
                        // SAFETY: re-poke any newly stopped traced task.
                        unsafe {
                            libc::kill(tid, libc::SIGKILL);
                            let _ = ptrace(libc::PTRACE_CONT, tid, ptr::null_mut(), libc::SIGKILL as VoidPtr);
                        }
                    }
                    std::thread::sleep(Duration::from_millis(1));
                }
                Ok((pid, status)) => {
                    if libc::WIFEXITED(status) || libc::WIFSIGNALED(status) {
                        self.spawned_tids.retain(|&t| t != pid);
                        if pid == self.pid {
                            self.reaped = true;
                        }
                    }
                    if libc::WIFSTOPPED(status) {
                        // SAFETY: wait returned a stopped descendant. CONT injects
                        // SIGKILL as a scalar in the data slot, not a local pointer.
                        unsafe {
                            libc::kill(pid, libc::SIGKILL);
                            let _ = ptrace(libc::PTRACE_CONT, pid, ptr::null_mut(), libc::SIGKILL as VoidPtr);
                        }
                    }
                }
            }
        }
        self.spawned_tids.clear();
        self.pid = 0;
    }
}

fn debug_offset(index: usize) -> u64 {
    (offset_of!(libc::user, u_debugreg) + index * size_of::<u64>()) as u64
}

impl Drop for Tracee {
    fn drop(&mut self) { self.terminate(); }
}
