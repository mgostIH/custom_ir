//! Process boundary for streaming CLI output. Capture the typed error here, before
//! a renderer turns an I/O failure into a diagnostic string.
use std::{fmt, io::{self, Write}};

pub struct CliOutput<W> {
    out: W,
    disconnected: bool,
    /// After a closed stdout, accept and drop further text instead of failing.
    discard: bool,
}

impl<W: Write> CliOutput<W> {
    /// A closed stdout is a successful early end of output, not an analysis
    /// failure. Never classify errors from input, stderr or a file by their text.
    pub fn run<E: fmt::Display>(out: W, render: impl FnOnce(&mut Self) -> Result<(), E>) -> Result<(), String> {
        let mut writer = Self { out, disconnected: false, discard: false };
        let result = render(&mut writer).map_err(|e| e.to_string())
            .and_then(|()| writer.flush().map_err(|e| e.to_string()));
        if writer.disconnected { Ok(()) } else { result }
    }

    /// For a command whose exit status is its verdict: a closed stdout only
    /// drops the remaining text, so `render` still finishes its work (including
    /// requested files) and returns the real outcome. Other errors still fail.
    pub fn run_to_verdict<T, E: fmt::Display>(out: W, render: impl FnOnce(&mut Self) -> Result<T, E>) -> Result<T, String> {
        let mut writer = Self { out, disconnected: false, discard: true };
        let verdict = render(&mut writer).map_err(|e| e.to_string())?;
        writer.flush().map_err(|e| e.to_string())?;
        Ok(verdict)
    }

    fn observe<T>(&mut self, result: io::Result<T>, dropped: T) -> io::Result<T> {
        match result {
            Err(e) if e.kind() == io::ErrorKind::BrokenPipe => {
                self.disconnected = true;
                if self.discard { Ok(dropped) } else { Err(e) }
            }
            result => result,
        }
    }
}

impl<W: Write> Write for CliOutput<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if self.discard && self.disconnected {
            return Ok(buf.len());
        }
        let result = self.out.write(buf);
        self.observe(result, buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        if self.discard && self.disconnected {
            return Ok(());
        }
        let result = self.out.flush();
        self.observe(result, ())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Rejected(io::ErrorKind);
    impl Write for Rejected {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> { Err(self.0.into()) }
        fn flush(&mut self) -> io::Result<()> { Err(self.0.into()) }
    }

    #[test]
    fn closed_pipe_is_not_confused_with_a_failed_query_or_other_io_error() {
        let render = |w: &mut CliOutput<Rejected>| w.write_all(b"record\n").map_err(|e| e.to_string());
        assert_eq!(CliOutput::run(Rejected(io::ErrorKind::BrokenPipe), render), Ok(()));
        assert!(CliOutput::run(Rejected(io::ErrorKind::PermissionDenied), render).is_err());
        let result = CliOutput::run(Vec::new(), |_| Err("broken pipe in input image"));
        assert_eq!(result, Err("broken pipe in input image".to_owned()));
    }

    #[test]
    fn a_verdict_survives_a_closed_pipe_but_not_other_output_errors() {
        let render = |w: &mut CliOutput<Rejected>| -> Result<u8, io::Error> {
            writeln!(w, "header")?;
            w.flush()?;
            writeln!(w, "verdict text")?;
            Ok(1)
        };
        assert_eq!(CliOutput::run_to_verdict(Rejected(io::ErrorKind::BrokenPipe), render), Ok(1));
        assert!(CliOutput::run_to_verdict(Rejected(io::ErrorKind::PermissionDenied), render).is_err());
        let failed = CliOutput::run_to_verdict(Rejected(io::ErrorKind::BrokenPipe), |w| -> Result<u8, String> {
            writeln!(w, "header").map_err(|e| e.to_string())?;
            Err("INCONCLUSIVE: budget".into())
        });
        assert_eq!(failed, Err("INCONCLUSIVE: budget".to_owned()));
    }
}
