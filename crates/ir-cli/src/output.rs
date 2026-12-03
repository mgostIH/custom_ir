//! Process boundary for streaming CLI output. Capture the typed error here, before
//! a renderer turns an I/O failure into a diagnostic string.
use std::{fmt, io::{self, Write}};

pub struct CliOutput<W> {
    out: W,
    disconnected: bool,
}

impl<W: Write> CliOutput<W> {
    /// A closed stdout is a successful early end of output, not an analysis
    /// failure. Never classify errors from input, stderr or a file by their text.
    pub fn run<E: fmt::Display>(out: W, render: impl FnOnce(&mut Self) -> Result<(), E>) -> Result<(), String> {
        let mut writer = Self { out, disconnected: false };
        let result = render(&mut writer).map_err(|e| e.to_string())
            .and_then(|()| writer.flush().map_err(|e| e.to_string()));
        if writer.disconnected { Ok(()) } else { result }
    }

    fn observe<T>(&mut self, result: io::Result<T>) -> io::Result<T> {
        if let Err(e) = &result && e.kind() == io::ErrorKind::BrokenPipe {
            self.disconnected = true;
        }
        result
    }
}

impl<W: Write> Write for CliOutput<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let result = self.out.write(buf);
        self.observe(result)
    }

    fn flush(&mut self) -> io::Result<()> {
        let result = self.out.flush();
        self.observe(result)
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
}
