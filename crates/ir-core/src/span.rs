/// A half-open UTF-8 byte range in the source text.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    /// Returns the one-based line and character column at the start of this span.
    pub fn line_column(self, source: &str) -> (usize, usize) {
        let mut line = 1;
        let mut column = 1;
        for &byte in &source.as_bytes()[..self.start.min(source.len())] {
            if byte == b'\n' {
                line += 1;
                column = 1;
            } else if byte & 0xc0 != 0x80 {
                column += 1;
            }
        }
        (line, column)
    }
}
