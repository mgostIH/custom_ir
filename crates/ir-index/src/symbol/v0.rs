//! Rust v0 path projection (RFC 2603 and the rustc v0 symbol grammar).
//! Generic arguments, impl locations and instantiating crates are parsed but
//! are not lookup components. An impl takes the nominal path of its self type
//! (the principal bound for `dyn`), or the trait's path if Self has no name.

use std::borrow::Cow;

const MAX_DEPTH: u8 = 128;
// Bound the input and the total bytes visited, including re-parsed backrefs.
// A short symbol can encode an exponentially large expansion.
const BYTE_BUDGET: usize = 64 * 1024;
const MAX_PUNYCODE_BYTES: usize = 512;

type Scope<'a> = Option<&'a mut Vec<String>>;

pub(super) fn qualified(text: &str) -> Option<Vec<String>> {
    if text.len() > BYTE_BUDGET { return None; }
    let mut parser = Parser { text, pos: 0, end: text.len(), budget: BYTE_BUDGET, depth: 0 };
    let mut components = Vec::new();
    parser.path(Some(&mut components))?;
    if !matches!(parser.peek(), None | Some(b'.' | b'$')) {
        parser.path(None)?; // optional instantiating crate
    }
    (matches!(parser.peek(), None | Some(b'.' | b'$')) && !components.is_empty()).then_some(components)
}

struct Parser<'a> {
    text: &'a str,
    pos: usize,
    /// A backref can reparse earlier bytes, but not reach its own tag.
    end: usize,
    budget: usize,
    depth: u8,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<u8> {
        (self.pos < self.end).then(|| self.text.as_bytes()[self.pos])
    }

    fn next(&mut self) -> Option<u8> {
        let byte = self.peek()?;
        self.budget = self.budget.checked_sub(1)?;
        self.pos += 1;
        Some(byte)
    }

    fn eat(&mut self, byte: u8) -> Option<bool> {
        if self.peek() != Some(byte) { return Some(false); }
        self.next()?;
        Some(true)
    }

    fn expect(&mut self, byte: u8) -> Option<()> {
        self.eat(byte)?.then_some(())
    }

    fn nested(&mut self, parse: impl FnOnce(&mut Self) -> Option<()>) -> Option<()> {
        if self.depth == MAX_DEPTH { return None; }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
    }

    fn list(&mut self, mut element: impl FnMut(&mut Self) -> Option<()>) -> Option<()> {
        while !self.eat(b'E')? { element(self)?; }
        Some(())
    }

    fn base62(&mut self) -> Option<u64> {
        if self.eat(b'_')? { return Some(0); }
        let mut value = 0u64;
        loop {
            let digit = match self.next()? {
                b'_' => return value.checked_add(1),
                b @ b'0'..=b'9' => b - b'0',
                b @ b'a'..=b'z' => b - b'a' + 10,
                b @ b'A'..=b'Z' => b - b'A' + 36,
                _ => return None,
            };
            value = value.checked_mul(62)?.checked_add(u64::from(digit))?;
        }
    }

    fn optional_number(&mut self, tag: u8) -> Option<()> {
        if self.eat(tag)? { self.base62()?; }
        Some(())
    }

    fn backref(&mut self, tag_at: usize, parse: impl FnOnce(&mut Self) -> Option<()>) -> Option<()> {
        let at = usize::try_from(self.base62()?).ok()?;
        if at >= tag_at { return None; }
        let (pos, end) = (self.pos, self.end);
        self.pos = at;
        self.end = tag_at;
        let result = parse(self);
        self.pos = pos;
        self.end = end;
        result
    }

    fn ident(&mut self) -> Option<Ident<'a>> {
        let puny = self.eat(b'u')?;
        let mut len = usize::from(self.next()?.checked_sub(b'0')?);
        if len > 9 { return None; }
        if len != 0 {
            while let Some(digit @ b'0'..=b'9') = self.peek() {
                self.next()?;
                len = len.checked_mul(10)?.checked_add(usize::from(digit - b'0'))?;
            }
        }
        self.eat(b'_')?;
        let end = self.pos.checked_add(len)?;
        if end > self.end { return None; }
        self.budget = self.budget.checked_sub(len)?;
        let text = self.text.get(self.pos..end)?;
        self.pos = end;
        // Non-ASCII names may be encoded directly as UTF-8. Never treat a
        // separator, control character, or whitespace as part of a name.
        if !text.chars().all(|c| c == '_' || c.is_ascii_alphanumeric()
            || !puny && !c.is_ascii() && !c.is_control() && !c.is_whitespace())
        {
            return None;
        }
        Some(Ident { text, puny })
    }

    fn path(&mut self, mut scope: Scope<'_>) -> Option<()> {
        self.nested(|parser| {
            let start = parser.pos;
            match parser.next()? {
                b'C' => {
                    parser.optional_number(b's')?;
                    let name = parser.ident()?;
                    if name.text.is_empty() { return None; }
                    let rendered = name.decode(scope.is_some())?;
                    if let (Some(parts), Some(name)) = (scope, rendered) { parts.push(name.into_owned()); }
                }
                b'N' => {
                    let namespace = parser.next()?;
                    if !namespace.is_ascii_alphabetic() { return None; }
                    parser.path(scope.as_deref_mut())?;
                    parser.optional_number(b's')?;
                    let name = parser.ident()?.decode(scope.is_some())?;
                    if let (Some(parts), Some(name)) = (scope, name) {
                        if namespace.is_ascii_uppercase() {
                            let label = match namespace {
                                b'C' => Cow::Borrowed("closure"),
                                b'S' => Cow::Borrowed("shim"),
                                other => Cow::Owned(char::from(other).to_string()),
                            };
                            parts.push(if name.is_empty() { format!("{{{label}}}") } else { format!("{{{label}:{name}}}") });
                        } else if !name.is_empty() {
                            parts.push(name.into_owned());
                        }
                    }
                }
                b'M' => {
                    parser.optional_number(b's')?;
                    parser.path(None)?;
                    parser.ty(scope)?;
                }
                tag @ (b'X' | b'Y') => {
                    if tag == b'X' {
                        parser.optional_number(b's')?;
                        parser.path(None)?;
                    }
                    let before = scope.as_ref().map(|parts| parts.len());
                    parser.ty(scope.as_deref_mut())?;
                    parser.path(scope.filter(|parts| Some(parts.len()) == before))?;
                }
                b'I' => {
                    parser.path(scope)?;
                    parser.list(Self::generic)?;
                }
                b'B' => parser.backref(start, |p| p.path(scope))?,
                _ => return None,
            }
            Some(())
        })
    }

    fn generic(&mut self) -> Option<()> {
        if self.eat(b'L')? { self.base62()?; Some(()) }
        else if self.eat(b'K')? { self.constant() }
        else { self.ty(None) }
    }

    fn ty(&mut self, mut scope: Scope<'_>) -> Option<()> {
        self.nested(|parser| {
            let start = parser.pos;
            let tag = parser.peek()?;
            if let Some(name) = primitive(tag) {
                parser.next()?;
                if let Some(parts) = scope && !name.is_empty() { parts.push(name.to_owned()); }
                return Some(());
            }
            if matches!(tag, b'C' | b'M' | b'X' | b'Y' | b'N' | b'I') {
                return parser.path(scope);
            }
            parser.next()?;
            match tag {
                b'B' => parser.backref(start, |p| p.ty(scope)),
                b'R' | b'Q' => {
                    parser.optional_number(b'L')?;
                    parser.ty(None)
                }
                b'S' | b'P' | b'O' => parser.ty(None),
                b'w' => parser.ty(scope),
                b'A' => { parser.ty(None)?; parser.constant() }
                b'T' => parser.list(|p| p.ty(None)),
                b'F' => {
                    parser.optional_number(b'G')?;
                    parser.eat(b'U')?;
                    if parser.eat(b'K')? && !parser.eat(b'C')? {
                        let abi = parser.ident()?;
                        if abi.text.is_empty() || abi.puny || !abi.text.is_ascii() { return None; }
                    }
                    parser.list(|p| p.ty(None))?;
                    parser.ty(None)
                }
                b'D' => {
                    parser.optional_number(b'G')?;
                    parser.list(|p| {
                        p.path(scope.take())?;
                        while p.eat(b'p')? {
                            p.ident()?.decode(false)?;
                            if p.eat(b'K')? { p.constant()?; } else { p.ty(None)?; }
                        }
                        Some(())
                    })?;
                    parser.expect(b'L')?;
                    parser.base62()?;
                    Some(())
                }
                b'W' => { parser.ty(scope)?; parser.pattern() }
                _ => None,
            }
        })
    }

    fn pattern(&mut self) -> Option<()> {
        self.nested(|p| match p.next()? {
            b'R' => { p.constant()?; p.constant() }
            b'O' => { p.pattern()?; p.list(Self::pattern) }
            b'N' | b'u' => Some(()),
            _ => None,
        })
    }

    fn hex(&mut self) -> Option<&'a str> {
        let start = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9' | b'a'..=b'f')) { self.next()?; }
        let data = self.text.get(start..self.pos)?;
        self.expect(b'_')?;
        Some(data)
    }

    fn constant(&mut self) -> Option<()> {
        self.nested(|p| {
            let start = p.pos;
            if matches!(p.peek()?, b'C' | b'M' | b'X' | b'Y' | b'N' | b'I') {
                return p.path(None);
            }
            match p.next()? {
                b'B' => return p.backref(start, Self::constant),
                b'p' => {}
                b'b' => { if !matches!(p.hex()?, "0" | "1") { return None; } }
                b'c' => { char::from_u32(u32::from_str_radix(p.hex()?, 16).ok()?)?; }
                b'h' | b't' | b'm' | b'y' | b'o' | b'j' => { if p.hex()?.is_empty() { return None; } }
                b'a' | b's' | b'l' | b'x' | b'n' | b'i' => {
                    p.eat(b'n')?;
                    if p.hex()?.is_empty() { return None; }
                }
                b'e' => { if !p.hex()?.len().is_multiple_of(2) { return None; } }
                b'R' | b'Q' => p.constant()?,
                b'A' | b'T' => p.list(Self::constant)?,
                b'V' => {
                    p.path(None)?;
                    match p.next()? {
                        b'U' => {}
                        b'T' => p.list(Self::constant)?,
                        b'S' => p.list(|p| {
                            p.optional_number(b's')?;
                            p.ident()?.decode(false)?;
                            p.constant()
                        })?,
                        _ => return None,
                    }
                }
                _ => return None,
            }
            Some(())
        })
    }
}

fn primitive(tag: u8) -> Option<&'static str> {
    Some(match tag {
        b'a' => "i8", b'b' => "bool", b'c' => "char", b'd' => "f64", b'e' => "str", b'f' => "f32",
        b'h' => "u8", b'i' => "isize", b'j' => "usize", b'l' => "i32", b'm' => "u32", b'n' => "i128",
        b'o' => "u128", b's' => "i16", b't' => "u16", b'x' => "i64", b'y' => "u64",
        b'p' | b'u' | b'v' | b'z' => "",
        _ => return None,
    })
}

struct Ident<'a> {
    text: &'a str,
    puny: bool,
}

impl<'a> Ident<'a> {
    fn decode(self, render: bool) -> Option<Option<Cow<'a, str>>> {
        if self.puny { Some(punycode(self.text, render)?.map(Cow::Owned)) }
        else { Some(render.then_some(Cow::Borrowed(self.text))) }
    }
}

/// RFC 3492 Bootstring with Rust's `_` delimiter. A skipped identifier still
/// validates, but needs no buffer: insertion positions depend only on length.
fn punycode(encoded: &str, render: bool) -> Option<Option<String>> {
    if encoded.len() > MAX_PUNYCODE_BYTES { return None; }
    let (basic, tail) = encoded.rsplit_once('_').unwrap_or(("", encoded));
    let mut tail = tail.bytes().peekable();
    tail.peek()?;
    let mut chars = render.then(|| {
        let mut chars = Vec::with_capacity(encoded.len());
        chars.extend(basic.chars());
        chars
    });
    let (mut length, mut scalar, mut index, mut bias) = (basic.len(), 128u32, 0u32, 72u32);
    let mut first = true;
    while tail.peek().is_some() {
        let previous = index;
        let (mut weight, mut radix) = (1u32, 36u32);
        loop {
            let digit = match tail.next()? {
                byte @ b'a'..=b'z' => byte - b'a',
                byte @ b'A'..=b'Z' => byte - b'A',
                byte @ b'0'..=b'9' => byte - b'0' + 26,
                _ => return None,
            };
            let digit = u32::from(digit);
            index = index.checked_add(digit.checked_mul(weight)?)?;
            let threshold = radix.saturating_sub(bias).clamp(1, 26);
            if digit < threshold { break; }
            weight = weight.checked_mul(36 - threshold)?;
            radix += 36;
        }
        length += 1;
        let divisor = u32::try_from(length).ok()?;
        bias = adapt_bias(index - previous, divisor, first);
        first = false;
        scalar = scalar.checked_add(index / divisor)?;
        index %= divisor;
        let ch = char::from_u32(scalar)?;
        if ch.is_control() || ch.is_whitespace() { return None; }
        if let Some(chars) = &mut chars { chars.insert(index as usize, ch); }
        index += 1;
    }
    Some(chars.map(|chars| chars.into_iter().collect()))
}

fn adapt_bias(delta: u32, length: u32, first: bool) -> u32 {
    let mut delta = delta / if first { 700 } else { 2 };
    delta += delta / length;
    let mut steps = 0;
    while delta > 455 {
        delta /= 35;
        steps += 36;
    }
    steps + 36 * delta / (delta + 38)
}
