//! Mnemonic-first IR text. Source locations are tracked independently of the AST.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::{self, Display, Formatter, Write};
use std::str::FromStr;

use crate::ast::{
    Access, BarrierReason, Binary, Binding, Bits, Block, BlockId, Edge, Endian, FpFormat, FpInst,
    FpKind, FpPolicy, Function, Inst, NanPolicy, ObservationOp, Op, Operand, RegId, Term, Tininess, TrapReason,
    Unary, ValueId, Width,
};
use crate::span::Span;

/// Parses one function without verifying it. Errors include a one-based line and column.
///
/// Statements occupy separate lines, and `//` starts a comment. A literal operand carries
/// its width (`0xff:bv8`); a `const` literal can omit it when a result supplies the width.
/// Values can be named (`%acc`) or use an explicit ID (`%42`). Block labels resolve to their
/// definition order. An undefined `bbN` denotes the raw block index `N`.
///
/// Operation attributes are positional, for example `extract[8, bv16]`, `lane_map[bv8, add]`,
/// `read_reg[4, bv32]`, `read_mem[bv32, le, align=4]`, `read_input[4, bv1]` and `havoc[bv8]`.
///
/// `trap` and `trap_exit` accept `unimplemented`, `fp_subnormal`, `fp_rounding_mode`, or `fp_control_state`;
/// `barrier` accepts `fence`. A decimal reason always denotes an architecture-specific code.
///
/// FP instructions end their attribute list with `ieee` or an explicit policy such as
/// `daz=on, ftz=off, nan=canonical, tininess=before, trap_subnormal=on`.
/// `nan=first_negative` propagates the first NaN but defaults to a negative canonical NaN.
/// Conversion attributes are source first: `ftoi[f32, signed, bv16, ieee]`,
/// `itof[unsigned, bv64, f64, ieee]`, and `fconvert[f32, f64, ieee]`.
/// The final operand is a `bv3` rounding mode, and the final result is `bv5` flags.
pub fn parse(source: &str) -> Result<Function, String> {
    Ok(parse_with_names(source)?.0)
}

/// The source names of a parsed function: block labels and named (`%name`) values, with
/// the IDs the parser gave them. Numbered values (`%7`) keep their numbers and are not
/// listed.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Names {
    pub blocks: BTreeMap<String, BlockId>,
    pub values: BTreeMap<String, ValueId>,
}

/// [`parse`], also returning the source names.
pub fn parse_with_names(source: &str) -> Result<(Function, Names), String> {
    Parser::new(source).function()
}

#[derive(Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    span: Span,
    line_break: bool,
}

struct Lexer<'a> {
    source: &'a str,
    offset: usize,
}

impl<'a> Lexer<'a> {
    fn new(source: &'a str) -> Self {
        Self { source, offset: 0 }
    }

    fn next(&mut self) -> Token<'a> {
        let source = self.source.as_bytes();
        let mut line_break = false;
        let mut i = self.offset;
        loop {
            match source.get(i..) {
                Some([b'/', b'/', ..]) => {
                    i += 2;
                    while i < source.len() && source[i] != b'\n' {
                        i += 1;
                    }
                }
                Some([c, ..]) if c.is_ascii_whitespace() => {
                    line_break |= *c == b'\n';
                    i += 1;
                }
                _ => break,
            }
        }
        let start = i;
        match &source[i..] {
            [] => {}
            [b'-', b'>', ..] => i += 2,
            [b'@', b'"', ..] => {
                i += 2;
                while let Some(&c) = source.get(i) {
                    i += 1;
                    if c == b'"' {
                        break;
                    }
                    if c == b'\\' && i < source.len() {
                        i += 1;
                    }
                }
            }
            [c, ..] if punctuation(*c) => i += 1,
            _ => {
                i += 1;
                while let Some([c, ..]) = source.get(i..) {
                    if c.is_ascii_whitespace()
                        || punctuation(*c)
                        || matches!(&source[i..], [b'/', b'/', ..] | [b'-', b'>', ..])
                    {
                        break;
                    }
                    i += 1;
                }
            }
        }
        self.offset = i;
        Token {
            text: &self.source[start..i],
            span: Span { start, end: i },
            line_break,
        }
    }
}

fn punctuation(byte: u8) -> bool {
    matches!(
        byte,
        b'(' | b')' | b'[' | b']' | b'{' | b'}' | b',' | b':' | b'='
    )
}

fn identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
}

fn decimal(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit())
}

fn unquote(text: &str) -> Result<String, &'static str> {
    let body = text
        .strip_suffix('"')
        .ok_or("unterminated quoted function name")?;
    let mut name = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(ch) = chars.next() {
        name.push(if ch == '\\' {
            match chars.next() {
                Some('"') => '"',
                Some('\\') => '\\',
                Some('n') => '\n',
                Some('r') => '\r',
                Some('t') => '\t',
                Some('u') => {
                    let (hex, rest) = chars
                        .as_str()
                        .strip_prefix('{')
                        .and_then(|tail| tail.split_once('}'))
                        .ok_or("expected `\\u{…}` in function name")?;
                    let scalar = u32::from_str_radix(hex, 16)
                        .ok()
                        .and_then(char::from_u32)
                        .ok_or("invalid Unicode escape in function name")?;
                    chars = rest.chars();
                    scalar
                }
                Some(_) => return Err("invalid escape in function name"),
                None => return Err("unterminated escape in function name"),
            }
        } else {
            ch
        });
    }
    Ok(name)
}

struct ValueNames<'a> {
    reserved: HashSet<u32>,
    names: HashMap<&'a str, ValueId>,
    next_id: u64,
}

impl<'a> ValueNames<'a> {
    fn new(source: &'a str) -> Self {
        // Reserve explicitly numbered values even when their first mention follows a name.
        let mut lexer = Lexer::new(source);
        let mut reserved = HashSet::new();
        loop {
            let token = lexer.next();
            if token.text.is_empty() {
                break;
            }
            if let Some(id) = token.text.strip_prefix('%').filter(|text| decimal(text))
                && let Ok(id) = id.parse()
            {
                reserved.insert(id);
            }
        }
        Self {
            reserved,
            names: HashMap::new(),
            next_id: 0,
        }
    }

    fn resolve(&mut self, name: &'a str) -> Option<ValueId> {
        if let Some(&id) = self.names.get(name) {
            return Some(id);
        }
        while let Ok(id) = u32::try_from(self.next_id) {
            self.next_id += 1;
            if !self.reserved.contains(&id) {
                let id = ValueId(id);
                self.names.insert(name, id);
                return Some(id);
            }
        }
        None
    }
}

struct Parser<'a> {
    lexer: Lexer<'a>,
    head: Token<'a>,
    value_names: Option<ValueNames<'a>>,
    block_defs: HashMap<&'a str, BlockId>,
    block_refs: Vec<Token<'a>>,
}

impl<'a> Parser<'a> {
    fn new(source: &'a str) -> Self {
        let mut lexer = Lexer::new(source);
        let head = lexer.next();
        Self {
            lexer,
            head,
            value_names: None,
            block_defs: HashMap::new(),
            block_refs: Vec::new(),
        }
    }

    fn next(&mut self) -> Token<'a> {
        std::mem::replace(&mut self.head, self.lexer.next())
    }

    fn error(&self, token: Token<'_>, message: impl Display) -> String {
        let (line, column) = token.span.line_column(self.lexer.source);
        format!("{line}:{column}: {message}")
    }

    fn expected(&self, token: Token<'_>, want: impl Display) -> String {
        let found = token.text;
        if found.is_empty() {
            self.error(token, format_args!("expected {want}, found end of input"))
        } else {
            self.error(token, format_args!("expected {want}, found {found:?}"))
        }
    }

    fn take(&mut self, text: &str) -> bool {
        if self.head.text != text {
            return false;
        }
        self.next();
        true
    }

    fn expect(&mut self, text: &str) -> Result<(), String> {
        if self.take(text) {
            Ok(())
        } else {
            Err(self.expected(self.head, format_args!("{text:?}")))
        }
    }

    fn at_statement_end(&self) -> bool {
        self.head.line_break || matches!(self.head.text, "}" | "")
    }

    fn statement_end(&self) -> Result<(), String> {
        if self.at_statement_end() {
            Ok(())
        } else {
            Err(self.expected(self.head, "the end of the statement"))
        }
    }

    fn list<T>(
        &mut self,
        mut item: impl FnMut(&mut Self) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        let mut items = vec![item(self)?];
        while self.take(",") {
            items.push(item(self)?);
        }
        Ok(items)
    }

    fn parens<T>(
        &mut self,
        item: impl FnMut(&mut Self) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        self.expect("(")?;
        if self.take(")") {
            return Ok(Vec::new());
        }
        let items = self.list(item)?;
        self.expect(")")?;
        Ok(items)
    }

    fn brackets<T>(
        &mut self,
        fields: impl FnOnce(&mut Self) -> Result<T, String>,
    ) -> Result<T, String> {
        self.expect("[")?;
        let fields = fields(self)?;
        self.expect("]")?;
        Ok(fields)
    }

    fn number<T: FromStr>(&mut self) -> Result<T, String> {
        self.number_expected("an unsigned decimal integer")
    }

    fn number_expected<T: FromStr>(&mut self, expected: &str) -> Result<T, String> {
        let token = self.next();
        if decimal(token.text) {
            token
                .text
                .parse()
                .map_err(|_| self.error(token, "integer is out of range"))
        } else {
            Err(self.expected(token, expected))
        }
    }

    fn trap_reason(&mut self) -> Result<TrapReason, String> {
        let reason = match self.head.text {
            "unimplemented" => TrapReason::Unimplemented,
            "fp_subnormal" => TrapReason::FpSubnormal,
            "fp_control_state" => TrapReason::FpControlState,
            "fp_rounding_mode" => TrapReason::FpRoundingMode,
            _ => {
                return self
                    .number_expected("a trap reason or architecture code")
                    .map(TrapReason::Arch);
            }
        };
        self.next();
        Ok(reason)
    }

    fn barrier_reason(&mut self) -> Result<BarrierReason, String> {
        if self.take("fence") {
            Ok(BarrierReason::Fence)
        } else {
            self.number_expected("`fence` or an architecture code")
                .map(BarrierReason::Arch)
        }
    }

    fn width(&mut self) -> Result<Width, String> {
        let token = self.next();
        token
            .text
            .strip_prefix("bv")
            .filter(|text| decimal(text))
            .and_then(|text| text.parse().ok())
            .and_then(Width::new)
            .ok_or_else(|| self.expected(token, "a bitvector type such as bv32"))
    }

    fn name(&mut self) -> Result<String, String> {
        let token = self.next();
        if let Some(quoted) = token.text.strip_prefix("@\"") {
            return unquote(quoted).map_err(|error| self.error(token, error));
        }
        token
            .text
            .strip_prefix('@')
            .filter(|name| identifier(name))
            .map(str::to_owned)
            .ok_or_else(|| self.expected(token, "an @function name"))
    }

    fn value_id(&mut self) -> Result<ValueId, String> {
        let token = self.next();
        if let Some(name) = token.text.strip_prefix('%') {
            if decimal(name) {
                return name
                    .parse()
                    .map(ValueId)
                    .map_err(|_| self.error(token, "value ID is out of range"));
            }
            if identifier(name) {
                let source = self.lexer.source;
                return self
                    .value_names
                    .get_or_insert_with(|| ValueNames::new(source))
                    .resolve(name)
                    .ok_or_else(|| self.error(token, "no more value IDs are available"));
            }
        }
        Err(self.expected(token, "a %value identifier"))
    }

    fn binding(&mut self) -> Result<Binding, String> {
        let id = self.value_id()?;
        self.expect(":")?;
        Ok(Binding {
            id,
            width: self.width()?,
        })
    }

    fn literal(&mut self, inferred_width: Option<Width>) -> Result<Bits, String> {
        let token = self.next();
        let width = if self.take(":") {
            self.width()?
        } else {
            inferred_width.ok_or_else(|| self.error(token, "literal needs a `:bvN` type"))?
        };
        Bits::parse(width, token.text).map_err(|error| self.error(token, error))
    }

    fn operand(&mut self) -> Result<Operand, String> {
        if self.head.text.starts_with('%') {
            self.value_id().map(Operand::Value)
        } else {
            self.literal(None).map(Operand::Imm)
        }
    }

    fn operands(&mut self) -> Result<Vec<Operand>, String> {
        if self.at_statement_end() {
            Ok(Vec::new())
        } else {
            self.list(Self::operand)
        }
    }

    fn number_width<T: FromStr>(&mut self) -> Result<(T, Width), String> {
        let number = self.number()?;
        self.expect(",")?;
        Ok((number, self.width()?))
    }

    fn access(&mut self) -> Result<Access, String> {
        let width = self.width()?;
        self.expect(",")?;
        let endian = match self.next() {
            Token { text: "le", .. } => Endian::Little,
            Token { text: "be", .. } => Endian::Big,
            token => return Err(self.expected(token, "`le` or `be`")),
        };
        self.expect(",")?;
        self.expect("align")?;
        self.expect("=")?;
        Ok(Access {
            width,
            endian,
            align: self.number()?,
        })
    }

    fn fp_format(&mut self) -> Result<FpFormat, String> {
        let token = self.next();
        match token.text {
            "f32" => Ok(FpFormat::F32),
            "f64" => Ok(FpFormat::F64),
            _ => Err(self.expected(token, "`f32` or `f64`")),
        }
    }

    fn fp_int(&mut self) -> Result<(Width, bool), String> {
        let token = self.next();
        let signed = match token.text {
            "signed" => true,
            "unsigned" => false,
            _ => return Err(self.expected(token, "`signed` or `unsigned`")),
        };
        self.expect(",")?;
        Ok((self.width()?, signed))
    }

    fn fp_toggle(&mut self, name: &str) -> Result<bool, String> {
        self.expect(name)?;
        self.expect("=")?;
        let token = self.next();
        match token.text {
            "on" => Ok(true),
            "off" => Ok(false),
            _ => Err(self.expected(token, "`on` or `off`")),
        }
    }

    fn fp_policy(&mut self) -> Result<FpPolicy, String> {
        if self.take("ieee") {
            return Ok(FpPolicy::default());
        }
        let daz = self.fp_toggle("daz")?;
        self.expect(",")?;
        let ftz = self.fp_toggle("ftz")?;
        self.expect(",")?;
        self.expect("nan")?;
        self.expect("=")?;
        let token = self.next();
        let nan = match token.text {
            "first" => NanPolicy::First,
            "first_negative" => NanPolicy::FirstNegative,
            "canonical" => NanPolicy::Canonical,
            _ => return Err(self.expected(token, "`first`, `first_negative`, or `canonical`")),
        };
        self.expect(",")?;
        self.expect("tininess")?;
        self.expect("=")?;
        let token = self.next();
        let tininess = match token.text {
            "before" => Tininess::Before,
            "after" => Tininess::After,
            _ => return Err(self.expected(token, "`before` or `after`")),
        };
        self.expect(",")?;
        let trap_subnormal = self.fp_toggle("trap_subnormal")?;
        Ok(FpPolicy {
            daz,
            ftz,
            nan,
            tininess,
            trap_subnormal,
        })
    }

    fn fp(&mut self, kind: FpKind) -> Result<Op, String> {
        self.fp_with(|p| Ok((p.fp_format()?, kind)))
    }

    fn fp_with(
        &mut self,
        fields: impl FnOnce(&mut Self) -> Result<(FpFormat, FpKind), String>,
    ) -> Result<Op, String> {
        self.brackets(|p| {
            let (format, kind) = fields(p)?;
            p.expect(",")?;
            Ok(Op::Fp(FpInst {
                kind,
                format,
                policy: p.fp_policy()?,
            }))
        })
    }

    fn op(&mut self, mnemonic: Token<'_>) -> Result<Op, String> {
        Ok(match mnemonic.text {
            "adc" => Op::Adc,
            "sbb" => Op::Sbb,
            "select" => Op::Select,
            "extract" => {
                let (lo, width) = self.brackets(Self::number_width)?;
                Op::Extract { lo, width }
            }
            "concat" => Op::Concat,
            "zext" => Op::ZExt(self.brackets(Self::width)?),
            "sext" => Op::SExt(self.brackets(Self::width)?),
            "trunc" => Op::Trunc(self.brackets(Self::width)?),
            "lane_map" => self.brackets(|p| {
                let lane = p.width()?;
                p.expect(",")?;
                let token = p.next();
                let op = binary(token.text).ok_or_else(|| p.expected(token, "a binary opcode"))?;
                Ok(Op::LaneMap { lane, op })
            })?,
            "byte_select" => Op::ByteSelect,
            "fadd" => self.fp(FpKind::Add)?,
            "fsub" => self.fp(FpKind::Sub)?,
            "fmul" => self.fp(FpKind::Mul)?,
            "fdiv" => self.fp(FpKind::Div)?,
            "fsqrt" => self.fp(FpKind::Sqrt)?,
            "ffma" => self.fp(FpKind::Fma)?,
            "feq" => self.fp(FpKind::Eq)?,
            "flt" => self.fp(FpKind::Lt)?,
            "fle" => self.fp(FpKind::Le)?,
            "funordered" => self.fp(FpKind::Unordered)?,
            "ftoi" => self.fp_with(|p| {
                let format = p.fp_format()?;
                p.expect(",")?;
                let (width, signed) = p.fp_int()?;
                Ok((format, FpKind::ToInt { width, signed }))
            })?,
            "itof" => self.fp_with(|p| {
                let (width, signed) = p.fp_int()?;
                p.expect(",")?;
                Ok((p.fp_format()?, FpKind::FromInt { width, signed }))
            })?,
            "fconvert" => self.fp_with(|p| {
                let src = p.fp_format()?;
                p.expect(",")?;
                Ok((src, FpKind::Convert(p.fp_format()?)))
            })?,
            "require_concrete" => Op::Observe(ObservationOp::RequireConcrete(self.brackets(Self::width)?)),
            "require_valid" | "invalidate" | "write_status" => {
                let slot = crate::observation::StatusSlot::new(self.brackets(Self::number)?)
                    .map_err(|error| self.error(mnemonic, error))?;
                Op::Observe(match mnemonic.text {
                    "require_valid" => ObservationOp::RequireValid(slot),
                    "invalidate" => ObservationOp::Invalidate(slot),
                    _ => ObservationOp::WriteStatus(slot),
                })
            }
            "read_reg" | "write_reg" => {
                let (reg, width) = self.brackets(Self::number_width)?;
                if mnemonic.text == "read_reg" {
                    Op::ReadReg(RegId(reg), width)
                } else {
                    Op::WriteReg(RegId(reg), width)
                }
            }
            "read_mem" => Op::ReadMem(self.brackets(Self::access)?),
            "write_mem" => Op::WriteMem(self.brackets(Self::access)?),
            "read_input" => {
                let (id, width) = self.brackets(Self::number_width)?;
                Op::ReadInput(id, width)
            }
            "havoc" => Op::Havoc(self.brackets(Self::width)?),
            "trap" => Op::Trap(self.brackets(Self::trap_reason)?),
            "barrier" => Op::Barrier(self.brackets(Self::barrier_reason)?),
            "device_read" | "device_write" => {
                let (device, width) = self.brackets(Self::number_width)?;
                if mnemonic.text == "device_read" {
                    Op::DeviceRead(device, width)
                } else {
                    Op::DeviceWrite(device, width)
                }
            }
            _ => {
                if let Some(op) = binary(mnemonic.text) {
                    Op::Binary(op)
                } else if let Some(op) = Unary::ALL
                    .iter()
                    .copied()
                    .find(|op| op.name() == mnemonic.text)
                {
                    Op::Unary(op)
                } else {
                    return Err(
                        self.error(mnemonic, format_args!("unknown opcode {:?}", mnemonic.text))
                    );
                }
            }
        })
    }

    fn inst(&mut self) -> Result<Inst, String> {
        let results = if self.head.text.starts_with('%') {
            let results = self.list(Self::binding)?;
            self.expect("=")?;
            results
        } else {
            Vec::new()
        };
        let mnemonic = self.next();
        let (op, args) = if mnemonic.text == "const" {
            let value = self.literal(results.first().map(|binding| binding.width))?;
            let args = if self.take(",") {
                self.list(Self::operand)?
            } else {
                Vec::new()
            };
            (Op::Const(value), args)
        } else {
            (self.op(mnemonic)?, self.operands()?)
        };
        self.statement_end()?;
        Ok(Inst { results, op, args })
    }

    fn label(&mut self) -> Result<Token<'a>, String> {
        let token = self.next();
        if identifier(token.text) {
            Ok(token)
        } else {
            Err(self.expected(token, "a block label"))
        }
    }

    fn edge(&mut self) -> Result<Edge, String> {
        let label = self.label()?;
        // Keep the label token until all definitions (including forward targets) are known.
        let index = u32::try_from(self.block_refs.len())
            .map_err(|_| self.error(label, "too many block references"))?;
        self.block_refs.push(label);
        let args = if self.head.text == "(" {
            self.parens(Self::operand)?
        } else {
            Vec::new()
        };
        Ok(Edge {
            block: BlockId(index),
            args,
        })
    }

    fn term(&mut self) -> Result<Term, String> {
        let mnemonic = self.next();
        let term = match mnemonic.text {
            "jump" => Term::Jump(self.edge()?),
            "br_if" => {
                let cond = self.operand()?;
                self.expect(",")?;
                let yes = self.edge()?;
                self.expect(",")?;
                Term::BranchIf {
                    cond,
                    yes,
                    no: self.edge()?,
                }
            }
            "indirect_jump" | "call" => {
                let context = self.operand()?;
                self.expect(",")?;
                let target = self.operand()?;
                if mnemonic.text == "call" {
                    self.expect(",")?;
                    Term::Call {
                        context,
                        target,
                        continuation: self.edge()?,
                    }
                } else {
                    Term::IndirectJump { context, target }
                }
            }
            "ret" => Term::Return(self.operands()?),
            "trap_exit" => Term::TrapExit(self.brackets(Self::trap_reason)?),
            _ => return Err(self.expected(mnemonic, "a terminator")),
        };
        self.statement_end()?;
        Ok(term)
    }

    fn block(&mut self, index: usize) -> Result<Block, String> {
        let label = self.label()?;
        let index = u32::try_from(index).map_err(|_| self.error(label, "too many blocks"))?;
        if self.block_defs.insert(label.text, BlockId(index)).is_some() {
            return Err(self.error(
                label,
                format_args!("duplicate block label {:?}", label.text),
            ));
        }
        let params = if self.head.text == "(" {
            self.parens(Self::binding)?
        } else {
            Vec::new()
        };
        self.expect(":")?;
        let mut insts = Vec::new();
        loop {
            match self.head.text {
                "jump" | "br_if" | "indirect_jump" | "call" | "ret" | "trap_exit" => break,
                "}" | "" => return Err(self.expected(self.head, "a terminator")),
                _ => insts.push(self.inst()?),
            }
        }
        Ok(Block {
            params,
            insts,
            term: self.term()?,
        })
    }

    fn resolve_edge(&self, edge: &mut Edge) -> Result<(), String> {
        let token = self.block_refs[edge.block.0 as usize];
        edge.block = if let Some(&block) = self.block_defs.get(token.text) {
            block
        } else if let Some(id) = token.text.strip_prefix("bb").filter(|text| decimal(text)) {
            BlockId(
                id.parse()
                    .map_err(|_| self.error(token, "block ID is out of range"))?,
            )
        } else {
            return Err(self.error(token, format_args!("unknown block label {:?}", token.text)));
        };
        Ok(())
    }

    fn function(mut self) -> Result<(Function, Names), String> {
        self.expect("fn")?;
        let name = self.name()?;
        let params = self.parens(Self::binding)?;
        self.expect("->")?;
        let returns = if self.head.text == "(" {
            self.parens(Self::width)?
        } else {
            vec![self.width()?]
        };
        self.expect("{")?;
        let mut blocks = Vec::new();
        while !self.take("}") {
            blocks.push(self.block(blocks.len())?);
        }
        if !self.head.text.is_empty() {
            return Err(self.expected(self.head, "end of input"));
        }
        for block in &mut blocks {
            match &mut block.term {
                Term::Jump(edge)
                | Term::Call {
                    continuation: edge, ..
                } => self.resolve_edge(edge)?,
                Term::BranchIf { yes, no, .. } => {
                    self.resolve_edge(yes)?;
                    self.resolve_edge(no)?;
                }
                Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => {}
            }
        }
        let names = Names {
            blocks: self.block_defs.iter().map(|(&name, &id)| (name.to_owned(), id)).collect(),
            values: self
                .value_names
                .iter()
                .flat_map(|v| v.names.iter().map(|(&name, &id)| (name.to_owned(), id)))
                .collect(),
        };
        Ok((
            Function {
                name,
                params,
                returns,
                blocks,
            },
            names,
        ))
    }
}

fn binary(mnemonic: &str) -> Option<Binary> {
    Binary::ALL.iter().copied().find(|op| op.name() == mnemonic)
}

impl Display for Function {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("fn @")?;
        name(f, &self.name)?;
        parens(f, &self.params, binding)?;
        f.write_str(" -> ")?;
        if let [result] = self.returns.as_slice() {
            result.fmt(f)?;
        } else {
            parens(f, &self.returns, |f, width| width.fmt(f))?;
        }
        writeln!(f, " {{")?;
        for (index, block) in self.blocks.iter().enumerate() {
            if index != 0 {
                writeln!(f)?;
            }
            write!(f, "  bb{index}")?;
            if !block.params.is_empty() {
                parens(f, &block.params, binding)?;
            }
            writeln!(f, ":")?;
            for inst in &block.insts {
                f.write_str("    ")?;
                instruction(f, inst, None)?;
                writeln!(f)?;
            }
            f.write_str("    ")?;
            term(f, &block.term)?;
            writeln!(f)?;
        }
        writeln!(f, "}}")
    }
}

fn name(f: &mut Formatter<'_>, name: &str) -> fmt::Result {
    if identifier(name) {
        return f.write_str(name);
    }
    f.write_char('"')?;
    for ch in name.chars() {
        match ch {
            '"' => f.write_str("\\\"")?,
            '\\' => f.write_str("\\\\")?,
            '\n' => f.write_str("\\n")?,
            '\r' => f.write_str("\\r")?,
            '\t' => f.write_str("\\t")?,
            ch if ch.is_control() => write!(f, "{}", ch.escape_unicode())?,
            ch => f.write_char(ch)?,
        }
    }
    f.write_char('"')
}

impl Display for Binding {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        binding(f, self)
    }
}

impl Display for Operand {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        operand(f, self)
    }
}

impl Display for Term {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        term(f, self)
    }
}

impl Display for Inst {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        instruction(f, self, None)
    }
}

/// Render a mnemonic instruction, substituting names only for known registers.
/// With names, the result is for display, not for the numeric-register parser.
pub fn display_inst<'a>(
    inst: &'a Inst,
    reg_name: Option<&'a (dyn Fn(RegId) -> Option<&'static str> + 'a)>,
) -> impl Display + 'a {
    struct Named<'a> {
        inst: &'a Inst,
        reg_name: Option<&'a (dyn Fn(RegId) -> Option<&'static str> + 'a)>,
    }

    impl Display for Named<'_> {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            instruction(f, self.inst, self.reg_name)
        }
    }

    Named { inst, reg_name }
}

fn binding(f: &mut Formatter<'_>, binding: &Binding) -> fmt::Result {
    write!(f, "%{}: {}", binding.id.0, binding.width)
}

// Keep Display for Bits decimal: the SMT exporter uses it inside `(_ bvN W)`.
// This policy belongs to mnemonic IR, not to the underlying number.
fn literal(f: &mut Formatter<'_>, bits: &Bits) -> fmt::Result {
    let digits = usize::from(bits.width().bits().div_ceil(4));
    if let Some(wide) = bits.as_biguint()
        && wide.bits() > 8
    {
        write!(f, "0x{wide:0digits$x}")
    } else if bits.low_u64() >= 256 {
        write!(f, "0x{:0digits$x}", bits.low_u64())
    } else {
        write!(f, "{}", bits.low_u64())
    }
}

fn operand(f: &mut Formatter<'_>, operand: &Operand) -> fmt::Result {
    match operand {
        Operand::Value(id) => write!(f, "%{}", id.0),
        Operand::Imm(bits) => {
            literal(f, bits)?;
            write!(f, ":{}", bits.width())
        }
    }
}

fn list<T>(
    f: &mut Formatter<'_>,
    items: &[T],
    item: impl Fn(&mut Formatter<'_>, &T) -> fmt::Result,
) -> fmt::Result {
    if let Some((first, rest)) = items.split_first() {
        item(f, first)?;
        for next in rest {
            f.write_str(", ")?;
            item(f, next)?;
        }
    }
    Ok(())
}

fn parens<T>(
    f: &mut Formatter<'_>,
    items: &[T],
    item: impl Fn(&mut Formatter<'_>, &T) -> fmt::Result,
) -> fmt::Result {
    f.write_char('(')?;
    list(f, items, item)?;
    f.write_char(')')
}

fn access(f: &mut Formatter<'_>, access: &Access) -> fmt::Result {
    let endian = match access.endian {
        Endian::Little => "le",
        Endian::Big => "be",
    };
    write!(f, "[{}, {endian}, align={}]", access.width, access.align)
}

fn fp_format_name(format: FpFormat) -> &'static str {
    match format {
        FpFormat::F32 => "f32",
        FpFormat::F64 => "f64",
    }
}

fn fp_policy(f: &mut Formatter<'_>, policy: FpPolicy) -> fmt::Result {
    if policy == FpPolicy::default() {
        return f.write_str("ieee");
    }
    let toggle = |enabled| if enabled { "on" } else { "off" };
    let nan = match policy.nan {
        NanPolicy::First => "first",
        NanPolicy::FirstNegative => "first_negative",
        NanPolicy::Canonical => "canonical",
    };
    let tininess = match policy.tininess {
        Tininess::Before => "before",
        Tininess::After => "after",
    };
    write!(
        f,
        "daz={}, ftz={}, nan={nan}, tininess={tininess}, trap_subnormal={}",
        toggle(policy.daz),
        toggle(policy.ftz),
        toggle(policy.trap_subnormal)
    )
}

fn fp(f: &mut Formatter<'_>, inst: FpInst) -> fmt::Result {
    let format = fp_format_name(inst.format);
    let signedness = |signed| if signed { "signed" } else { "unsigned" };
    match inst.kind {
        FpKind::Add => write!(f, "fadd[{format}")?,
        FpKind::Sub => write!(f, "fsub[{format}")?,
        FpKind::Mul => write!(f, "fmul[{format}")?,
        FpKind::Div => write!(f, "fdiv[{format}")?,
        FpKind::Sqrt => write!(f, "fsqrt[{format}")?,
        FpKind::Fma => write!(f, "ffma[{format}")?,
        FpKind::Eq => write!(f, "feq[{format}")?,
        FpKind::Lt => write!(f, "flt[{format}")?,
        FpKind::Le => write!(f, "fle[{format}")?,
        FpKind::Unordered => write!(f, "funordered[{format}")?,
        FpKind::ToInt { width, signed } => {
            write!(f, "ftoi[{format}, {}, {width}", signedness(signed))?;
        }
        FpKind::FromInt { width, signed } => {
            write!(f, "itof[{}, {width}, {format}", signedness(signed))?;
        }
        FpKind::Convert(dst) => write!(f, "fconvert[{format}, {}", fp_format_name(dst))?,
    }
    f.write_str(", ")?;
    fp_policy(f, inst.policy)?;
    f.write_char(']')
}

fn instruction(
    f: &mut Formatter<'_>,
    inst: &Inst,
    reg_name: Option<&dyn Fn(RegId) -> Option<&'static str>>,
) -> fmt::Result {
    if !inst.results.is_empty() {
        list(f, &inst.results, binding)?;
        f.write_str(" = ")?;
    }
    match &inst.op {
        Op::Const(bits) => {
            f.write_str("const ")?;
            literal(f, bits)?;
            if !inst
                .results
                .first()
                .is_some_and(|binding| binding.width == bits.width())
            {
                write!(f, ":{}", bits.width())?;
            }
            if !inst.args.is_empty() {
                f.write_str(", ")?;
            }
            return list(f, &inst.args, operand);
        }
        Op::Unary(op) => f.write_str(op.name())?,
        Op::Binary(op) => f.write_str(op.name())?,
        Op::Adc => f.write_str("adc")?,
        Op::Sbb => f.write_str("sbb")?,
        Op::Select => f.write_str("select")?,
        Op::Extract { lo, width } => write!(f, "extract[{lo}, {width}]")?,
        Op::Concat => f.write_str("concat")?,
        Op::ZExt(width) => write!(f, "zext[{width}]")?,
        Op::SExt(width) => write!(f, "sext[{width}]")?,
        Op::Trunc(width) => write!(f, "trunc[{width}]")?,
        Op::LaneMap { lane, op } => write!(f, "lane_map[{lane}, {}]", op.name())?,
        Op::ByteSelect => f.write_str("byte_select")?,
        Op::Fp(inst) => fp(f, *inst)?,
        Op::Observe(observer) => match observer {
            ObservationOp::RequireConcrete(w) => write!(f, "require_concrete[{w}]")?,
            ObservationOp::RequireValid(s) => write!(f, "require_valid[{}]", s.index())?,
            ObservationOp::Invalidate(s) => write!(f, "invalidate[{}]", s.index())?,
            ObservationOp::WriteStatus(s) => write!(f, "write_status[{}]", s.index())?,
        },
        Op::ReadReg(reg, width) | Op::WriteReg(reg, width) => {
            f.write_str(if matches!(inst.op, Op::ReadReg(..)) { "read_reg[" } else { "write_reg[" })?;
            if let Some(name) = reg_name.and_then(|lookup| lookup(*reg)) {
                write!(f, "{name}, {width}]")?;
            } else {
                write!(f, "{}, {width}]", reg.0)?;
            }
        }
        Op::ReadMem(attrs) => {
            f.write_str("read_mem")?;
            access(f, attrs)?;
        }
        Op::WriteMem(attrs) => {
            f.write_str("write_mem")?;
            access(f, attrs)?;
        }
        Op::ReadInput(id, width) => write!(f, "read_input[{id}, {width}]")?,
        Op::Havoc(width) => write!(f, "havoc[{width}]")?,
        Op::Trap(reason) => write!(f, "trap[{reason}]")?,
        Op::Barrier(reason) => write!(f, "barrier[{reason}]")?,
        Op::DeviceRead(device, width) => write!(f, "device_read[{device}, {width}]")?,
        Op::DeviceWrite(device, width) => write!(f, "device_write[{device}, {width}]")?,
    }
    if !inst.args.is_empty() {
        f.write_char(' ')?;
    }
    list(f, &inst.args, operand)
}

fn edge(f: &mut Formatter<'_>, edge: &Edge) -> fmt::Result {
    write!(f, "bb{}", edge.block.0)?;
    if !edge.args.is_empty() {
        parens(f, &edge.args, operand)?;
    }
    Ok(())
}

fn term(f: &mut Formatter<'_>, term: &Term) -> fmt::Result {
    match term {
        Term::Jump(target) => {
            f.write_str("jump ")?;
            edge(f, target)
        }
        Term::BranchIf { cond, yes, no } => {
            f.write_str("br_if ")?;
            operand(f, cond)?;
            f.write_str(", ")?;
            edge(f, yes)?;
            f.write_str(", ")?;
            edge(f, no)
        }
        Term::IndirectJump { context, target } => {
            f.write_str("indirect_jump ")?;
            operand(f, context)?;
            f.write_str(", ")?;
            operand(f, target)
        }
        Term::Call {
            context,
            target,
            continuation,
        } => {
            f.write_str("call ")?;
            operand(f, context)?;
            f.write_str(", ")?;
            operand(f, target)?;
            f.write_str(", ")?;
            edge(f, continuation)
        }
        Term::Return(values) => {
            f.write_str("ret")?;
            if !values.is_empty() {
                f.write_char(' ')?;
            }
            list(f, values, operand)
        }
        Term::TrapExit(reason) => write!(f, "trap_exit[{reason}]"),
    }
}
