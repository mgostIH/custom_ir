//! Restricted parser for the labeled rewrite registry, shared by its validators.

#[derive(Debug)]
pub enum Form<'a> {
    Atom(&'a str),
    List(Vec<Form<'a>>),
}

use Form::{Atom, List};

#[derive(Debug)]
enum Token<'a> {
    Open,
    Close,
    Atom(&'a str),
    Label(&'a str),
}

struct Reader<'a>(&'a str);

impl<'a> Reader<'a> {
    fn token(&mut self) -> Option<Token<'a>> {
        loop {
            self.0 = self.0.trim_start();
            match self.0.as_bytes().first()? {
                b'(' => {
                    self.0 = &self.0[1..];
                    return Some(Token::Open);
                }
                b')' => {
                    self.0 = &self.0[1..];
                    return Some(Token::Close);
                }
                b';' => {
                    let end = self.0.find('\n').unwrap_or(self.0.len());
                    let (comment, rest) = self.0.split_at(end);
                    self.0 = rest;
                    if let Some(label) = comment[1..].trim_start().strip_prefix("rule:") {
                        return Some(Token::Label(label.trim()));
                    }
                }
                _ => {
                    let end = self
                        .0
                        .find(|c: char| c.is_whitespace() || matches!(c, '(' | ')' | ';'))
                        .unwrap_or(self.0.len());
                    let (atom, rest) = self.0.split_at(end);
                    self.0 = rest;
                    return Some(Token::Atom(atom));
                }
            }
        }
    }

    fn list(&mut self) -> Result<Vec<Form<'a>>, String> {
        let mut fields = Vec::new();
        loop {
            match self.token() {
                Some(Token::Open) => fields.push(List(self.list()?)),
                Some(Token::Atom(atom)) => fields.push(Atom(atom)),
                Some(Token::Close) => return Ok(fields),
                Some(Token::Label(name)) => return Err(format!("misplaced rule label: {name}")),
                None => return Err("unclosed egglog form".into()),
            }
        }
    }
}

macro_rules! constructors {
    ($($name:ident => $args:expr),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub enum Constructor { $($name),+ }

        impl Constructor {
            const ALL: &'static [Self] = &[$(Self::$name),+];

            pub fn parse(name: &str) -> Option<Self> {
                match name {
                    $(stringify!($name) => Some(Self::$name),)+
                    _ => None,
                }
            }

            fn signature(self) -> &'static [&'static str] {
                match self { $(Self::$name => $args),+ }
            }
        }
    };
}

const IMM: &[&str] = &["i64", ":cost", "0"];
const IMM2: &[&str] = &["i64", "i64", ":cost", "0"];
const IMM3: &[&str] = &["i64", "i64", "i64", ":cost", "0"];
const UNARY: &[&str] = &["i64", "E"];
const BINARY: &[&str] = &["i64", "E", "E"];
const CONVERSION: &[&str] = &["i64", "i64", "E"];

pub(super) const ZERO_PROJECTION: &str = "known-bits-zero";

const FACT_RELATIONS: [(&str, &[&str]); 8] = [
    ("KnownBits", &["i64", "E", "i64", "i64"]),
    ("FactWidthMask", &["i64", "i64"]),
    ("FactZero", UNARY),
    ("FactAndIdentity", BINARY),
    ("FactOrIdentity", BINARY),
    ("FactDisjoint", BINARY),
    ("FactZeroExt", CONVERSION),
    ("FactSignExt", CONVERSION),
];

constructors! {
    Leaf => IMM2,
    K => IMM2,
    Ones => IMM,
    OnesLshr => IMM2,
    Pow2 => IMM2,
    KAdd => IMM3,
    KAnd => IMM3,
    KOr => IMM3,
    KShl => IMM3,
    Not => UNARY,
    Neg => UNARY,
    Add => BINARY,
    Sub => BINARY,
    Mul => BINARY,
    Sdiv => BINARY,
    Concat => &["i64", "i64", "i64", "E", "E"],
    And => BINARY,
    Or => BINARY,
    Xor => BINARY,
    Shl => BINARY,
    Lshr => BINARY,
    Ashr => BINARY,
    Rotl => BINARY,
    Rotr => BINARY,
    Eq => BINARY,
    Ne => BINARY,
    Ult => BINARY,
    Ule => BINARY,
    Slt => BINARY,
    Sle => BINARY,
    Zext => CONVERSION,
    Sext => CONVERSION,
    Low => CONVERSION,
    Slice => &["i64", "i64", "i64", "E"],
    Sign => UNARY,
    Select => &["i64", "E", "E", "E"],
}

fn validate_datatype(fields: &[Form<'_>]) -> Result<(), String> {
    let mut declared = Vec::with_capacity(Constructor::ALL.len());
    for field in fields {
        let List(signature) = field else {
            return Err(format!("unsupported E constructor declaration: {field:?}"));
        };
        let [Atom(name), args @ ..] = signature.as_slice() else {
            return Err(format!("unsupported E constructor declaration: {field:?}"));
        };
        let kind =
            Constructor::parse(name).ok_or_else(|| format!("unknown E constructor: {name}"))?;
        let signature = kind.signature();
        if declared.contains(&kind)
            || args.len() != signature.len()
            || !args
                .iter()
                .zip(signature)
                .all(|(arg, want)| matches!(arg, Atom(got) if got == want))
        {
            return Err(format!("unsupported E constructor declaration: {field:?}"));
        }
        declared.push(kind);
    }
    if declared.len() != Constructor::ALL.len() {
        return Err("missing declaration in egglog datatype E".into());
    }
    Ok(())
}

pub struct Rewrite<'a> {
    pub name: &'a str,
    pub lhs: Form<'a>,
    pub rhs: Form<'a>,
    pub guards: Vec<Form<'a>>,
}

/// Parse the full registry structure. Consumers must interpret every term and guard.
pub fn parse(source: &str) -> Result<Vec<Rewrite<'_>>, String> {
    let mut reader = Reader(source);
    let mut datatype = false;
    let mut root = false;
    let mut relations = [false; FACT_RELATIONS.len()];
    let mut zero_projection = false;
    let mut pending = None;
    let mut rules: Vec<Rewrite<'_>> = Vec::new();
    while let Some(token) = reader.token() {
        match token {
            Token::Label(name)
                if root
                    && pending.is_none()
                    && !rules.iter().any(|rule| rule.name == name)
                    && valid_label(name) =>
            {
                pending = Some(name);
            }
            Token::Open => {
                let form = reader.list()?;
                match form.as_slice() {
                    [Atom("datatype"), Atom("E"), fields @ ..]
                        if !datatype && pending.is_none() =>
                    {
                        validate_datatype(fields)?;
                        datatype = true;
                    }
                    [
                        Atom("function"),
                        Atom("Root"),
                        List(args),
                        Atom("E"),
                        Atom(":no-merge"),
                    ] if datatype
                        && !root
                        && pending.is_none()
                        && matches!(args.as_slice(), [Atom("i64")]) =>
                    {
                        root = true;
                    }
                    [Atom("relation"), Atom(name), List(args)]
                        if root && pending.is_none() && rules.is_empty() =>
                    {
                        let Some(i) = FACT_RELATIONS.iter().position(|(head, _)| head == name)
                        else {
                            return Err(format!("unknown host fact relation: {name}"));
                        };
                        let signature = FACT_RELATIONS[i].1;
                        if relations[i]
                            || args.len() != signature.len()
                            || !args
                                .iter()
                                .zip(signature)
                                .all(|(arg, want)| matches!(arg, Atom(got) if got == want))
                        {
                            return Err(format!("unsupported host fact declaration: {form:?}"));
                        }
                        relations[i] = true;
                    }
                    [Atom("rule"), List(body), List(head), Atom(":name"), Atom("\"known-bits-zero\"")]
                        if !zero_projection
                            && relations.iter().all(|&declared| declared)
                            && pending.is_none()
                            && rules.is_empty()
                            && matches!(
                                body.as_slice(),
                                [List(bits), List(width)]
                                    if matches!(
                                        bits.as_slice(),
                                        [Atom("KnownBits"), Atom("w"), Atom("a"), Atom("mask"), Atom("0")]
                                    ) && matches!(
                                        width.as_slice(),
                                        [Atom("FactWidthMask"), Atom("w"), Atom("mask")]
                                    )
                            )
                            && matches!(
                                head.as_slice(),
                                [List(result)] if matches!(
                                    result.as_slice(),
                                    [Atom("FactZero"), Atom("w"), Atom("a")]
                                )
                            ) =>
                    {
                        // This exact projection gives a semantic FactZero witness:
                        // every in-width bit is known zero. Do not admit arbitrary rules.
                        zero_projection = true;
                    }
                    [Atom("rewrite"), ..] if let Some(name) = pending.take() => {
                        let mut fields = form.into_iter().skip(1);
                        let (Some(lhs @ List(_)), Some(rhs)) = (fields.next(), fields.next())
                        else {
                            return Err(format!("{name}: unsupported rewrite form"));
                        };
                        let guards = match (fields.next(), fields.next(), fields.next()) {
                            (None, None, None) => Vec::new(),
                            (Some(Atom(":when")), Some(List(guards)), None) => guards,
                            _ => return Err(format!("{name}: unsupported rewrite form")),
                        };
                        rules.push(Rewrite {
                            name,
                            lhs,
                            rhs,
                            guards,
                        });
                    }
                    _ => return Err(format!("unsupported or unlabelled egglog form: {form:?}")),
                }
            }
            Token::Label(_) | Token::Close | Token::Atom(_) => {
                return Err(format!("unexpected egglog token: {token:?}"));
            }
        }
    }
    if pending.is_some() || rules.is_empty() {
        return Err("empty registry or rule label without a rewrite".into());
    }
    if relations.contains(&false) {
        return Err("missing host fact relation declaration".into());
    }
    if !zero_projection {
        return Err("missing checked known-bits projection".into());
    }
    Ok(rules)
}

fn valid_label(name: &str) -> bool {
    name.split('-').all(|segment| {
        !segment.is_empty()
            && segment
                .bytes()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
    })
}

pub fn variable(name: &str) -> bool {
    name.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
        && name
            .bytes()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
}
