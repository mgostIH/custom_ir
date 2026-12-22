use super::format::shown_value;
use super::*;

pub type AssertionAtom<'a> = (&'a str, Cmp, Operand2<'a>);

impl CheckQuery<'_> {
    /// Entry inputs do not require a snapshot of the register bank at the query site.
    pub fn observes_registers(&self) -> bool {
        let register = |text: &str| !text.trim().starts_with('%');
        match self {
            Self::Reach { .. } | Self::Sink { .. } => false,
            Self::Bounds { operand, .. } | Self::DependsOn { operand, .. } => register(operand),
            Self::Assert { clauses, .. } => clauses.iter().flatten().any(|(lhs, _, rhs)| {
                register(lhs) || matches!(rhs, Operand2::Value(other) if register(other))
            }),
        }
    }
}

impl MachineSubject<'_> {
    pub(super) fn require_registers(&self, before_effect: bool) -> Result<(), String> {
        match self.observation.commits() {
            CommitPoint::Instruction => Ok(()),
            CommitPoint::Terminator if !before_effect => Ok(()),
            CommitPoint::Exit | CommitPoint::Terminator if before_effect => Err("pre-effect register assertions require instruction observation".into()),
            CommitPoint::Exit | CommitPoint::Terminator => Err("register proofs require discovery with terminator observation enabled".into()),
        }
    }
}

/// The right-hand side of an assertion as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Operand2<'a> {
    Constant(BigInt),
    Value(&'a str),
}

/// `bbN` or, with source names, a block label. A label spelled like the printed number
/// of another of the `blocks` blocks is ambiguous.
pub fn resolve_block(names: Option<&Names>, blocks: usize, text: &str) -> Result<BlockId, String> {
    let digits = text
        .strip_prefix("bb")
        .filter(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()));
    let printed = digits.and_then(|digits| digits.parse().ok()).map(BlockId);
    let label = names.and_then(|names| names.blocks.get(text).copied());
    match (printed, label) {
        (Some(number), Some(label)) if number != label && (number.0 as usize) < blocks => Err(format!(
            "ambiguous block {text:?}: the label of bb{}, or the printed block bb{}",
            label.0, number.0
        )),
        (_, Some(id)) => Ok(id),
        (Some(id), None) if (id.0 as usize) < blocks => Ok(id),
        (Some(id), None) => Err(format!("block {} does not exist", id.0)),
        (None, None) if let Some(digits) = digits => Err(format!("block {digits} does not exist")),
        (None, None) if names.is_some() => Err(format!("expected a block bbN or a block label, got {text:?}")),
        (None, None) => Err(format!("expected a block bbN, got {text:?}")),
    }
}

/// `%N` or, with source names, a `%name` from the IR file.
fn resolve_value(names: Option<&Names>, text: &str) -> Result<ValueId, String> {
    let text = text.trim();
    let name = text
        .strip_prefix('%')
        .filter(|name| !name.is_empty())
        .ok_or_else(|| format!("expected a value %N, got {text:?}"))?;
    if name.bytes().all(|b| b.is_ascii_digit()) {
        return Ok(ValueId(
            name.parse()
                .map_err(|_| format!("value number {text:?} is out of range"))?,
        ));
    }
    match names {
        Some(names) => names
            .values
            .get(name)
            .copied()
            .ok_or_else(|| format!("unknown value {text:?}: no such name in the IR")),
        None => Err(format!("expected a value %N, got {text:?} (value names need --ir)")),
    }
}

fn register_digits(text: &str) -> Option<&str> {
    text.strip_prefix("reg")
        .filter(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

fn x86_subreg_hint(name: &str) -> Option<&'static str> {
    Some(match name {
        "eax" => "rax", "ebx" => "rbx", "ecx" => "rcx", "edx" => "rdx",
        "esi" => "rsi", "edi" => "rdi", "ebp" => "rbp", "esp" => "rsp",
        "r8d" => "r8", "r9d" => "r9", "r10d" => "r10", "r11d" => "r11",
        "r12d" => "r12", "r13d" => "r13", "r14d" => "r14", "r15d" => "r15",
        _ => return None,
    })
}

/// A register as a query names it: `regN`, or with `--real` a GBA name (`r0`..`r12`,
/// `sp`, `lr`, `pc`, `n`, `z`, `c`, `v`, `t`).
pub fn register(text: &str, arch: Option<&dyn Lifter>) -> Result<RegId, String> {
    if let Some(digits) = register_digits(text) {
        let id = digits
            .parse()
            .map(RegId)
            .map_err(|_| format!("register number {text:?} is out of range"))?;
        if arch.is_some_and(|isa| isa.register(id).is_none()) {
            return Err(format!("unknown register {text:?} for this architecture"));
        }
        return Ok(id);
    }
    let named = |lifter: &dyn Lifter| {
        (0..=u16::MAX)
            .filter_map(|id| lifter.register(RegId(id)))
            .find(|r| r.name == text)
            .map(|r| r.id)
    };
    match arch {
        Some(lifter) => named(lifter).ok_or_else(|| {
            if text.eq_ignore_ascii_case("rflags")
                && (0..=u16::MAX).filter_map(|id| lifter.register(RegId(id))).any(|r| r.name == "cf")
            {
                "unknown register \"rflags\" (synthetic aggregate; specify individual flags: cf, pf, af, zf, sf, of, df)".into()
            } else if let Some(full) = x86_subreg_hint(text)
                && named(lifter).is_none()
                && (0..=u16::MAX).filter_map(|id| lifter.register(RegId(id))).any(|r| r.name == full)
            {
                format!("unknown register {text:?} (x86-64 tracks architectural 64-bit registers); did you mean {full:?}?")
            } else {
                format!("unknown register {text:?} for this architecture; expected regN or an ABI name")
            }
        }),
        None if named(&Gba).is_some() => Err(format!("register name {text:?} needs --real (with --ir write regN)")),
        None => Err(format!("unknown register {text:?}: expected regN")),
    }
}

pub fn register_name(arch: Option<&dyn Lifter>, reg: RegId) -> Cow<'static, str> {
    arch.and_then(|isa| isa.register(reg))
        .map_or_else(|| Cow::Owned(format!("reg{}", reg.0)), |r| Cow::Borrowed(r.name))
}

/// A query operand at the terminator of `at`, with how it is shown: a value `%N` or
/// `%name`, or what a register holds there ([`check::register_at_terminator`]: a value,
/// or the constant its last write stored).
pub fn resolve_operand(
    names: Option<&Names>,
    arch: Option<&dyn Lifter>,
    f: &Function,
    at: BlockId,
    text: &str,
) -> Result<(Operand, String), String> {
    let text = text.trim();
    if arch.is_none()
        && register_digits(text).is_none()
        && let Some(slot) = names.and_then(|names| parameter(f, names, text))
    {
        let value = f.params[slot].id;
        return Ok((Operand::Value(value), shown_value(value, text)));
    }
    if text.starts_with('%') {
        let value = resolve_value(names, text)?;
        return Ok((Operand::Value(value), shown_value(value, text)));
    }
    let reg = register(text, arch)?;
    let name = arch.and_then(|isa| isa.register(reg)).map(|r| r.name);
    let operand = check::register_at_terminator_named(f, at, reg, name).map_err(|error| format!("{text}: {error}"))?;
    let shown = match &operand {
        Operand::Value(value) => format!("%{} ({text})", value.0),
        Operand::Imm(bits) => format!("{} ({text})", hex(bits)),
    };
    Ok((operand, shown))
}

/// `BLOCK:REST` → (`BLOCK`, `REST`).
pub fn site(text: &str) -> Result<(&str, &str), String> {
    text.split_once(':')
        .ok_or_else(|| format!("expected BLOCK:%VALUE..., got {text:?}"))
}

pub fn dependence_input(
    names: Option<&Names>,
    source: Subject<'_, '_>,
    f: &Function,
    text: &str,
) -> Result<dep::Input, String> {
    let arch = source.arch();
    if let Some(memory) = text.strip_prefix("mem:") {
        let (address, bytes) = memory.split_once(':').ok_or("expected mem:ADDR:BYTES")?;
        let address = number(address, "memory address")?;
        let bytes =
            u8::try_from(positive(bytes, "memory byte count")?).map_err(|_| "memory byte count is out of range")?;
        let address = match source.abi() {
            Some(abi) => GuestDataAddr::span(abi, address, bytes.into())?.get(),
            None => address,
        };
        return Ok(dep::Input::Memory { address, bytes });
    }
    let (name, bits) = if let Some((name, range)) = text.split_once('[') {
        let (lo, count) = range
            .strip_suffix(']')
            .and_then(|range| range.split_once('+'))
            .ok_or("expected a bit range [LO+COUNT]")?;
        let lo = u16::try_from(number(lo, "low bit")?).map_err(|_| "low bit is out of range")?;
        let count = u16::try_from(positive(count, "bit count")?).map_err(|_| "bit count is out of range")?;
        (name, Some((lo, count)))
    } else {
        (text, None)
    };
    let name = name.trim();
    if arch.is_none()
        && register_digits(name).is_none()
        && let Some(slot) = names.and_then(|names| parameter(f, names, name))
    {
        return Ok(dep::Input::Parameter(f.params[slot].id, bits));
    }
    if name.starts_with('%') {
        Ok(dep::Input::Parameter(resolve_value(names, name)?, bits))
    } else {
        let register = register(name, arch)
            .map_err(|error| format!("{error}; an input is a register, %parameter or mem:ADDR:BYTES"))?;
        Ok(dep::Input::Register(register, bits))
    }
}

/// `%V`, `%V OP C` or `%V OP %W`, where a value may also be a register name. A value
/// is `%` and a maximal run of name characters (or a register name), so the operator
/// starts at the first character that cannot continue it.
pub fn assertion<'a>(at: &'a str, text: &'a str) -> Result<Vec<Vec<AssertionAtom<'a>>>, String> {
    text.split("||")
        .map(|group| {
            group
                .split("&&")
                .map(|atom| {
                    let atom = atom.trim();
                    let atom = atom
                        .strip_prefix(at)
                        .and_then(|tail| tail.strip_prefix(':'))
                        .unwrap_or(atom);
                    assertion_atom(atom)
                })
                .collect::<Result<Vec<_>, _>>()
        })
        .collect()
}

pub fn assertion_atom(text: &str) -> Result<AssertionAtom<'_>, String> {
    const OPS: [(&str, Cmp); 14] = [
        ("s<=", Cmp::Sle),
        ("s>=", Cmp::Sge),
        ("s<", Cmp::Slt),
        ("s>", Cmp::Sgt),
        ("<=u", Cmp::Ule),
        (">=u", Cmp::Uge),
        ("<u", Cmp::Ult),
        (">u", Cmp::Ugt),
        ("==", Cmp::Eq),
        ("!=", Cmp::Ne),
        ("<=", Cmp::Ule),
        (">=", Cmp::Uge),
        ("<", Cmp::Ult),
        (">", Cmp::Ugt),
    ];
    let text = text.trim();
    let (value, rest) = text.split_at(
        value_end(text)
            .ok_or_else(|| format!("expected a value %N, %name or register, optionally then OP RHS, got {text:?}"))?,
    );
    let rest = rest.trim_start();
    if rest.is_empty() {
        return Ok((value, Cmp::Ne, Operand2::Constant(BigInt::from(0))));
    }
    let Some(&(op, cmp)) = OPS.iter().find(|(op, _)| {
        rest.strip_prefix(*op)
            .is_some_and(|rhs| !op.ends_with('u') || rhs.as_bytes().first().is_some_and(u8::is_ascii_whitespace))
    }) else {
        return Err(format!(
            "expected an operator (== != < <= > >= <u <=u >u >=u s< s<= s> s>=) after {value}, got {rest:?}"
        ));
    };
    let rhs = rest[op.len()..].trim();
    let rhs = match value_end(rhs) {
        Some(end) if end == rhs.len() => Operand2::Value(rhs),
        Some(_) => return Err(format!("expected a value %W after {op}, got {rhs:?}")),
        None if rhs.starts_with('%') => return Err(format!("expected a value %W after {op}, got {rhs:?}")),
        None => Operand2::Constant(integer(rhs)?),
    };
    Ok((value, cmp, rhs))
}

/// Lex an operand name; the selected architecture validates register names later.
fn value_end(text: &str) -> Option<usize> {
    if let Some(name) = text.strip_prefix('%') {
        let len = name
            .find(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-')))
            .unwrap_or(name.len());
        return (len > 0).then_some(1 + len);
    }
    let prefix = usize::from(text.starts_with('$'));
    let name = &text[prefix..];
    let first = *name.as_bytes().first()?;
    if !(first.is_ascii_alphabetic() || first == b'_' || prefix != 0 && first.is_ascii_digit()) {
        return None;
    }
    Some(
        prefix
            + name
                .find(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-')))
                .unwrap_or(name.len()),
    )
}

/// A decimal or `0x` hexadecimal integer of any size, optionally signed.
pub fn integer(text: &str) -> Result<BigInt, String> {
    let (negative, unsigned) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text.strip_prefix('+').unwrap_or(text)),
    };
    let (radix, digits) = unsigned
        .strip_prefix("0x")
        .or_else(|| unsigned.strip_prefix("0X"))
        .map_or((10, unsigned), |hex| (16, hex));
    let magnitude = digits
        .chars()
        .all(|c| c.is_digit(radix))
        .then(|| BigInt::parse_bytes(digits.as_bytes(), radix))
        .flatten()
        .ok_or_else(|| format!("invalid assertion constant {text:?}"))?;
    Ok(if negative { -magnitude } else { magnitude })
}

pub fn number(text: &str, what: &str) -> Result<u64, String> {
    let (radix, digits) = if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        (16, hex)
    } else {
        (10, text)
    };
    u64::from_str_radix(digits, radix).map_err(|error| format!("invalid {what} {text:?}: {error}"))
}

pub fn positive(text: &str, flag: &str) -> Result<u64, String> {
    let value = number(text, flag)?;
    if value == 0 {
        return Err(format!("{flag} must be positive"));
    }
    Ok(value)
}
/// A positional (`pN` or `N`) or SSA (`%N`, `%name`, `name`) parameter selector.
pub fn parameter(f: &Function, names: &Names, key: &str) -> Option<usize> {
    let id = if let Some(source) = key.strip_prefix('%') {
        names
            .values
            .get(source)
            .copied()
            .or_else(|| source.parse().ok().map(ValueId))?
    } else {
        let digits = key.strip_prefix('p').unwrap_or(key);
        if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
            return digits.parse().ok().filter(|&i| i < f.params.len());
        }
        *names.values.get(key)?
    };
    f.params.iter().position(|p| p.id == id)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn x86_subregister_gives_64bit_hint() {
        let lifter = arch_x86::X86;
        let err = register("eax", Some(&lifter)).expect_err("32-bit subreg");
        assert!(err.contains("did you mean \"rax\"?"), "{err}");
        let err_d = register("r8d", Some(&lifter)).expect_err("r8d subreg");
        assert!(err_d.contains("did you mean \"r8\"?"), "{err_d}");
    }
}
