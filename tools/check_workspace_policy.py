#!/usr/bin/env python3
"""Enforce the workspace's unsafe-code boundaries without building Rust targets."""

import json
import os
import re
import subprocess
import sys
import tomllib
from collections.abc import Iterator
from pathlib import Path


AUDITED_CRATES = {"ir-cranelift", "ir-linux-adapter", "ir-mgba-adapter"}
CLIPPY = {"unwrap_used": "warn", "wildcard_enum_match_arm": "deny"}
CRANELIFT = Path("crates/ir-cranelift/src/lib.rs")
CHECKER_DIR = Path("crates/ir-cert-check")
CHECKER_LIB = CHECKER_DIR / "src/lib.rs"
ADAPTER_MAIN = Path("crates/ir-linux-adapter/src/main.rs")
ADAPTER_SYS = Path("crates/ir-linux-adapter/src/sys.rs")
MGBA_LIB = Path("crates/ir-mgba-adapter/src/lib.rs")
MGBA_MAIN = Path("crates/ir-mgba-adapter/src/main.rs")
MGBA_FFI = Path("crates/ir-mgba-adapter/src/ffi.rs")
CARGO_TARGET_DIRS = {Path(path) for path in ("src/bin", "tests", "benches", "examples")}
WHOLE_DIR = Path("crates/ir-index/src/whole")
ADAPTER_WORKSPACE_CLOSURE = {
    "ir-protocol": frozenset({"arch-common", "ir-core"}),
    "ir-linux-adapter": frozenset({"ir-protocol", "arch-common", "ir-core"}),
    "ir-mgba-adapter": frozenset({"ir-protocol", "arch-common", "ir-core"}),
    "ir-gdb-adapter": frozenset({"ir-protocol", "arch-common", "ir-core"}),
}
DIRECT_NORMAL_ALLOWLIST = {
    "ir-protocol": frozenset({"arch-common", "ir-core"}),
    "ir-linux-adapter": frozenset({"ir-protocol"}),
    "ir-mgba-adapter": frozenset({"ir-protocol"}),
    "ir-gdb-adapter": frozenset({"ir-protocol"}),
}
# Query/report/index consumers must stay unconditionally free of SAT solvers and Cranelift JIT code.
QUERY_ONLY_FORBIDDEN = frozenset({"ir-sat", "sat-smt", "sat-cdcl", "ir-cranelift"})
FORBIDDEN_NORMAL_TRANSITIVE = {
    "ir-analysis": frozenset({"arch-x86"}),
    "ir-image": frozenset({"ir-index", "ir-report", "ir-sat", "ir-cli", "ir-workbench"}),
    "ir-sat": frozenset({"ir-workbench"}),
    "ir-workbench": frozenset({"ir-cli", "ir-report"}),
}
# Explicit allowlist for coordinator/metrics/cache files inside `whole/`.
NONDET_ALLOWED_FULL = {
    WHOLE_DIR / "catalog.rs",   # prefetch thread coordinator
    WHOLE_DIR / "cache.rs",     # reuse bundle cache lookup
    WHOLE_DIR / "schedule.rs",  # worker thread pool
}
NONDET_ALLOWED_TIMING_AND_ATOMICS = {
    WHOLE_DIR / "worklist.rs",    # coordinator refcounts + worker queue
    WHOLE_DIR / "planning.rs",    # parallel planning queue + timing
    WHOLE_DIR / "analysis.rs",    # refcount decrement + timing
    WHOLE_DIR / "build.rs",       # phase timing
    WHOLE_DIR / "publication.rs", # publication timing
    WHOLE_DIR / "memory.rs",      # residency timing
}
NONDET_HASH_TYPES = re.compile(r"\b(?:HashMap|HashSet)\b")
NONDET_CLOCK_ATOMIC = re.compile(
    r"\b(?:Instant|SystemTime|AtomicBool|AtomicU8|AtomicU16|AtomicU32|AtomicU64|AtomicUsize|AtomicI8|AtomicI16|AtomicI32|AtomicI64|AtomicIsize|AtomicPtr)\b"
)

# Recognize literals before identifiers, and characters before lifetimes.
RUST_TOKEN = re.compile(r"""
      (?P<line>//) | (?P<block>/\*)
    | (?:br|cr|r)(?P<raw>\#*)"
    | (?P<string>[bc]?")
    | (?P<char>b?'(?:[^'\\\r\n\t]|\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]+\}|.))')
    | (?P<number>[0-9][0-9_]*)
    | (?P<ident>'?(?:r\#)?[^\W\d]\w*)
    | [^\s\u200e\u200f]
""", re.VERBOSE | re.DOTALL)
BLOCK_MARKER = re.compile(r"/\*|\*/")
IDENTIFIER = re.compile(r"[^\W\d]\w*")
STRING_BODY = re.compile(r'[^"\\]*+(?:\\.[^"\\]*+)*+"', re.DOTALL)
RAW_PATH = re.compile(r'r(#{0,255})"(.*)"\1', re.DOTALL)
PATH_ESCAPE = re.compile(r'\\(?:u\{([0-9a-fA-F_]+)\}|x([0-9a-fA-F]{2})|(\n[ \t\r\n]*)|(.))', re.DOTALL)
OPEN, CLOSE = "([{", ")]}"
RUST_PUNCTUATION = frozenset("+-*/%^!&|=<>@.,;:#$?~()[]{}")
RUST_KEYWORDS = frozenset("""
    as async await break const continue crate dyn else enum extern false fn for if impl in
    let loop match mod move mut pub ref return self Self static struct super trait true type
    unsafe use where while abstract become box do final gen macro override priv try typeof
    unsized virtual yield
""".split())


def block_comment_end(source: str, pos: int) -> int:
    depth = 1
    for marker in BLOCK_MARKER.finditer(source, pos):
        depth += 1 if marker[0] == "/*" else -1
        if depth == 0:
            return marker.end()
    raise ValueError("unterminated block comment")


def line_end(source: str, pos: int) -> int:
    end = source.find("\n", pos)
    return len(source) if end < 0 else end + 1


def shebang_end(source: str) -> int:
    if not source.startswith("#!"):
        return 0
    pos = 2
    # rustc looks for '[' after whitespace and non-doc comments.
    while match := RUST_TOKEN.search(source, pos):
        pos = match.end()
        if match[0] == "[":
            return 0
        if match.lastgroup == "line" and (
            not source.startswith(("//!", "///"), match.start()) or source.startswith("////", match.start())
        ):
            pos = line_end(source, pos)
        elif match.lastgroup == "block" and (
            not source.startswith(("/*!", "/**"), match.start()) or source.startswith(("/**/", "/***"), match.start())
        ):
            try:
                pos = block_comment_end(source, pos)
            except ValueError:
                return line_end(source, 2)
        else:
            break
    return line_end(source, 2)


def identifier_end(source: str, pos: int) -> int:
    # Unicode combining marks can continue identifiers but aren't in \w.
    if pos < len(source) and not source[pos].isascii():
        while pos < len(source) and ("a" + source[pos]).isidentifier():
            pos += 1
    return pos


def rust_tokens(source: str) -> Iterator[tuple[str, int]]:
    """Yield significant tokens and offsets, keeping literals opaque."""
    pos = shebang_end(source)
    while match := RUST_TOKEN.search(source, pos):
        start, pos = match.span()
        kind = match.lastgroup
        if kind == "line":
            pos = line_end(source, pos)
            continue
        if kind == "block":
            pos = block_comment_end(source, pos)
            continue
        if kind == "raw":
            close = '"' + match["raw"]
            end = source.find(close, pos)
            if end < 0:
                raise ValueError("unterminated raw string")
            pos = end + len(close)
        elif kind == "string":
            body = STRING_BODY.match(source, pos)
            if body is None:
                raise ValueError("unterminated string")
            pos = body.end()
        if kind in ("raw", "string", "char", "number"):
            if suffix := IDENTIFIER.match(source, pos):
                pos = identifier_end(source, suffix.end())
        elif kind == "ident":
            pos = identifier_end(source, pos)
        yield source[start:pos], start


def meta_args(tokens: list[str]) -> Iterator[list[str]]:
    """Split comma-separated attribute arguments at the outer delimiter level."""
    depth = start = 0
    for i, token in enumerate(tokens):
        if token in OPEN:
            depth += 1
        elif token in CLOSE:
            depth -= 1
        elif token == "," and depth == 0:
            yield tokens[start:i]
            start = i + 1
    if start < len(tokens):
        yield tokens[start:]


def meta_attributes(meta: list[str]) -> Iterator[tuple[list[str], bool]]:
    pending = [(meta, False)]
    while pending:
        attr, conditional = pending.pop()
        if (len(attr) >= 4 and attr[0].removeprefix("r#") == "cfg_attr"
                and attr[1] == "(" and attr[-1] == ")"):
            args = meta_args(attr[2:-1])
            next(args, None)  # The first argument is the condition.
            pending.extend((arg, True) for arg in reversed(list(args)))
        elif attr:
            yield attr, conditional


def unsafe_lint(arg: list[str]) -> bool:
    name = "".join(part.removeprefix("r#") for part in arg).replace("-", "_")
    return name in ("unsafe_code", "rust::unsafe_code", "::rust::unsafe_code")


def unsafe_lint_attribute(meta: list[str], audited: bool, audited_item: bool) -> str | None:
    name = meta[0].removeprefix("r#")
    if name == "$" and (audited or any(unsafe_lint([token]) for token in meta)):
        return "macro-generated"
    lint = name in ("allow", "expect", "warn") or audited_item and name in ("deny", "forbid")
    if lint and meta[1:2] == ["("] and meta[-1] == ")":
        args = meta[2:-1]
        if (audited and "$" in args) or any(map(unsafe_lint, meta_args(args))):
            return name
    return None


def literal_path(token: str) -> str:
    token = token.replace("\r\n", "\n")
    if raw := RAW_PATH.fullmatch(token):
        return raw[2]
    if not token.startswith('"') or not STRING_BODY.fullmatch(token, 1):
        raise ValueError("expected a literal Rust source path")

    def decode(match: re.Match[str]) -> str:
        unicode, byte, continuation, simple = match.groups()
        if unicode or byte:
            return chr(int((unicode or byte).replace("_", ""), 16))
        if continuation:
            return ""
        return {"n": "\n", "r": "\r", "t": "\t", "0": "\0", "\\": "\\", '"': '"', "'": "'"}[simple]

    try:
        return PATH_ESCAPE.sub(decode, token[1:-1])
    except (KeyError, ValueError) as error:
        raise ValueError("invalid escape in Rust source path") from error


def check_source(path: Path, source: str, root_module: bool) -> Iterator[tuple[Path, str, str]]:
    """Audit the token stream and yield source references with diagnostic locations."""
    try:
        lexed = list(rust_tokens(source))
    except ValueError as error:
        raise ValueError(f"{path}: {error}") from error
    tokens = [token for token, _ in lexed]
    checker = path.is_relative_to(CHECKER_DIR)

    def location(index: int) -> str:
        line = source.count("\n", 0, lexed[index][1]) + 1
        return f"{path}:{line}"

    def reference(index: int, arg: list[str], kind: str) -> tuple[str, str]:
        at = location(index)
        try:
            if len(arg) != 1:
                raise ValueError("expected a literal Rust source path")
            name = literal_path(arg[0])
            if checker and Path(name).is_absolute():
                raise ValueError("ir-cert-check requires relative source paths")
            return name, at
        except ValueError as error:
            raise ValueError(f"{at}: {kind}: {error}") from error

    def attribute(index: int) -> tuple[bool, list[str], int] | None:
        if tokens[index:index + 1] != ["#"]:
            return None
        inner = tokens[index + 1:index + 2] == ["!"]
        bracket = index + (2 if inner else 1)
        if tokens[bracket:bracket + 1] != ["["]:
            return None
        nesting = 1
        for end in range(bracket + 1, len(tokens)):
            nesting += (tokens[end] == "[") - (tokens[end] == "]")
            if nesting == 0:
                return inner, tokens[bracket + 1:end], end + 1
        raise ValueError(f"{location(index)}: unterminated attribute")

    def macro_bang(index: int) -> bool:
        if index == 0 or index + 1 == len(tokens):
            return False
        head, start = lexed[index - 1]
        # Enter at the bang, before the (possibly multi-token) name of a
        # macro_rules! definition. Its body starts at the next delimiter.
        if head.removeprefix("r#") == "macro_rules":
            return True
        if tokens[index + 1] not in OPEN or head in RUST_PUNCTUATION or head.startswith("'"):
            return False
        # Only rule out unambiguous prefix negation, e.g. `return !(...)`.
        # Raw and qualified names and unknown Unicode fragments are opaque.
        if head not in RUST_KEYWORDS or index >= 3 and tokens[index - 3] == tokens[index - 2] == ":":
            return True
        # A keyword-looking suffix may belong to a split Rust identifier.
        if index < 2:
            return False
        previous, offset = lexed[index - 2]
        return not previous.isascii() and offset + len(previous) == start

    def inline_module(brace: int) -> str | None:
        if brace >= 2 and tokens[brace - 2] == "mod" and tokens[brace:brace + 1] == ["{"]:
            name = tokens[brace - 1].removeprefix("r#")
            if name.isidentifier():
                return name
        return None

    depth = leading_end = 0
    macro_depth: int | None = None
    run_members = set()
    modules: list[tuple[int, tuple[Path, ...]]] = []
    redirects: dict[int, tuple[list[Path], bool]] = {}
    root_dirs = (path.parent,)
    inline_root = path.parent if root_module else path.with_suffix("")
    has_deny = has_forbid = exception_used = False
    unsafe_allowed = path in (CRANELIFT, ADAPTER_SYS, MGBA_FFI)
    audited = len(path.parts) >= 2 and path.parts[0] == "crates" and path.parts[1] in AUDITED_CRATES
    for i, token in enumerate(tokens):
        if token == "unsafe" and not unsafe_allowed:
            raise ValueError(f"{location(i)}: unsafe token outside an audited file")
        macro = token.removeprefix("r#")
        if macro == "include" or checker and macro in ("include_str", "include_bytes"):
            if macro_depth is not None:
                raise ValueError(f"{location(i)}: ir-cert-check cannot audit {macro}! inside a macro")
            opener = tokens[i + 2:i + 3]
            if tokens[i + 1:i + 2] == ["!"] and opener and opener[0] in OPEN:
                close = CLOSE[OPEN.index(opener[0])]
                end = i + (5 if tokens[i + 4:i + 5] == [","] else 4)
                arg = tokens[i + 3:i + 4] if tokens[end:end + 1] == [close] else []
                name, at = reference(i, arg, f"{macro}!")
                yield path.parent / name, at, "include" if macro == "include" else "data"
            elif checker:
                raise ValueError(f"{location(i)}: ir-cert-check requires literal {macro}! calls")
            elif audited:
                raise ValueError(f"{location(i)}: audited crates require literal include! calls")
        if token == "#" and i not in run_members and (attr := attribute(i)):
            inner, meta, end = attr
            run = [(i, meta)]
            if not depth and inner and i == leading_end:
                leading_end = end
                has_deny |= meta == ["deny", "(", "unsafe_code", ")"]
                has_forbid |= meta == ["forbid", "(", "unsafe_code", ")"]
            if not inner:
                while (next_attr := attribute(end)) and not next_attr[0]:
                    _, following, next_end = next_attr
                    run.append((end, following))
                    run_members.add(end)
                    end = next_end

            item = tokens[end:end + 3]
            audited_item = not depth and not inner and (
                path == ADAPTER_MAIN and item == ["mod", "sys", ";"]
                or path == MGBA_LIB and item == ["mod", "ffi", ";"]
                or path == CRANELIFT and item[:2] == ["fn", "invoke"] and item[2:] in (["("], ["<"])
            )
            for index, original in run:
                for meta, conditional in meta_attributes(original):
                    if checker and meta[0] == "$":
                        raise ValueError(f"{location(index)}: ir-cert-check requires literal module attributes")
                    if meta[0].removeprefix("r#") == "path":
                        if macro_depth is not None:
                            raise ValueError(f"{location(index)}: ir-cert-check cannot audit #[path] inside a macro")
                        if audited_item:
                            raise ValueError(f"{location(index)}: #[path] cannot redirect an audited item")
                        name, at = reference(index, meta[2:] if meta[1:2] == ["="] else [], "#[path]")
                        start = end
                        if tokens[start:start + 1] == ["pub"]:
                            start += 1
                            if tokens[start:start + 1] == ["("]:
                                start = tokens.index(")", start + 1) + 1
                        if tokens[start:start + 1] == ["unsafe"]:
                            start += 1
                        brace = start + 2
                        dirs = modules[-1][1] if modules else root_dirs
                        paths = [folder / name for folder in dirs]
                        if not inner and inline_module(brace):
                            previous, unconditional = redirects.get(brace, ([], False))
                            redirects[brace] = (previous + paths, unconditional or not conditional)
                            for candidate in paths:
                                yield candidate, at, "dir"
                        else:
                            for candidate in paths:
                                yield candidate, at, "mod"
                    if lint := unsafe_lint_attribute(meta, audited, audited_item):
                        if (audited_item and not exception_used
                                and original == ["allow", "(", "unsafe_code", ")"]):
                            exception_used = True
                        else:
                            raise ValueError(f"{location(index)}: unapproved {lint}(unsafe_code) attribute")
        # The detached checker has no macro expander in this audit. Neither
        # a definition nor an invocation may supply even a fragment of a
        # module redirect: `$hash:tt` can turn `#` and `[path = ...]` in
        # separate token trees into an attribute rustc will follow.
        if macro_depth is not None and (token == "#" or macro == "path"):
            raise ValueError(f"{location(i)}: ir-cert-check cannot audit module attribute tokens inside a macro")
        if token == "{" and (name := inline_module(i)):
            dirs = modules[-1][1] if modules else (inline_root,)
            paths, unconditional = redirects.pop(i, ([], False))
            if not unconditional:
                paths.extend(folder / name for folder in dirs)
            modules.append((depth, tuple(dict.fromkeys(paths))))
        # A macro can capture a literal include's name and supply a different
        # path. Keep the whole outermost argument tree opaque to the checker.
        if checker and token == "!" and macro_depth is None and macro_bang(i):
            macro_depth = depth
        if token in OPEN:
            depth += 1
        elif token in CLOSE:
            depth -= 1
            if depth == macro_depth:
                macro_depth = None
            if token == "}" and modules and modules[-1][0] == depth:
                modules.pop()

    if path in (ADAPTER_MAIN, MGBA_LIB, MGBA_MAIN) and not has_deny:
        raise ValueError(f"{path}: expected #![deny(unsafe_code)] among leading inner attributes")
    if path == CHECKER_LIB and not has_forbid:
        raise ValueError(f"{path}: expected #![forbid(unsafe_code)] among leading inner attributes")


def read_manifest(path: Path):
    with path.open("rb") as stream:
        try:
            return tomllib.load(stream)
        except tomllib.TOMLDecodeError as error:
            raise ValueError(f"{path}: {error}") from error


def table(parent: dict, key: str, path: Path) -> dict:
    value = parent.get(key, {})
    if not isinstance(value, dict):
        raise ValueError(f"{path}: {key} must be a TOML table")
    return value


def reject_symlinks(root: Path, path: Path) -> None:
    for part in (path, *path.parents):
        if part == root:
            break
        if part.is_symlink():
            raise ValueError(f"{part.relative_to(root)}: symlink is not allowed in a workspace source path")


def cargo_metadata_members(root: Path):
    root_manifest = root / "Cargo.toml"
    result = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1", "--offline", "--manifest-path", str(root_manifest)],
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        detail = result.stderr.strip() or result.stdout.strip() or f"exit {result.returncode}"
        raise ValueError(f"Cargo.toml: cargo metadata failed: {detail}")
    try:
        metadata = json.loads(result.stdout)
    except json.JSONDecodeError as error:
        raise ValueError(f"Cargo.toml: invalid cargo metadata JSON: {error}") from error
    packages = metadata.get("packages")
    if not isinstance(packages, list):
        raise ValueError("Cargo.toml: cargo metadata missing packages list")
    for package in packages:
        manifest_path = Path(package["manifest_path"])
        resolved = manifest_path.resolve()
        if not resolved.is_relative_to(root):
            raise ValueError(f"Cargo.toml: workspace member escapes the workspace: {manifest_path}")
        reject_symlinks(root, manifest_path)
        member = resolved.parent
        cargo = read_manifest(resolved)
        yield member, cargo, package.get("targets", [])


def source_file(root: Path, base: Path, name: str | Path, targets: set[Path], at: str, *,
                directory: bool = False) -> Path:
    candidate = base / name
    try:
        path = candidate.resolve()
        if not path.is_relative_to(root):
            raise ValueError("source path escapes the workspace")
        if any(path.is_relative_to(target) for target in targets):
            raise ValueError("source path enters target/")
        reject_symlinks(root, candidate)
        if directory and not candidate.is_dir():
            raise ValueError("source path is not a directory")
        if not directory and not candidate.is_file():
            raise ValueError("source path is not a file")
    except (OSError, RuntimeError, ValueError) as error:
        raise ValueError(f"{at}: {str(name)!r}: {error}") from error
    return path


def walk_error(error: OSError) -> None:
    raise error


def raw_target_paths(cargo: dict[str, object]) -> list[str]:
    paths: list[str] = []
    package = cargo.get("package")
    if isinstance(package, dict) and isinstance(package.get("build"), str):
        paths.append(package["build"])
    lib = cargo.get("lib")
    if isinstance(lib, dict) and isinstance(lib.get("path"), str):
        paths.append(lib["path"])
    for key in ("bin", "test", "example", "bench"):
        entries = cargo.get(key)
        if isinstance(entries, list):
            for entry in entries:
                if isinstance(entry, dict) and isinstance(entry.get("path"), str):
                    paths.append(entry["path"])
    return paths


def is_cfg_test_attr(attr_tokens: list[str]) -> bool:
    """True only for `#[cfg(test)]` or `#[cfg(all(..., test, ...))]` (never doc/cfg_attr)."""
    if len(attr_tokens) < 4 or attr_tokens[0].removeprefix("r#") != "cfg" or attr_tokens[1] != "(":
        return False
    inner = attr_tokens[2:-1]
    if [t.removeprefix("r#") for t in inner] == ["test"]:
        return True
    if len(inner) >= 4 and inner[0].removeprefix("r#") == "all" and inner[1] == "(" and inner[-1] == ")":
        depth = 0
        part: list[str] = []
        for tok in inner[2:-1]:
            if tok == "," and depth == 0:
                if [t.removeprefix("r#") for t in part] == ["test"]:
                    return True
                part = []
            else:
                depth += (tok == "(") - (tok == ")")
                part.append(tok)
        return [t.removeprefix("r#") for t in part] == ["test"]
    return False


def strip_cfg_test_items(text: str) -> list[str]:
    """Return non-test significant tokens from `text`, skipping top-level/nested `#[cfg(test)]` items."""
    tokens = [tok for tok, _ in rust_tokens(text)]
    out: list[str] = []
    i = 0
    while i < len(tokens):
        if tokens[i] == "#" and i + 1 < len(tokens) and tokens[i + 1] == "[":
            depth = 0
            j = i + 1
            while j < len(tokens):
                if tokens[j] == "[":
                    depth += 1
                elif tokens[j] == "]":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            attr_tokens = tokens[i + 2 : j]
            if is_cfg_test_attr(attr_tokens):
                # Only skip real Rust items (`mod`, `fn`, `struct`, `enum`, `impl`, `use`, `const`, `static`, `type`, `trait`).
                k = j + 1
                while k < len(tokens) and tokens[k] == "#" and k + 1 < len(tokens) and tokens[k + 1] == "[":
                    d = 0
                    k += 1
                    while k < len(tokens):
                        if tokens[k] == "[":
                            d += 1
                        elif tokens[k] == "]":
                            d -= 1
                            if d == 0:
                                k += 1
                                break
                        k += 1
                # Skip optional visibility (`pub`, `pub(...)`) and qualifiers (`async`, `const`, `unsafe`).
                if k < len(tokens) and tokens[k] == "pub":
                    k += 1
                    if k < len(tokens) and tokens[k] == "(":
                        d = 0
                        while k < len(tokens):
                            d += (tokens[k] == "(") - (tokens[k] == ")")
                            k += 1
                            if d == 0:
                                break
                while k < len(tokens) and tokens[k] in ("const", "async", "unsafe"):
                    k += 1
                if k < len(tokens) and tokens[k].removeprefix("r#") in (
                    "mod", "fn", "struct", "enum", "impl", "use", "const", "static", "type", "trait"
                ):
                    while k < len(tokens) and tokens[k] not in ("{", ";"):
                        k += 1
                    if k < len(tokens) and tokens[k] == "{":
                        brace_depth = 0
                        end_idx = k
                        while end_idx < len(tokens):
                            if tokens[end_idx] == "{":
                                brace_depth += 1
                            elif tokens[end_idx] == "}":
                                brace_depth -= 1
                                if brace_depth == 0:
                                    i = end_idx + 1
                                    break
                            end_idx += 1
                        else:
                            i = len(tokens)
                        continue
                    if k < len(tokens):
                        i = k + 1
                        continue
        out.append(tokens[i])
        i += 1
    return out


def cargo_metadata_resolve(root: Path) -> dict:
    root_manifest = root / "Cargo.toml"
    result = subprocess.run(
        ["cargo", "metadata", "--format-version", "1", "--offline", "--locked", "--manifest-path", str(root_manifest)],
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        detail = result.stderr.strip() or result.stdout.strip() or f"exit {result.returncode}"
        raise ValueError(f"Cargo.toml: cargo metadata failed: {detail}")
    try:
        return json.loads(result.stdout)
    except json.JSONDecodeError as error:
        raise ValueError(f"Cargo.toml: invalid cargo metadata JSON: {error}") from error


def check_dependency_allowlist(metadata: dict) -> None:
    """Enforce workspace transitive dependency isolation for protocol, adapters, image, and workbench."""
    packages = metadata.get("packages")
    resolve = metadata.get("resolve")
    workspace_members = set(metadata.get("workspace_members") or ())
    if not isinstance(packages, list) or not isinstance(resolve, dict):
        raise ValueError("Cargo.toml: cargo metadata missing packages/resolve graph")
    nodes = resolve.get("nodes")
    if not isinstance(nodes, list):
        raise ValueError("Cargo.toml: cargo metadata resolve missing nodes")

    id_to_name = {pkg["id"]: pkg["name"] for pkg in packages}
    local_ids = {
        pkg["id"]
        for pkg in packages
        if pkg["id"] in workspace_members or pkg.get("source") is None
    }
    name_to_id = {
        pkg["name"]: pkg["id"]
        for pkg in packages
        if pkg["id"] in workspace_members
    }
    node_by_id = {node["id"]: node for node in nodes}

    def normal_build_deps(pkg_id: str) -> list[str]:
        node = node_by_id.get(pkg_id, {})
        out: list[str] = []
        for dep in node.get("deps", ()):
            dep_kinds = dep.get("dep_kinds")
            if dep_kinds is None:
                continue
            if any(dk.get("kind") in (None, "build") for dk in dep_kinds):
                out.append(dep["pkg"])
        return out

    def dev_deps(pkg_id: str) -> list[str]:
        node = node_by_id.get(pkg_id, {})
        out: list[str] = []
        for dep in node.get("deps", ()):
            dep_kinds = dep.get("dep_kinds") or ()
            if any(dk.get("kind") == "dev" for dk in dep_kinds):
                out.append(dep["pkg"])
        return out

    def transitive_workspace_closure(start_id: str) -> dict[str, list[str]]:
        """Map reachable workspace package name -> shortest path of names from start."""
        start_name = id_to_name[start_id]
        paths: dict[str, list[str]] = {}
        queue: list[tuple[str, list[str]]] = [(start_id, [start_name])]
        seen = {start_id}
        while queue:
            cur_id, cur_path = queue.pop(0)
            for dep_id in normal_build_deps(cur_id):
                if dep_id in seen:
                    continue
                seen.add(dep_id)
                dep_name = id_to_name.get(dep_id, dep_id)
                next_path = [*cur_path, dep_name]
                if dep_id in local_ids:
                    paths[dep_name] = next_path
                queue.append((dep_id, next_path))
        return paths

    pkg_by_id = {pkg["id"]: pkg for pkg in packages}
    local_names = {pkg["name"] for pkg in packages if pkg["id"] in local_ids}

    # Declarations include inactive optional and target-specific edges. Also
    # inspect the resolved graph, without filtering by kind, source or alias.
    if "ir-cert-check" in name_to_id:
        checker = name_to_id["ir-cert-check"]
        declared = pkg_by_id[checker].get("dependencies", ())
        resolved = node_by_id.get(checker, {}).get("deps", ())
        if declared or resolved:
            dep = declared[0]["name"] if declared else id_to_name[resolved[0]["pkg"]]
            raise ValueError(
                f"crates/ir-cert-check/Cargo.toml: forbidden dependency on {dep} "
                "(checker must have zero normal, build and dev dependencies)"
            )

    for crate, allowed in sorted(DIRECT_NORMAL_ALLOWLIST.items()):
        if crate not in name_to_id:
            continue
        pkg = pkg_by_id[name_to_id[crate]]
        for dep in pkg.get("dependencies", ()):
            if dep.get("kind") in (None, "build"):
                dep_name = dep.get("name")
                is_local = dep.get("path") is not None or dep_name in local_names
                if is_local and dep_name not in allowed:
                    raise ValueError(
                        f"crates/{crate}/Cargo.toml: forbidden direct dependency on {dep_name}"
                    )

    for crate, allowed in sorted(ADAPTER_WORKSPACE_CLOSURE.items()):
        if crate not in name_to_id:
            continue
        closure = transitive_workspace_closure(name_to_id[crate])
        forbidden = sorted(name for name in closure if name not in allowed)
        if forbidden:
            sample = " -> ".join(closure[forbidden[0]])
            raise ValueError(
                f"crates/{crate}/Cargo.toml: forbidden transitive workspace dependency "
                f"{forbidden} (first path: {sample})"
            )
        # Audit transitive closure of every dev-dependency (including sibling path crates).
        for dep_id in dev_deps(name_to_id[crate]):
            dep_name = id_to_name.get(dep_id, dep_id)
            if dep_id in local_ids and dep_name not in allowed:
                raise ValueError(
                    f"crates/{crate}/Cargo.toml: forbidden dev-dependency on {dep_name}"
                )
            dev_closure = transitive_workspace_closure(dep_id)
            dev_forbidden = sorted(name for name in dev_closure if name not in allowed)
            if dev_forbidden:
                sample = f"{crate} -(dev)-> " + " -> ".join(dev_closure[dev_forbidden[0]])
                raise ValueError(
                    f"crates/{crate}/Cargo.toml: forbidden transitive dev-dependency "
                    f"{dev_forbidden} (first path: {sample})"
                )

    for crate, forbidden_set in sorted(FORBIDDEN_NORMAL_TRANSITIVE.items()):
        if crate not in name_to_id:
            continue
        closure = transitive_workspace_closure(name_to_id[crate])
        forbidden = sorted(name for name in closure if name in forbidden_set)
        if forbidden:
            sample = " -> ".join(closure[forbidden[0]])
            raise ValueError(
                f"crates/{crate}/Cargo.toml: forbidden transitive workspace dependency "
                f"{forbidden} (first path: {sample})"
            )
        pkg = pkg_by_id[name_to_id[crate]]
        for dep in pkg.get("dependencies", ()):
            if dep.get("kind") in (None, "build") and dep.get("name") in forbidden_set:
                raise ValueError(
                    f"crates/{crate}/Cargo.toml: forbidden declared dependency on {dep['name']}"
                )

    # Ensure `ir-index` has no SAT/JIT dependency even as an optional dependency.
    if "ir-index" in name_to_id:
        idx_pkg = pkg_by_id[name_to_id["ir-index"]]
        for dep in idx_pkg.get("dependencies", ()):
            if dep.get("kind") in (None, "build") and dep.get("name") in QUERY_ONLY_FORBIDDEN:
                raise ValueError(
                    f"crates/ir-index/Cargo.toml: forbidden dependency on {dep['name']} (must stay completely free of SAT/JIT crates)"
                )


def check_versions_manifest(root: Path, present: set[str]) -> None:
    manifest_path = root / "versions.toml"
    if not manifest_path.is_file():
        if {"ir-index", "ir-analysis", "ir-protocol"} & present:
            raise ValueError(f"versions.toml: missing version manifest at {manifest_path}")
        return
    import tomllib
    versions = tomllib.loads(manifest_path.read_text(encoding="utf-8"))
    idx_lib = root / "crates/ir-index/src/lib.rs"
    if idx_lib.is_file():
        expected = f"pub const CURRENT_SCHEMA_VERSION: u32 = {versions['schema']['index_version']};"
        if expected not in idx_lib.read_text(encoding="utf-8"):
            raise ValueError(f"versions.toml: schema.index_version disagrees with {idx_lib}")
    snap = root / "crates/ir-index/src/session/snapshot.rs"
    if snap.is_file():
        qidx_ver = int(versions["qidx"]["version"])
        prefix = versions["qidx"]["magic_prefix"]
        prefix_bytes = ", ".join(f"b'{ch}'" for ch in prefix)
        expected_const = (
            f"const MAGIC: [u8; 8] = [{prefix_bytes}, crate::QIDX_VERSION as u8, 0];"
        )
        expected_lit = f'const MAGIC: [u8; 8] = *b"{prefix}\\x{qidx_ver:02x}\\0";'
        snap_text = snap.read_text(encoding="utf-8")
        if expected_const not in snap_text and expected_lit not in snap_text:
            raise ValueError(f"versions.toml: qidx version/magic disagrees with {snap}")
    trace = root / "crates/ir-index/src/trace.rs"
    if trace.is_file():
        expected = f"pub const VERSION: u32 = {versions['trace']['version']};"
        if expected not in trace.read_text(encoding="utf-8"):
            raise ValueError(f"versions.toml: trace.version disagrees with {trace}")
    irpb = root / "crates/ir-protocol/src/transport/protocol.rs"
    if irpb.is_file():
        text = irpb.read_text(encoding="utf-8")
        expected_magic = f'pub const MAGIC: [u8; 4] = *b"{versions["irpb"]["magic"]}";'
        expected_ver = f"pub const VERSION: u8 = {versions['irpb']['version']};"
        if expected_magic not in text or expected_ver not in text:
            raise ValueError(f"versions.toml: irpb magic/version disagrees with {irpb}")
    wire = root / "crates/ir-analysis/src/receipt/wire.rs"
    if wire.is_file():
        text = wire.read_text(encoding="utf-8")
        for key, const_name in (
            ("receipts_tag", "PACKAGE"),
            ("proof_dag_tag", "DAG"),
            ("verify_tag", "REPORT"),
        ):
            expected = f'pub const {const_name}: &str = "{versions["receipt"][key]}";'
            if expected not in text:
                raise ValueError(f"versions.toml: receipt.{key} disagrees with {wire}")
    overlay = root / "crates/ir-index/src/overlay.rs"
    if overlay.is_file():
        if "overlay" not in versions:
            raise ValueError("versions.toml: missing [overlay] version declaration")
        expected = f"pub const OVERLAY_VERSION: u32 = {versions['overlay']['version']};"
        if expected not in overlay.read_text(encoding="utf-8"):
            raise ValueError(f"versions.toml: overlay.version disagrees with {overlay}")
    stores = root / "crates/ir-index/src/overlay/stores.rs"
    if stores.is_file():
        text = stores.read_text(encoding="utf-8")
        if "hypotheses" not in versions:
            raise ValueError("versions.toml: missing [hypotheses] version declaration")
        expected = f"pub const HYPOTHESES_VERSION: u32 = {versions['hypotheses']['version']};"
        if expected not in text:
            raise ValueError(f"versions.toml: hypotheses.version disagrees with {stores}")
        if "assumptions" not in versions:
            raise ValueError("versions.toml: missing [assumptions] version declaration")
        expected = f"pub const ASSUMPTIONS_VERSION: u32 = {versions['assumptions']['version']};"
        if expected not in text:
            raise ValueError(f"versions.toml: assumptions.version disagrees with {stores}")
    lib_rs = root / "crates/ir-index/src/lib.rs"
    if lib_rs.is_file():
        expected_qidx = f"pub const QIDX_VERSION: u32 = {versions['qidx']['version']};"
        if expected_qidx not in lib_rs.read_text(encoding="utf-8"):
            raise ValueError(f"versions.toml: qidx.version disagrees with {lib_rs}")
    refresh = root / "crates/ir-workbench/src/workspace/refresh.rs"
    if refresh.is_file():
        text = refresh.read_text(encoding="utf-8")
        if "workspace_build" not in versions:
            raise ValueError("versions.toml: missing [workspace_build] version declaration")
        expected = f"pub const WORKSPACE_BUILD_VERSION: u32 = {versions['workspace_build']['version']};"
        if expected not in text:
            raise ValueError(f"versions.toml: workspace_build.version disagrees with {refresh}")
        if "accepted_premises" not in versions:
            raise ValueError("versions.toml: missing [accepted_premises] version declaration")
        expected = f"pub const ACCEPTED_PREMISES_VERSION: u32 = {versions['accepted_premises']['version']};"
        if expected not in text:
            raise ValueError(f"versions.toml: accepted_premises.version disagrees with {refresh}")
    pseudo_json = root / "crates/ir-report/src/pseudo/json.rs"
    if pseudo_json.is_file():
        if "pseudo_json" not in versions:
            raise ValueError("versions.toml: missing [pseudo_json] version declaration")
        expected = f"pub const PSEUDO_JSON_VERSION: u32 = {versions['pseudo_json']['version']};"
        if expected not in pseudo_json.read_text(encoding="utf-8"):
            raise ValueError(f"versions.toml: pseudo_json.version disagrees with {pseudo_json}")
    patches = root / "crates/ir-workbench/src/workspace/patches.rs"
    if patches.is_file():
        if "patch_set" not in versions:
            raise ValueError("versions.toml: missing [patch_set] version declaration")
        expected = f"pub const PATCH_SET_VERSION: u32 = {versions['patch_set']['version']};"
        if expected not in patches.read_text(encoding="utf-8"):
            raise ValueError(f"versions.toml: patch_set.version disagrees with {patches}")


def check_query_only_graphs(root: Path, present: set[str]) -> None:
    """Resolve the exact isolated normal/build Cargo graph for each query-only root."""
    check_versions_manifest(root, present)
    checks = (
        ("ir-index", [], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-index", ["--no-default-features"], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-index", ["--all-features"], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-report", [], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-report", ["--no-default-features"], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-report", ["--all-features"], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-protocol", ["--all-features"], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-linux-adapter", ["--all-features"], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-mgba-adapter", ["--all-features"], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-gdb-adapter", ["--all-features"], QUERY_ONLY_FORBIDDEN, frozenset()),
        ("ir-sat", ["--all-features"], frozenset({"ir-workbench"}), frozenset()),
        ("ir-analysis", ["--all-features"], frozenset({"arch-x86"}), frozenset()),
    )
    for crate, extra, forbidden_set, required_set in checks:
        if crate not in present:
            continue
        cmd = [
            "cargo", "tree", "--locked", "--offline", "--prefix", "none",
            "--edges", "normal,build", "-p", crate, *extra,
        ]
        result = subprocess.run(cmd, cwd=root, check=False, capture_output=True, text=True)
        if result.returncode != 0:
            raise ValueError(f"Cargo.toml: cargo tree failed for {crate}: {result.stderr.strip()}")
        deps = set()
        for line in result.stdout.splitlines():
            parts = line.split()
            if parts:
                deps.add(parts[0])
        forbidden = sorted(deps & forbidden_set)
        if forbidden:
            raise ValueError(
                f"crates/{crate}/Cargo.toml: forbidden active normal/build dependency {forbidden} "
                f"(checked via `{' '.join(cmd)}`)"
            )
        missing = sorted(required_set - deps)
        if missing:
            raise ValueError(
                f"crates/{crate}/Cargo.toml: expected active normal/build dependency {missing} "
                f"(checked via `{' '.join(cmd)}`)"
            )


def check_determinism_policy(root: Path, extra_paths: set[Path] | None = None) -> None:
    whole = root / WHOLE_DIR
    if not whole.is_dir():
        return
    candidates = {p for p in whole.rglob("*.rs")}
    if extra_paths:
        for p in extra_paths:
            if p.is_relative_to(whole):
                candidates.add(p)
    for path in sorted(candidates):
        rel = path.relative_to(root)
        if rel.name == "tests.rs" or "tests" in rel.parts:
            continue
        if rel in NONDET_ALLOWED_FULL:
            continue
        tokens = strip_cfg_test_items(path.read_text(encoding="utf-8-sig"))
        for raw_tok in tokens:
            tok = raw_tok.removeprefix("r#")
            if not IDENTIFIER.fullmatch(tok):
                continue
            if NONDET_HASH_TYPES.fullmatch(tok):
                raise ValueError(f"{rel}: non-deterministic collection {tok} is forbidden in pure whole-program analysis modules")
            if rel not in NONDET_ALLOWED_TIMING_AND_ATOMICS and NONDET_CLOCK_ATOMIC.fullmatch(tok):
                raise ValueError(f"{rel}: non-deterministic primitive {tok} is forbidden in pure whole-program analysis modules")


def check_workspace(root: Path) -> None:
    root = root.resolve()
    root_path = Path("Cargo.toml")
    reject_symlinks(root, root / root_path)
    try:
        manifest = read_manifest(root / root_path)
    except FileNotFoundError as error:
        raise ValueError("Cargo.toml: workspace manifest is missing") from error
    workspace = table(manifest, "workspace", root_path)
    workspace_lints = table(workspace, "lints", root_path)
    if table(workspace_lints, "rust", root_path) != {"unsafe_code": "forbid"}:
        raise ValueError('Cargo.toml: expected [workspace.lints.rust] unsafe_code = "forbid" only')
    clippy = table(workspace_lints, "clippy", root_path)
    for lint, level in CLIPPY.items():
        if clippy.get(lint) != level:
            raise ValueError(f'Cargo.toml: expected [workspace.lints.clippy] {lint} = "{level}"')

    members = list(cargo_metadata_members(root))
    targets = {root / "target", *(member / "target" for member, _, _ in members)}
    scanned = set()
    checker_dir = root / CHECKER_DIR

    def scan(path: Path, root_module: bool) -> None:
        pending = [(path, root_module)]
        while pending:
            source, root_module = pending.pop()
            root_module |= source.name in ("lib.rs", "main.rs", "mod.rs")
            key = (source, root_module)
            if key in scanned:
                continue
            scanned.add(key)
            with source.open(encoding="utf-8-sig", newline="") as stream:
                text = stream.read()
            for reference, at, kind in check_source(source.relative_to(root), text, root_module):
                target = source_file(root, root, reference, targets, at, directory=kind == "dir")
                if source.is_relative_to(checker_dir) and not target.is_relative_to(checker_dir):
                    raise ValueError(f"{at}: source reference escapes ir-cert-check: {reference}")
                if kind in ("include", "mod"):
                    # Both include! and explicit #[path] start inline modules
                    # in the target's directory, not a directory named for its stem.
                    pending.append((target, True))

    for member, cargo, cargo_targets in members:
        path = (member / "Cargo.toml").relative_to(root)
        lints = table(cargo, "lints", path)
        package = table(cargo, "package", path)
        name = package.get("name")
        if not isinstance(name, str):
            raise ValueError(f"{path}: package.name must be a string")
        if name == "ir-cert-check":
            if lints != workspace_lints:
                raise ValueError(f"{path}: standalone checker must declare workspace lint levels explicitly")
            if "workspace" in package or any(
                isinstance(value, dict) and value.get("workspace") for value in package.values()
            ):
                raise ValueError(f"{path}: standalone checker cannot inherit package fields")
            if not any(
                "lib" in target["kind"] and Path(target["src_path"]) == root / CHECKER_LIB
                for target in cargo_targets
            ):
                raise ValueError(f"{path}: expected checker library at {CHECKER_LIB}")
        elif name in AUDITED_CRATES:
            if "workspace" in lints or table(lints, "rust", path) != {"unsafe_code": "deny"}:
                raise ValueError(f'{path}: expected [lints.rust] unsafe_code = "deny" only')
            if table(lints, "clippy", path) != clippy:
                raise ValueError(f"{path}: [lints.clippy] must match [workspace.lints.clippy]")
        elif lints.get("workspace") is not True or len(lints) != 1:
            raise ValueError(f"{path}: expected [lints] workspace = true with no overrides")

        for entry in raw_target_paths(cargo):
            raw_path = Path(entry)
            if raw_path.is_absolute():
                if not raw_path.resolve().is_relative_to(root):
                    raise ValueError(f"{path}: raw target path escapes the workspace: {entry!r}")
                reject_symlinks(root, raw_path)
            else:
                reject_symlinks(root, member / raw_path)

        for entry in cargo_targets:
            src_path = entry.get("src_path")
            if not isinstance(src_path, str):
                raise ValueError(f"{path}: target src_path must be a source path")
            kind = "/".join(entry.get("kind", ["target"]))
            source = source_file(root, member, src_path, targets, f"{path}: {kind}.src_path")
            if not source.is_relative_to(member):
                raise ValueError(f"{path}: {kind}.src_path must stay inside the member")
            scan(source, True)

        for folder, dirs, files in os.walk(member, onerror=walk_error):
            folder = Path(folder)
            for name in (*dirs, *files):
                entry = folder / name
                if entry.is_symlink():
                    raise ValueError(f"{entry.relative_to(root)}: symlink is not allowed in a workspace source tree")
            dirs[:] = sorted(name for name in dirs if folder / name not in targets)
            entries_are_roots = folder.relative_to(member) in CARGO_TARGET_DIRS
            for filename in sorted(files):
                if filename.endswith(".rs"):
                    source = folder / filename
                    if (source, True) not in scanned:
                        scan(source, entries_are_roots or filename == "build.rs" and folder == member)

    check_determinism_policy(root, {source for source, _ in scanned})
    metadata = cargo_metadata_resolve(root)
    check_dependency_allowlist(metadata)
    present = {
        pkg["name"]
        for pkg in metadata.get("packages", ())
        if pkg["id"] in set(metadata.get("workspace_members") or ())
    }
    check_query_only_graphs(root, present)


if __name__ == "__main__":
    try:
        check_workspace(Path(__file__).resolve().parents[1])
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    print("Workspace safety policy passed.")
