#!/usr/bin/env python3
"""Enforce the workspace's unsafe-code boundaries without building Rust targets."""

import os
import re
import sys
import tomllib
from collections.abc import Iterator
from pathlib import Path


AUDITED_CRATES = {"ir-cranelift", "ir-linux-adapter"}
CLIPPY = {"unwrap_used": "warn", "wildcard_enum_match_arm": "deny"}
CRANELIFT = Path("crates/ir-cranelift/src/lib.rs")
ADAPTER_MAIN = Path("crates/ir-linux-adapter/src/main.rs")
ADAPTER_SYS = Path("crates/ir-linux-adapter/src/sys.rs")
CARGO_TARGET_DIRS = {Path(path) for path in ("src/bin", "tests", "benches", "examples")}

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

    def location(index: int) -> str:
        line = source.count("\n", 0, lexed[index][1]) + 1
        return f"{path}:{line}"

    def reference(index: int, arg: list[str], kind: str) -> tuple[str, str]:
        at = location(index)
        try:
            if len(arg) != 1:
                raise ValueError("expected a literal Rust source path")
            return literal_path(arg[0]), at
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

    def inline_module(brace: int) -> str | None:
        if brace >= 2 and tokens[brace - 2] == "mod" and tokens[brace:brace + 1] == ["{"]:
            name = tokens[brace - 1].removeprefix("r#")
            if name.isidentifier():
                return name
        return None

    depth = leading_end = 0
    run_members = set()
    modules: list[tuple[int, tuple[Path, ...]]] = []
    redirects: dict[int, tuple[list[Path], bool]] = {}
    root_dirs = (path.parent,)
    inline_root = path.parent if root_module else path.with_suffix("")
    has_deny = exception_used = False
    unsafe_allowed = path in (CRANELIFT, ADAPTER_SYS)
    audited = len(path.parts) >= 2 and path.parts[0] == "crates" and path.parts[1] in AUDITED_CRATES
    for i, token in enumerate(tokens):
        if token == "unsafe" and not unsafe_allowed:
            raise ValueError(f"{location(i)}: unsafe token outside an audited file")
        if token in ("include", "r#include"):
            opener = tokens[i + 2:i + 3]
            if tokens[i + 1:i + 2] == ["!"] and opener and opener[0] in OPEN:
                close = CLOSE[OPEN.index(opener[0])]
                end = i + (5 if tokens[i + 4:i + 5] == [","] else 4)
                arg = tokens[i + 3:i + 4] if tokens[end:end + 1] == [close] else []
                name, at = reference(i, arg, "include!")
                yield path.parent / name, at, "include"
            elif audited:
                raise ValueError(f"{location(i)}: audited crates require literal include! calls")
        if token == "#" and i not in run_members and (attr := attribute(i)):
            inner, meta, end = attr
            run = [(i, meta)]
            if not depth and inner and i == leading_end:
                leading_end = end
                has_deny |= meta == ["deny", "(", "unsafe_code", ")"]
            if not inner:
                while (next_attr := attribute(end)) and not next_attr[0]:
                    _, following, next_end = next_attr
                    run.append((end, following))
                    run_members.add(end)
                    end = next_end

            item = tokens[end:end + 3]
            audited_item = not depth and not inner and (
                path == ADAPTER_MAIN and item == ["mod", "sys", ";"]
                or path == CRANELIFT and item[:2] == ["fn", "invoke"] and item[2:] in (["("], ["<"])
            )
            for index, original in run:
                for meta, conditional in meta_attributes(original):
                    if meta[0].removeprefix("r#") == "path":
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
        if token == "{" and (name := inline_module(i)):
            dirs = modules[-1][1] if modules else (inline_root,)
            paths, unconditional = redirects.pop(i, ([], False))
            if not unconditional:
                paths.extend(folder / name for folder in dirs)
            modules.append((depth, tuple(dict.fromkeys(paths))))
        if token in OPEN:
            depth += 1
        elif token in CLOSE:
            depth -= 1
            if token == "}" and modules and modules[-1][0] == depth:
                modules.pop()

    if path == ADAPTER_MAIN and not has_deny:
        raise ValueError(f"{path}: expected #![deny(unsafe_code)] among leading inner attributes")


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


def workspace_members(root: Path, manifest: dict, workspace: dict):
    root_path = Path("Cargo.toml")

    def patterns(key: str) -> list[str]:
        values = workspace.get(key, [])
        if not isinstance(values, list) or not all(isinstance(value, str) for value in values):
            raise ValueError(f"Cargo.toml: workspace.{key} must be an array of strings")
        return values

    def member_path(path: Path) -> Path:
        member = path.resolve()
        if not member.is_relative_to(root):
            raise ValueError(f"Cargo.toml: workspace member escapes the workspace: {path}")
        reject_symlinks(root, path)
        return member

    excluded = tuple(Path(os.path.abspath(root / entry)) for entry in patterns("exclude"))

    def is_excluded(member: Path) -> bool:
        member = Path(os.path.abspath(member))
        return any(member.is_relative_to(prefix) for prefix in excluded)

    explicit = {root} if "package" in manifest else set()
    pending = set()
    for pattern in patterns("members"):
        if any(char in pattern for char in "*?["):
            matches = [path for path in root.glob(pattern) if path.is_dir()]
            if not matches:
                raise ValueError(f"Cargo.toml: workspace member glob {pattern!r} matches no directories")
            pending.update(member_path(path) for path in matches if not is_excluded(path))
        else:
            explicit.add(member_path(root / pattern))

    pending.update(explicit)
    seen = set()
    inherited = table(workspace, "dependencies", root_path)
    while pending:
        member = min(pending)
        pending.remove(member)
        if member in seen:
            continue
        seen.add(member)
        path = (member / "Cargo.toml").relative_to(root)
        if not (root / path).is_file():
            raise ValueError(f"{path}: workspace member has no Cargo.toml")
        reject_symlinks(root, root / path)
        cargo = manifest if member == root else read_manifest(root / path)
        yield member, cargo

        # Cargo also makes in-tree path dependencies workspace members by default.
        targets = table(cargo, "target", path)
        for scope in (cargo, *(table(targets, key, path) for key in targets)):
            for kind in ("dependencies", "build-dependencies", "dev-dependencies",
                         "build_dependencies", "dev_dependencies"):
                for name, dep in table(scope, kind, path).items():
                    if not isinstance(dep, dict):
                        continue
                    base = member
                    if dep.get("workspace") is True:
                        dep = inherited.get(name)
                        base = root
                    if isinstance(dep, dict) and "path" in dep:
                        if not isinstance(dep["path"], str):
                            raise ValueError(f"{path}: dependency {name} path must be a string")
                        candidate = base / dep["path"]
                        resolved = candidate.resolve()
                        if (resolved.is_relative_to(root) and resolved not in seen
                                and (resolved in explicit or not is_excluded(candidate))):
                            pending.add(member_path(candidate))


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

    members = list(workspace_members(root, manifest, workspace))
    targets = {root / "target", *(member / "target" for member, _ in members)}
    scanned = set()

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
                if kind != "dir":
                    pending.append((target, kind == "mod"))

    for member, cargo in members:
        path = (member / "Cargo.toml").relative_to(root)
        lints = table(cargo, "lints", path)
        package = table(cargo, "package", path)
        name = package.get("name")
        if not isinstance(name, str):
            raise ValueError(f"{path}: package.name must be a string")
        if name in AUDITED_CRATES:
            if "workspace" in lints or table(lints, "rust", path) != {"unsafe_code": "deny"}:
                raise ValueError(f'{path}: expected [lints.rust] unsafe_code = "deny" only')
            if table(lints, "clippy", path) != clippy:
                raise ValueError(f"{path}: [lints.clippy] must match [workspace.lints.clippy]")
        elif lints.get("workspace") is not True or len(lints) != 1:
            raise ValueError(f"{path}: expected [lints] workspace = true with no overrides")

        def scan_target(value: str, field: str) -> None:
            if not isinstance(value, str):
                raise ValueError(f"{path}: {field} must be a source path")
            source = source_file(root, member, value, targets, f"{path}: {field}")
            if not source.is_relative_to(member):
                raise ValueError(f"{path}: {field} must stay inside the member")
            scan(source, True)

        build = package.get("build", False)
        if build is True:
            if (member / "build.rs").exists():
                scan_target("build.rs", "package.build")
        elif build is not False:
            scan_target(build, "package.build")

        lib = table(cargo, "lib", path)
        if "path" in lib:
            scan_target(lib["path"], "lib.path")
        for kind in ("bin", "test", "example", "bench"):
            entries = cargo.get(kind, [])
            if not isinstance(entries, list) or not all(isinstance(entry, dict) for entry in entries):
                raise ValueError(f"{path}: {kind} must be an array of TOML tables")
            for entry in entries:
                if "path" in entry:
                    scan_target(entry["path"], f"{kind}.path")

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


if __name__ == "__main__":
    try:
        check_workspace(Path(__file__).resolve().parents[1])
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    print("Workspace safety policy passed.")
