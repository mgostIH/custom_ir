#!/usr/bin/env python3
"""Bind an opt-in runtime contract pack to the symbols of a CLI index."""

import argparse
import gzip
import json
import re
import subprocess
from itertools import chain
from pathlib import Path


def records(stream):
    for line in stream:
        record = json.loads(line)
        if not isinstance(record, dict):
            raise ValueError("a record is not a JSON object")
        yield record


def read_pack(path):
    with path.open(encoding="utf-8") as stream:
        rows = records(stream)
        header = next(rows, {})
        abi = header.get("abi")
        if header != {"version": 1, "isa": "x86", "abi": abi} or abi not in ("sysv", "win64"):
            raise ValueError("expected a version 1 SysV or Win64 x86 pack")
        by_symbol = {}
        local = {}
        for row in rows:
            symbol = row.pop("symbol")
            dlls = row.pop("dlls", None)
            aliases = row.pop("local_symbols", [symbol])
            if not isinstance(aliases, list) or any(
                not isinstance(alias, str) or not alias or "\n" in alias or "!" in alias for alias in aliases
            ) or len(aliases) != len(set(aliases)):
                raise ValueError(f"invalid local symbols for {symbol!r}")
            if not isinstance(symbol, str) or not symbol or "!" in symbol or "address" in row:
                raise ValueError(f"invalid pack entry for {symbol!r}")
            if abi == "win64":
                if not isinstance(dlls, list) or not dlls or any(
                    not isinstance(dll, str) or not dll or dll == "*" or "*" in dll[:-1]
                    or "!" in dll or dll != dll.lower() for dll in dlls
                ):
                    raise ValueError(f"invalid DLL scope for {symbol!r}")
            elif dlls is not None:
                raise ValueError(f"unexpected DLL scope for {symbol!r}")
            by_symbol.setdefault(symbol, []).append((dlls, row))
            for alias in aliases:
                local.setdefault(alias, []).append((symbol, row))
    return header, by_symbol, local


def dll_matches(dll, pattern):
    return dll.startswith(pattern[:-1]) if pattern.endswith("*") else dll == pattern


def demangled(names, by_symbol):
    raw = sorted(name for name in names if re.fullmatch(r"_[RZ][A-Za-z0-9_]+", name))
    if not raw:
        return
    result = subprocess.run(["llvm-cxxfilt"], input="\n".join(raw) + "\n",
                            text=True, capture_output=True, check=True).stdout.splitlines()
    if len(result) != len(raw):
        raise ValueError("unexpected demangler output")
    for before, after in zip(raw, result):
        if before != after and after in by_symbol:
            yield before, after


def bind_local(rows, bound, imported, by_symbol):
    named = {}
    for row in rows:
        kind = row.get("kind")
        if kind in ("exports", "reuse", "end"):
            break
        if kind != "function":
            raise ValueError(f"unexpected index record {kind!r}")
        data = row["data"]
        context, address = data["entry"]
        if context == 0 and not data.get("declared") and address not in imported:
            named.setdefault(data["name"], set()).add(address)
    else:
        raise ValueError("truncated index function section")
    matched = {}
    pairs = ((name, name) for name in sorted(named.keys() & by_symbol.keys()))
    for raw, alias in chain(pairs, demangled(named, by_symbol)):
        if len(by_symbol[alias]) != 1 or len(named[raw]) != 1:
            raise ValueError(f"ambiguous local runtime contract for {alias!r}")
        symbol, body = by_symbol[alias][0]
        address = next(iter(named[raw]))
        if symbol in matched and matched[symbol] != address:
            raise ValueError(f"ambiguous local runtime symbol {alias!r}")
        if address in bound and bound[address] != {"address": [0, address], **body}:
            raise ValueError(f"conflicting local runtime contract for {symbol!r} at {address:#x}")
        matched[symbol] = address
        bound[address] = {"address": [0, address], **body}


def bind(index, pack, include_local_symbols=False):
    identity, by_symbol, local = read_pack(pack)
    with gzip.open(index, "rt", encoding="utf-8") as stream:
        rows = records(stream)
        first = next(rows, {})
        if first.get("kind") != "header":
            raise ValueError("expected a CLI index header")
        header = first["header"]
        isa, abi = header["isa"], header["abi"]
        if (isa, abi) != (identity["isa"], identity["abi"]):
            raise ValueError(f"pack is for {identity['isa']}/{identity['abi']}, not {isa}/{abi}")
        sha1 = header["sha1"]
        if not isinstance(sha1, str) or len(sha1) != 40 or any(c not in "0123456789abcdef" for c in sha1):
            raise ValueError("invalid image SHA-1 in index header")
        bound = {}
        imported = set()
        # The ELF and PE loaders emit zero-size objects only for bound imports.
        # The writer places all objects before the first function or trailer.
        for row in rows:
            kind = row.get("kind")
            if kind in ("function", "exports", "reuse", "end"):
                break
            if kind != "object":
                raise ValueError(f"unexpected index record {kind!r}")
            obj = row["data"]
            if obj["size"] != 0:
                continue
            if include_local_symbols:
                imported.add(obj["base"])
            name = obj["name"]
            dll, _, symbol = name.partition("!") if abi == "win64" else (None, None, name)
            matches = [body for dlls, body in by_symbol.get(symbol, ())
                       if dlls is None or any(dll_matches(dll, pat) for pat in dlls)]
            if not matches:
                continue
            address = obj["base"]
            if len(matches) != 1 or address in bound:
                raise ValueError(f"ambiguous runtime contract for {name!r} at {address:#x}")
            bound[address] = {"address": [0, address], **matches[0]}
        else:
            raise ValueError("truncated index object section")
        if include_local_symbols and row["kind"] == "function":
            bind_local(chain((row,), rows), bound, imported, local)
    manifest = {"version": 1, "sha1": sha1, "isa": isa, "abi": abi,
                "contracts": ["declared-callee-contracts"]}
    return manifest, bound


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path, help="gzip NDJSON index written by --index-out")
    parser.add_argument("pack", type=Path, help="runtime pack JSONL")
    parser.add_argument("project", type=Path, help="new output project directory")
    parser.add_argument("--include-local-symbols", action="store_true",
                        help="also declare exact, unambiguous local runtime symbols")
    args = parser.parse_args()
    try:
        manifest, bound = bind(args.index, args.pack, args.include_local_symbols)
        args.project.mkdir()
        (args.project / "facts").mkdir()
        (args.project / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        with (args.project / "facts" / "contracts.jsonl").open("w", encoding="utf-8") as stream:
            for address in sorted(bound):
                stream.write(json.dumps(bound[address]) + "\n")
    except (OSError, EOFError, KeyError, TypeError, ValueError, subprocess.SubprocessError) as error:
        parser.error(str(error))
    label = "runtime bindings" if args.include_local_symbols else "imports"
    print(f"matched {len(bound)} {label}")


if __name__ == "__main__":
    main()
