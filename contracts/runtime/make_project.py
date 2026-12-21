#!/usr/bin/env python3
"""Bind an opt-in runtime contract pack to the symbols of a CLI index."""

import argparse
import gzip
import hashlib
import json
import re
import struct
import subprocess
import tempfile
import tomllib
from itertools import chain
from os import environ
from pathlib import Path

INDEX_VERSION = tomllib.loads(
    (Path(__file__).resolve().parents[2] / "versions.toml").read_text(encoding="utf-8")
)["schema"]["index_version"]


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def records(stream):
    for line in stream:
        record = json.loads(line, object_pairs_hook=unique_object)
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


def local_matches(names, by_symbol):
    pairs = ((name, name) for name in sorted(names.keys() & by_symbol.keys()))
    yield from chain(pairs, demangled(names, by_symbol))


def canonical(pc):
    return 0 <= pc < 1 << 47 or (1 << 64) - (1 << 47) <= pc < 1 << 64


def placed_code(image, bias):
    # ELF64 program headers. Match the loader's checked placement of LOAD,
    # DYNAMIC, GNU_EH_FRAME and GNU_RELRO, including the exclusive end.
    if not canonical(bias) or bias % 4096:
        raise ValueError("ELF load bias is not a canonical page address")
    ph = struct.Struct("<IIQQQQQQ")
    offset, stride, count = struct.unpack_from("<Q14xHH", image, 32)
    if stride != ph.size or not count or offset + count * stride > len(image):
        raise ValueError("invalid ELF program headers")
    code = []
    for pos in range(offset, offset + count * stride, stride):
        kind, flags, file_offset, vaddr, _, filesz, memsz, _ = ph.unpack_from(image, pos)
        if not memsz or kind not in (1, 2, 0x6474e550, 0x6474e552):
            continue
        start = bias + vaddr
        end = start + memsz
        if not canonical(start) or end >= 1 << 64 or not canonical(end - 1):
            raise ValueError("ELF segment does not fit the canonical address space")
        if kind == 1:
            if filesz > memsz or memsz > 1 << 30 or file_offset + filesz > len(image):
                raise ValueError("invalid ELF load segment")
            if flags & 1 and filesz:
                code.append((start, start + filesz))
    return code


def elf_function_names(path, sha1, placement):
    image = path.read_bytes()
    if hashlib.sha1(image).hexdigest() != sha1:
        raise ValueError("--elf SHA-1 does not match the index")
    if len(image) < 64 or image[:6] != b"\x7fELF\x02\x01" or image[16:20] not in (
        b"\x02\x00\x3e\x00", b"\x03\x00\x3e\x00",
    ):
        raise ValueError("--elf must be a little-endian x86-64 ELF executable or shared object")
    bias = placement["load_base"]
    fixed = image[16] == 2
    if placement["mode"] != ("fixed" if fixed else "position_independent") or (fixed and bias):
        raise ValueError("index loader placement disagrees with ELF type")
    code = placed_code(image, bias)
    # Inspect exactly the bytes whose digest and placement we checked.
    with tempfile.NamedTemporaryFile() as snapshot:
        snapshot.write(image)
        snapshot.flush()
        result = subprocess.run(
            ["readelf", "--wide", "--symbols", "--", snapshot.name],
            check=True, capture_output=True, encoding="utf-8", errors="surrogateescape",
            env={**environ, "LC_ALL": "C"},
        )
        relocs = subprocess.run(
            ["readelf", "--wide", "--relocs", "--", snapshot.name],
            check=True, capture_output=True, encoding="utf-8", errors="surrogateescape",
            env={**environ, "LC_ALL": "C"},
        )
    if result.stderr or relocs.stderr:
        err = (result.stderr or relocs.stderr).strip()
        raise ValueError(f"cannot verify ELF symbol/relocation tables: {err}")
    names = {}
    resolvers = set()
    for line in relocs.stdout.split("\n"):
        columns = line.split()
        if len(columns) >= 4 and columns[2] == "R_X86_64_IRELATIVE":
            addend = int(columns[3], 16)
            placed = bias + addend
            if placed >= 1 << 64:
                raise ValueError("ELF IRELATIVE resolver address overflow")
            resolvers.add(placed)
    for line in result.stdout.split("\n"):
        columns = line.split(maxsplit=7)
        if len(columns) not in (7, 8) or columns[3] not in ("FUNC", "IFUNC") or not columns[6].isdigit():
            continue
        placed = bias + int(columns[1], 16)
        if placed >= 1 << 64:
            raise ValueError("ELF symbol address overflow")
        if columns[3] == "IFUNC":
            resolvers.add(placed)
        # readelf renders GNU version suffixes on dynamic symbols. Include
        # those definitions in the ambiguity check under the unversioned name.
        name = columns[7].partition("@")[0] if len(columns) == 8 else ""
        if name:
            names.setdefault(name, set()).add(placed)
    return names, resolvers, code


def resolved_local_matches(names, by_symbol):
    matched = {}
    by_address = {}
    for raw, alias in local_matches(names, by_symbol):
        if len(by_symbol[alias]) != 1 or len(names[raw]) != 1:
            raise ValueError(f"ambiguous local runtime contract for {alias!r}")
        symbol, body = by_symbol[alias][0]
        address = next(iter(names[raw]))
        if symbol in matched and matched[symbol] != address:
            raise ValueError(f"ambiguous local runtime symbol {alias!r}")
        previous = by_address.setdefault(address, symbol)
        if previous != symbol:
            raise ValueError(f"ambiguous local runtime contracts {previous!r} and {symbol!r} at {address:#x}")
        matched[symbol] = address
        yield symbol, body, address


def bind_local(rows, bound, imported, by_symbol, elf_names):
    named = {}
    for row in rows:
        kind = row.get("kind")
        if kind in ("linked_dispatch", "exports", "reuse", "end"):
            break
        if kind != "function":
            raise ValueError(f"unexpected index record {kind!r}")
        data = row["data"]
        context, address = data["entry"]
        result = data["component"]["result"]
        machine = result["retained"] if result["kind"] == "failed" else result["body"]["machine"]
        if context == 0 and not machine.get("declared") and address not in imported:
            name = data["name"]
            if elf_names is not None:
                if name not in elf_names:
                    continue
                if elf_names[name] != {address}:
                    raise ValueError(f"index entry for {name!r} does not match the placed ELF symbol at {next(iter(elf_names[name])):#x}")
            named.setdefault(name, set()).add(address)
    else:
        raise ValueError("truncated index function section")
    for symbol, body, address in resolved_local_matches(named, by_symbol):
        if address in bound and bound[address] != {"address": [0, address], **body}:
            raise ValueError(f"conflicting local runtime contract for {symbol!r} at {address:#x}")
        bound[address] = {"address": [0, address], **body}


def bind(index, pack, include_local_symbols=False, *, elf=None):
    identity, by_symbol, local = read_pack(pack)
    with gzip.open(index, "rt", encoding="utf-8") as stream:
        rows = records(stream)
        first = next(rows, {})
        if first.get("kind") != "header":
            raise ValueError("expected a CLI index header")
        version = first.get("version")
        if type(version) is not int or version != INDEX_VERSION:
            raise ValueError(f"unsupported index version {version} (expected {INDEX_VERSION})")
        header = first["header"]["semantic_contract"]
        isa, abi = header["isa"], header["abi"]
        if (isa, abi) != (identity["isa"], identity["abi"]):
            raise ValueError(f"pack is for {identity['isa']}/{identity['abi']}, not {isa}/{abi}")
        placement = header["placement"]
        load_base = placement["load_base"]
        if placement["kind"] != ("pe32_plus" if abi == "win64" else "elf64") or (
            type(load_base) is not int or not 0 <= load_base < 1 << 64
        ):
            raise ValueError("invalid index loader placement")
        sha1 = header["sha1"]
        if not isinstance(sha1, str) or len(sha1) != 40 or any(c not in "0123456789abcdef" for c in sha1):
            raise ValueError("invalid image SHA-1 in index header")
        elf_names = None
        if include_local_symbols and abi == "sysv":
            if elf is None:
                raise ValueError("--include-local-symbols for SysV requires --elf")
            definitions, resolvers, code = elf_function_names(elf, sha1, placement)
            for _ in resolved_local_matches(definitions, local):
                pass  # Check all aliases, including IFUNCs, before filtering.
            # An IFUNC PC names its resolver, even under a FUNC alias.
            elf_names = {raw: definitions[raw] for raw, _ in local_matches(definitions, local)
                         if definitions[raw].isdisjoint(resolvers)
                         and any(lo <= next(iter(definitions[raw])) < hi for lo, hi in code)}
        elif elf is not None:
            raise ValueError("--elf requires --include-local-symbols and a SysV index")
        bound = {}
        imported = set()
        # The ELF and PE loaders emit zero-size objects only for bound imports.
        # The writer places all objects before the first function or trailer.
        import_prov = "pe_import" if abi == "win64" else "elf_import"
        for row in rows:
            kind = row.get("kind")
            if kind in ("function", "linked_dispatch", "exports", "reuse", "end"):
                break
            if kind != "object":
                raise ValueError(f"unexpected index record {kind!r}")
            obj = row["data"]
            if obj.get("provenance") != import_prov or obj["size"] != 0:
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
            bind_local(chain((row,), rows), bound, imported, local, elf_names)
    manifest = {"version": 1, "sha1": sha1, "isa": isa, "abi": abi,
                "load_base": load_base, "contracts": ["declared-callee-contracts"]}
    return manifest, bound


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path, help="gzip NDJSON index written by --index-out")
    parser.add_argument("pack", type=Path, help="runtime pack JSONL")
    parser.add_argument("project", type=Path, help="new output project directory")
    parser.add_argument("--include-local-symbols", action="store_true",
                        help="also declare exact, unambiguous local runtime symbols")
    parser.add_argument("--elf", type=Path, help="original ELF used to verify local SysV symbol aliases")
    args = parser.parse_args()
    try:
        manifest, bound = bind(args.index, args.pack, args.include_local_symbols, elf=args.elf)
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
