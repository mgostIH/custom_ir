#!/usr/bin/env python3
"""Clean-room smoke test for an extracted custom_ir Linux x86-64 release tarball.

Extracts into an isolated temp directory with a scrubbed environment (no Rust,
Cargo, source checkout, or guest files in PATH or cwd), checks SHA256SUMS and
ELF dynamic tags, exercises CLI + inline MCP + each advertised live adapter
separately, and treats skipped live checks as failures.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import sys
import tarfile
import tempfile
import threading

sys.dont_write_bytecode = True

from release_package import (
    MANDATORY_BINARIES, find_forbidden_paths,
    is_allowed_system_lib_path, parse_dynamic_tags, sha256_file, verify_elf_x86_64,
)


def scrubbed_env(home_dir: Path) -> dict[str, str]:
    return {
        'HOME': str(home_dir),
        'PATH': '/usr/bin:/bin',
        'LANG': 'C.UTF-8',
        'LC_ALL': 'C.UTF-8',
        'DEBUGINFOD_URLS': '',
    }


def extract_archive(archive: Path, dest: Path) -> Path:
    with tarfile.open(archive, 'r:gz') as tf:
        for member in tf.getmembers():
            p = Path(member.name)
            if p.is_absolute() or '..' in p.parts:
                raise ValueError(f'unsafe tar entry: {member.name}')
            if member.issym() or member.islnk():
                raise ValueError(f'link entry disallowed in release archive: {member.name}')
        tf.extractall(dest, filter='data')
    entries = list(dest.iterdir())
    if len(entries) != 1 or not entries[0].is_dir() or entries[0].is_symlink():
        raise ValueError(f'expected single top-level directory in archive, found {entries}')
    return entries[0]


def verify_checksums(root: Path, required_paths: set[str] | None = None) -> None:
    sums_path = root / 'SHA256SUMS'
    if not sums_path.is_file():
        raise ValueError('SHA256SUMS missing from extracted archive')
    lines = [line.strip() for line in sums_path.read_text(encoding='utf-8').splitlines() if line.strip()]
    if not lines:
        raise ValueError('SHA256SUMS is empty')
    seen: set[str] = set()
    for line in lines:
        digest, rel = line.split(None, 1)
        rel = rel.lstrip('*')
        rel_path = Path(rel)
        if rel_path.is_absolute() or '..' in rel_path.parts or not rel_path.parts:
            raise ValueError(f'unsafe SHA256SUMS path: {rel!r}')
        target = root / rel_path
        if not target.is_file():
            raise ValueError(f'SHA256SUMS entry missing: {rel}')
        actual = sha256_file(target)
        if actual != digest:
            raise ValueError(f'SHA256 mismatch for {rel}: expected {digest}, got {actual}')
        seen.add(rel_path.as_posix())
    if required_paths is not None:
        missing = sorted(required_paths - seen)
        if missing:
            raise ValueError(f'SHA256SUMS missing required entries: {missing}')


def _check_ldd_allowed(name: str, ldd_stdout: str, pkg_root: Path, *, allow_nonportable_rpath: bool) -> None:
    if 'not found' in ldd_stdout:
        raise ValueError(f'extracted binary {name} has unresolved libraries:\n{ldd_stdout}')
    if allow_nonportable_rpath:
        return
    resolved_root = pkg_root.resolve()
    for line in ldd_stdout.splitlines():
        if '=>' in line:
            rhs = line.split('=>', 1)[1].strip()
            if not rhs or rhs.startswith('('):
                continue
            lib_path = rhs.split()[0]
        else:
            token = line.strip().split()[0] if line.strip() else ''
            if not token.startswith('/'):
                continue
            lib_path = token
        if is_allowed_system_lib_path(lib_path):
            continue
        try:
            Path(lib_path).resolve(strict=False).relative_to(resolved_root)
            continue
        except ValueError:
            raise ValueError(f'extracted binary {name} resolves library outside allowed roots ({lib_path}):\n{ldd_stdout}')


def check_rpaths(
    root: Path,
    binaries: dict,
    env: dict[str, str],
    *,
    allow_nonportable_rpath: bool = False,
) -> None:
    bin_dir = root / 'bin'
    if not bin_dir.is_dir():
        raise ValueError('bin/ directory missing from extracted archive')
    actual_bins = sorted(p.name for p in bin_dir.iterdir() if p.is_file() or p.is_symlink())
    expected_bins = sorted(binaries)
    if actual_bins != expected_bins:
        raise ValueError(f'bin/ contents {actual_bins} do not match MANIFEST.json binaries {expected_bins}')
    missing_mandatory = sorted(set(MANDATORY_BINARIES) - set(actual_bins))
    if missing_mandatory:
        raise ValueError(f'missing mandatory binaries in archive: {missing_mandatory}')
    for name in expected_bins:
        path = bin_dir / name
        if not path.is_file() or path.is_symlink():
            raise ValueError(f'manifest binary missing or symlink in archive: {name}')
        verify_elf_x86_64(path)
        proc = subprocess.run(['readelf', '-d', str(path)], cwd=root, env=env, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            raise ValueError(f'readelf -d failed on {path}: {proc.stderr.strip()}')
        tags = parse_dynamic_tags(proc.stdout)
        bad = find_forbidden_paths(tags, bin_path=path, pkg_root=root)
        if bad and not allow_nonportable_rpath:
            raise ValueError(f'extracted binary {name} leaks nonportable paths: {bad}')
        ldd = subprocess.run(['ldd', str(path)], cwd=root, env=env, capture_output=True, text=True, check=False)
        if ldd.returncode != 0:
            raise ValueError(f'ldd failed on {path}: {ldd.stderr.strip()}')
        _check_ldd_allowed(name, ldd.stdout, root, allow_nonportable_rpath=allow_nonportable_rpath)


def check_cli_and_fixtures(cli: Path, cwd: Path, env: dict[str, str], manifest: dict) -> str:
    ver = subprocess.run([str(cli), '--version'], cwd=cwd, env=env, capture_output=True, text=True, check=False)
    if ver.returncode != 0:
        raise ValueError(f'--version failed ({ver.returncode}): {ver.stderr}')
    ver_line = ver.stdout.strip()
    fmt = manifest.get('format_versions', {})
    want_tokens = [
        f"IRPB v{fmt['irpb']['version']}",
        f"schema V{fmt['schema']['index_version']}",
        f"qidx v{fmt['qidx']['version']}",
    ]
    for tok in want_tokens:
        if tok not in ver_line:
            raise ValueError(f'--version missing {tok!r}: {ver_line!r}')

    for argv in ([str(cli), '--help'], [str(cli), 'inspect', '--help']):
        proc = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True, check=False)
        if proc.returncode != 0 or not proc.stdout.strip():
            raise ValueError(f'{argv} failed ({proc.returncode}): {proc.stderr}')

    for arch in ('x86', 'arm'):
        proc = subprocess.run(
            [str(cli), 'inspect', '--fixture', arch, '--format', 'pseudo'],
            cwd=cwd, env=env, capture_output=True, text=True, check=False,
        )
        if proc.returncode != 0 or not proc.stdout.strip():
            raise ValueError(f'inspect --fixture {arch} failed ({proc.returncode}): {proc.stderr}')

    return ver_line


BARE_MCP_TOOLS = frozenset({
    'find_symbols', 'query_index', 'disasm', 'read_image', 'inspect',
    'explain_why', 'slice', 'eval', 'compare', 'check',
})
FULL_MCP_TOOLS = BARE_MCP_TOOLS | frozenset({'annotate', 'patch'})
MCP_TOOLS_LIST_MAX_BYTES = 16_000


def _mcp_exchange(
    argv: list[str],
    requests: list[dict],
    cwd: Path,
    env: dict[str, str],
    *,
    expect_ids: list[int],
) -> list[dict]:
    payload = ''.join(json.dumps(r) + '\n' for r in requests)
    proc = subprocess.run(
        argv,
        input=payload,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    if proc.returncode != 0:
        raise ValueError(f'{argv} exited {proc.returncode}: {proc.stderr}')
    lines = proc.stdout.splitlines()
    if len(lines) != len(expect_ids) or any(not line for line in lines):
        raise ValueError(
            f'expected {len(expect_ids)} non-empty JSON-RPC replies on stdout, got {len(lines)}: {proc.stdout!r}'
        )
    replies = []
    for line in lines:
        obj = json.loads(line)
        if obj.get('jsonrpc') != '2.0' or 'error' in obj or 'result' not in obj:
            raise ValueError(f'invalid or error MCP response: {obj}')
        replies.append(obj)
    got_ids = [r.get('id') for r in replies]
    if got_ids != expect_ids:
        raise ValueError(f'unexpected MCP reply IDs: {got_ids} (expected {expect_ids})')
    return replies


def _validate_mcp_init(init_res: object) -> None:
    server_info = init_res.get('serverInfo') if isinstance(init_res, dict) else None
    capabilities = init_res.get('capabilities') if isinstance(init_res, dict) else None
    if (
        not isinstance(init_res, dict)
        or init_res.get('protocolVersion') != '2025-11-25'
        or not isinstance(capabilities, dict)
        or not isinstance(capabilities.get('tools'), dict)
        or not isinstance(server_info, dict)
        or not isinstance(server_info.get('name'), str)
        or not server_info['name'].strip()
        or not isinstance(server_info.get('version'), str)
        or not server_info['version'].strip()
    ):
        raise ValueError(f'invalid MCP initialize result: {init_res!r}')


def _check_tools_list(result: dict, expected: frozenset[str], label: str) -> int:
    tools = [t['name'] for t in result['tools']]
    if len(tools) != len(expected) or set(tools) != expected:
        raise ValueError(
            f'unexpected {label} MCP tools/list ({len(tools)}): {sorted(tools)} (expected {sorted(expected)})'
        )
    compact_bytes = len(json.dumps(result, separators=(',', ':')).encode('utf-8'))
    if compact_bytes > MCP_TOOLS_LIST_MAX_BYTES:
        raise ValueError(
            f'{label} MCP tools/list compact JSON is {compact_bytes} B (> {MCP_TOOLS_LIST_MAX_BYTES} B limit)'
        )
    return compact_bytes


def check_mcp_stdio(
    cli: Path,
    cwd: Path,
    env: dict[str, str],
    *,
    elf: Path | None = None,
    work_dir: Path | None = None,
) -> dict:
    left_ir = (
        'fn @smoke_add(%a: bv64, %b: bv64) -> bv64 {\n'
        'entry:\n'
        '  %s: bv64 = add %a, %b\n'
        '  %z: bv64 = add %s, 0:bv64\n'
        '  ret %z\n'
        '}\n'
    )
    right_ir = (
        'fn @smoke_add(%a: bv64, %b: bv64) -> bv64 {\n'
        'entry:\n'
        '  %s: bv64 = add %b, %a\n'
        '  ret %s\n'
        '}\n'
    )
    init_req = {
        'jsonrpc': '2.0', 'id': 1, 'method': 'initialize',
        'params': {
            'protocolVersion': '2025-11-25',
            'capabilities': {},
            'clientInfo': {'name': 'release-smoke', 'version': '0.1'},
        },
    }
    bare_requests = [
        init_req,
        {'jsonrpc': '2.0', 'method': 'notifications/initialized'},
        {'jsonrpc': '2.0', 'id': 2, 'method': 'tools/list', 'params': {}},
        {'jsonrpc': '2.0', 'id': 3, 'method': 'tools/call', 'params': {
            'name': 'compare',
            'arguments': {'left_ir': left_ir, 'right_ir': right_ir, 'format': 'json'},
        }},
    ]
    replies = _mcp_exchange([str(cli), 'mcp'], bare_requests, cwd, env, expect_ids=[1, 2, 3])
    _validate_mcp_init(replies[0]['result'])
    bare_tools_bytes = _check_tools_list(replies[1]['result'], BARE_MCP_TOOLS, 'bare')
    call_res = replies[2]['result']
    if call_res.get('isError'):
        raise ValueError(f'inline compare MCP call returned isError: {call_res}')
    content = call_res['content'][0]['text']
    parsed = json.loads(content)
    if parsed.get('truncated'):
        raise ValueError(f'inline compare MCP output unexpectedly truncated: {parsed}')
    cmp_doc = json.loads(parsed.get('output', ''))
    if cmp_doc.get('verdict') != 'Equivalent':
        raise ValueError(f'unexpected inline compare MCP output: {cmp_doc}')

    rej = subprocess.run(
        [str(cli), 'mcp', '--allow-live-runtime'],
        input='',
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    rej_lines = rej.stderr.splitlines()
    if (
        rej.returncode != 1
        or rej.stdout != ''
        or not rej_lines
        or rej_lines[0] != 'custom-ir mcp: unknown option --allow-live-runtime'
    ):
        raise ValueError(
            f'custom-ir mcp --allow-live-runtime did not fail with expected diagnostic '
            f'(rc={rej.returncode}, stdout={rej.stdout!r}): {rej.stderr!r}'
        )

    rom_rej = subprocess.run(
        [str(cli), 'mcp', '--rom', str(cwd / 'missing.gba')],
        input='',
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    if (
        rom_rej.returncode != 1
        or rom_rej.stdout != ''
        or rom_rej.stderr.strip() != 'custom-ir mcp: use --n64 PATH to select an N64 ROM'
    ):
        raise ValueError(
            f'custom-ir mcp --rom did not fail with expected diagnostic '
            f'(rc={rom_rej.returncode}, stdout={rom_rej.stdout!r}): {rom_rej.stderr!r}'
        )

    summary: dict = {
        'bare_tools_count': len(BARE_MCP_TOOLS),
        'bare_tools_bytes': bare_tools_bytes,
        'compare_inline': 'Equivalent',
        'allow_live_runtime_rejected': True,
        'rom_flag_rejected': True,
    }
    if elf is not None and work_dir is not None:
        idx_path = work_dir / 'mcp_smoke.index.gz'
        ov_path = work_dir / 'mcp_smoke.overlay.json'
        idx_proc = subprocess.run(
            [str(cli), 'elf', str(elf), '--index-all', '--index-out', str(idx_path)],
            cwd=cwd, env=env, capture_output=True, text=True, timeout=30, check=False,
        )
        if idx_proc.returncode != 0:
            raise ValueError(f'building smoke MCP index failed ({idx_proc.returncode}): {idx_proc.stderr or idx_proc.stdout}')
        ov_proc = subprocess.run(
            [str(cli), 'overlay', 'init', '--elf', str(elf), '--output', str(ov_path)],
            cwd=cwd, env=env, capture_output=True, text=True, timeout=30, check=False,
        )
        if ov_proc.returncode != 0:
            raise ValueError(f'initializing smoke MCP overlay failed ({ov_proc.returncode}): {ov_proc.stderr or ov_proc.stdout}')
        full_requests = [
            init_req,
            {'jsonrpc': '2.0', 'method': 'notifications/initialized'},
            {'jsonrpc': '2.0', 'id': 2, 'method': 'tools/list', 'params': {}},
            {'jsonrpc': '2.0', 'id': 3, 'method': 'tools/call', 'params': {
                'name': 'find_symbols',
                'arguments': {'pattern': 'smoke_fn', 'json': True},
            }},
        ]
        full_replies = _mcp_exchange(
            [
                str(cli), 'mcp',
                '--index', str(idx_path),
                '--elf', str(elf),
                '--overlay', str(ov_path),
                '--writable-overlay',
            ],
            full_requests, cwd, env, expect_ids=[1, 2, 3],
        )
        _validate_mcp_init(full_replies[0]['result'])
        full_tools_bytes = _check_tools_list(full_replies[1]['result'], FULL_MCP_TOOLS, 'full')
        find_res = full_replies[2]['result']
        if find_res.get('isError'):
            raise ValueError(f'bound find_symbols MCP call returned isError: {find_res}')
        find_payload = json.loads(find_res['content'][0]['text'])
        if find_payload.get('truncated'):
            raise ValueError(f'bound find_symbols MCP output unexpectedly truncated: {find_payload}')
        find_doc = json.loads(find_payload.get('output', ''))
        find_fns = find_doc.get('functions') if isinstance(find_doc, dict) else None
        if (
            not isinstance(find_doc, dict)
            or find_doc.get('pattern') != 'smoke_fn'
            or find_doc.get('rtti_truncated') is not False
            or not isinstance(find_fns, list)
            or not any(
                isinstance(row, dict)
                and row.get('name') == 'smoke_fn'
                and row.get('indexed') is True
                and isinstance((entry := row.get('entry')), list)
                and len(entry) == 2
                and type(entry[0]) is int
                and type(entry[1]) is int
                and entry[0] == 0
                and entry[1] >= 0
                and row.get('id') == f'{entry[1]:#x}/ctx{entry[0]}'
                for row in find_fns
            )
        ):
            raise ValueError(f'unexpected bound find_symbols MCP output (no smoke_fn match row): {find_doc}')
        summary['full_tools_count'] = len(FULL_MCP_TOOLS)
        summary['full_tools_bytes'] = full_tools_bytes
        summary['bound_find_symbols_ok'] = True
    return summary


def build_smoke_elf(work_dir: Path, env: dict[str, str]) -> Path:
    src = work_dir / 'smoke.c'
    elf = work_dir / 'smoke.elf'
    src.write_text(
        '__attribute__((noinline)) long smoke_fn(long x) { return x * 3 + 7; }\n'
        'int main(void) { return smoke_fn(5) == 22 ? 0 : 1; }\n',
        encoding='utf-8',
    )
    cc = subprocess.run(
        ['cc', '-O2', '-no-pie', '-fno-asynchronous-unwind-tables', str(src), '-o', str(elf)],
        cwd=work_dir, env=env, capture_output=True, text=True, check=False,
    )
    if cc.returncode != 0:
        raise ValueError(f'cc failed building smoke ELF (required for live adapter smoke): {cc.stderr}')
    return elf


def build_proof_smoke_elf(work_dir: Path, env: dict[str, str]) -> Path:
    src = work_dir / 'proof_smoke.s'
    elf = work_dir / 'proof_smoke.elf'
    src.write_text(
        '.text\n'
        '.globl scalar_add8\n'
        '.type scalar_add8, @function\n'
        'scalar_add8:\n'
        '  xorl %ecx, %ecx\n'
        '.Lloop:\n'
        '  movl (%rdi, %rcx, 4), %eax\n'
        '  addl (%rsi, %rcx, 4), %eax\n'
        '  movl %eax, (%rdx, %rcx, 4)\n'
        '  addl $1, %ecx\n'
        '  cmpl $8, %ecx\n'
        '  jne .Lloop\n'
        '  xorl %eax, %eax\n'
        '  ret\n'
        '.size scalar_add8, .-scalar_add8\n'
        '.globl avx2_add8\n'
        '.type avx2_add8, @function\n'
        'avx2_add8:\n'
        '  vmovdqu (%rdi), %ymm0\n'
        '  vpaddd (%rsi), %ymm0, %ymm0\n'
        '  vmovdqu %ymm0, (%rdx)\n'
        '  vzeroupper\n'
        '  xorl %eax, %eax\n'
        '  ret\n'
        '.size avx2_add8, .-avx2_add8\n'
        '.globl avx2_add8_buggy\n'
        '.type avx2_add8_buggy, @function\n'
        'avx2_add8_buggy:\n'
        '  vmovdqu (%rdi), %ymm0\n'
        '  vpaddd (%rsi), %ymm0, %ymm0\n'
        '  vmovdqu %ymm0, (%rdx)\n'
        '  xorb $1, 31(%rdx)\n'
        '  vzeroupper\n'
        '  xorl %eax, %eax\n'
        '  ret\n'
        '.size avx2_add8_buggy, .-avx2_add8_buggy\n'
        '.globl int_mix\n'
        '.type int_mix, @function\n'
        'int_mix:\n'
        '  leal (%rdi, %rsi, 2), %eax\n'
        '  leal 7(%rax, %rdi, 4), %eax\n'
        '  ret\n'
        '.size int_mix, .-int_mix\n',
        encoding='utf-8',
    )
    cc = subprocess.run(
        ['cc', '-nostdlib', '-no-pie', '-e', 'int_mix', str(src), '-o', str(elf)],
        cwd=work_dir, env=env, capture_output=True, text=True, check=False,
    )
    if cc.returncode != 0:
        raise ValueError(f'cc failed building proof smoke ELF: {cc.stderr}')
    return elf


def check_proof_workflows(
    cli: Path,
    elf: Path,
    cwd: Path,
    work_dir: Path,
    env: dict[str, str],
    *,
    lean_bin: str | None = None,
) -> dict:
    ram_args = [
        '--ram', '0x100000:32', '--ram', '0x200000:32', '--ram', '0x300000:32',
        '--init-reg', 'rdi:0x100000', '--init-reg', 'rsi:0x200000', '--init-reg', 'rdx:0x300000',
        '--init-reg', 'mxcsr:0x1f80', '--assume-default-mxcsr', '--observe', 'ram',
        '--format', 'json',
    ]
    pos = subprocess.run(
        [str(cli), 'compare', '--left-elf', str(elf), '--left-symbol', 'scalar_add8',
         '--right-elf', str(elf), '--right-symbol', 'avx2_add8', *ram_args],
        cwd=cwd, env=env, capture_output=True, text=True, timeout=30, check=False,
    )
    if pos.returncode != 0:
        raise ValueError(f'compare --ram positive failed ({pos.returncode}): {pos.stderr or pos.stdout}')
    pos_doc = json.loads(pos.stdout)
    if pos_doc.get('verdict') != 'Equivalent' or not pos_doc.get('contract', {}).get('premises'):
        raise ValueError(f'unexpected compare --ram positive output: {pos_doc}')

    neg = subprocess.run(
        [str(cli), 'compare', '--left-elf', str(elf), '--left-symbol', 'scalar_add8',
         '--right-elf', str(elf), '--right-symbol', 'avx2_add8_buggy', *ram_args],
        cwd=cwd, env=env, capture_output=True, text=True, timeout=30, check=False,
    )
    if neg.returncode != 1:
        raise ValueError(f'compare --ram negative expected exit 1, got {neg.returncode}: {neg.stderr or neg.stdout}')
    neg_doc = json.loads(neg.stdout)
    if neg_doc.get('verdict') != 'Divergent' or neg_doc.get('failure_kind') != 'ReplayedCounterexample':
        raise ValueError(f'unexpected compare --ram negative output: {neg_doc}')

    lean_out = work_dir / 'int_mix.lean'
    exp = subprocess.run(
        [str(cli), 'export-lean', '--elf', str(elf), '--symbol', 'int_mix',
         '--name', 'intMix', '--with-semantics', '--out', str(lean_out)],
        cwd=cwd, env=env, capture_output=True, text=True, timeout=30, check=False,
    )
    if exp.returncode != 0 or not lean_out.is_file():
        raise ValueError(f'export-lean failed ({exp.returncode}): {exp.stderr or exp.stdout}')
    cli_lean = lean_out.read_text(encoding='utf-8')
    if 'def intMix : Function' not in cli_lean or 'def runFunction' not in cli_lean:
        raise ValueError('export-lean --with-semantics output missing intMix or runFunction')

    lean_status = 'export_only'
    if lean_bin:
        theorem = (
            '\nopen CustomIR in\n'
            'theorem intMix_exec_some :\n'
            '    ((runFunction intMix\n'
            '      (fun _ _ w => Word.ofNat w 0)\n'
            '      8 []\n'
            '      [(0, Word.ofNat 64 0), (4, Word.ofNat 64 0x70000008),\n'
            '       (6, Word.ofNat 64 3), (7, Word.ofNat 64 10), (16, Word.ofNat 64 0)]\n'
            '      [(0x70000008, [0x00, 0x90, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00])]).map\n'
            '      (fun f => (f.exit, f.regs.lookup 0, f.regs.lookup 4, f.traps)))\n'
            '    = some (.indirectJump 0 0x409000, some (Word.ofNat 64 63), some (Word.ofNat 64 0x70000010), []) := by\n'
            '  decide\n'
        )
        ok_path = work_dir / 'int_mix_ok.lean'
        bad_path = work_dir / 'int_mix_bad.lean'
        # Keep `custom-ir` under the scrubbed env; pass ELAN_HOME only to optional Lean kernel verification.
        lean_env = dict(env)
        elan_home = os.environ.get('ELAN_HOME')
        if not elan_home:
            default_elan = Path.home() / '.elan'
            if default_elan.is_dir():
                elan_home = str(default_elan)
        if elan_home:
            lean_env['ELAN_HOME'] = elan_home
        ok_path.write_text(cli_lean + theorem, encoding='utf-8')
        ok_res = subprocess.run([lean_bin, str(ok_path)], cwd=cwd, env=lean_env, capture_output=True, text=True, timeout=120, check=False)
        if ok_res.returncode != 0:
            raise ValueError(f'Lean kernel check failed ({ok_res.returncode}): {ok_res.stdout or ok_res.stderr}')
        bad_path.write_text(cli_lean + theorem.replace('Word.ofNat 64 63', 'Word.ofNat 64 64'), encoding='utf-8')
        bad_res = subprocess.run([lean_bin, str(bad_path)], cwd=cwd, env=lean_env, capture_output=True, text=True, timeout=120, check=False)
        if bad_res.returncode == 0:
            raise ValueError('Lean negative-control theorem unexpectedly type-checked')
        lean_status = 'kernel_verified'

    return {
        'compare_ram_positive': 'Equivalent',
        'compare_ram_negative': 'Divergent_exit_1_replayed',
        'export_lean': lean_status,
    }


def check_linux_adapter(cli: Path, elf: Path, cwd: Path, env: dict[str, str]) -> dict:
    proc = subprocess.run(
        [str(cli), 'runtime', 'diff-exec', '--elf', str(elf), '--symbol', 'smoke_fn', '--format', 'json'],
        cwd=cwd, env=env, capture_output=True, text=True, timeout=30, check=False,
    )
    if proc.returncode != 0:
        raise ValueError(f'ir-linux-adapter diff-exec failed ({proc.returncode}): {proc.stderr or proc.stdout}')
    report = json.loads(proc.stdout)
    status = report.get('status')
    if status != 'ExactMatch':
        raise ValueError(f'unexpected linux diff-exec report: {json.dumps(report)[:400]}')
    return {'status': status, 'ir_steps': report.get('ir_steps'), 'mem_bytes_checked': report.get('mem_bytes_checked')}


def _rsp_packet(payload: bytes) -> bytes:
    ck = sum(payload) & 0xff
    return b'$' + payload + b'#' + f'{ck:02x}'.encode('ascii')


def _send_rsp_reply(conn: socket.socket, payload: bytes, *, require_ack: bool = True) -> None:
    conn.sendall(_rsp_packet(payload))
    if not require_ack:
        return
    ack = conn.recv(1)
    if ack != b'+':
        raise ValueError(f'expected GDB client ACK +, got {ack!r} for reply {payload!r}')


def _read_rsp_packet(conn: socket.socket) -> str | None:
    buf = bytearray()
    while True:
        ch = conn.recv(1)
        if not ch:
            return None
        if ch == b'$':
            break
    while True:
        ch = conn.recv(1)
        if not ch:
            return None
        if ch == b'#':
            ck_bytes = bytearray()
            while len(ck_bytes) < 2:
                more = conn.recv(2 - len(ck_bytes))
                if not more:
                    return None
                ck_bytes.extend(more)
            got_ck = int(ck_bytes.decode('ascii'), 16)
            want_ck = sum(buf) & 0xff
            if got_ck != want_ck:
                conn.sendall(b'-')
                return None
            conn.sendall(b'+')
            return buf.decode('ascii', errors='replace')
        buf.extend(ch)


def _find_elf_exec_span(elf: Path) -> tuple[int, int, int, bytes]:
    data = elf.read_bytes()
    e_phoff = struct.unpack_from('<Q', data, 32)[0]
    e_phentsize, e_phnum = struct.unpack_from('<HH', data, 54)
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, _p_paddr, p_filesz = struct.unpack_from('<IIQQQQ', data, off)
        if p_type == 1 and (p_flags & 1) and p_filesz > 0:
            return p_offset, p_vaddr, p_filesz, data[p_offset:p_offset + p_filesz]
    raise ValueError(f'no PT_LOAD PF_X segment found in {elf}')


def _read_smoke_fn_addr(elf: Path, env: dict[str, str]) -> int:
    proc = subprocess.run(['nm', str(elf)], env=env, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise ValueError(f'nm failed on {elf}: {proc.stderr}')
    for line in proc.stdout.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2] == 'smoke_fn':
            return int(parts[0], 16)
    raise ValueError('smoke_fn symbol not found in smoke ELF')


def check_gdb_adapter(cli: Path, elf: Path, cwd: Path, env: dict[str, str]) -> dict:
    _p_off, p_vaddr, p_filesz, seg_bytes = _find_elf_exec_span(elf)
    entry_va = _read_smoke_fn_addr(elf, env)
    # x86-64 legacy GDB 'g' packet layout: rax, rbx, rcx, rdx, rsi, rdi, rbp, rsp, r8..r15, rip, eflags, 6x32-bit segs.
    ret_addr = entry_va + 0x100
    regs = [0] * 16
    regs[5] = 5               # rdi
    regs[7] = 0x7fffffffe000  # rsp
    eflags = 0x202
    stack_mem = struct.pack('<Q', ret_addr) + b'\x00' * 56
    stack_base = 0x7fffffffe000
    bps: set[int] = set()
    cur_rip = entry_va

    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.bind(('127.0.0.1', 0))
    srv.listen(1)
    port = srv.getsockname()[1]
    srv.settimeout(10.0)
    errors: list[str] = []
    detached = False

    def serve() -> None:
        nonlocal cur_rip, detached
        try:
            conn, _ = srv.accept()
            with conn:
                conn.settimeout(5.0)
                while True:
                    pkt = _read_rsp_packet(conn)
                    if pkt is None:
                        break
                    if pkt.startswith('qSupported'):
                        _send_rsp_reply(conn, b'PacketSize=4000;swbreak+;hwbreak+')
                    elif pkt == '?':
                        _send_rsp_reply(conn, b'T05thread:1;')
                    elif pkt == 'vCont?':
                        _send_rsp_reply(conn, b'vCont;c')
                    elif pkt.startswith('Hg') or pkt.startswith('Hc'):
                        _send_rsp_reply(conn, b'OK')
                    elif pkt == 'qfThreadInfo':
                        _send_rsp_reply(conn, b'm1')
                    elif pkt == 'qsThreadInfo':
                        _send_rsp_reply(conn, b'l')
                    elif pkt == 'g':
                        cur_regs = list(regs)
                        cur_bytes = (
                            b''.join(struct.pack('<Q', r) for r in cur_regs)
                            + struct.pack('<Q', cur_rip)
                            + struct.pack('<I', eflags)
                            + b'\x00' * (6 * 4)
                        )
                        _send_rsp_reply(conn, cur_bytes.hex().encode('ascii'))
                    elif pkt.startswith('Z0,'):
                        addr_s = pkt[3:].split(',', 1)[0]
                        bps.add(int(addr_s, 16))
                        _send_rsp_reply(conn, b'OK')
                    elif pkt.startswith('z0,'):
                        addr_s = pkt[3:].split(',', 1)[0]
                        bps.discard(int(addr_s, 16))
                        _send_rsp_reply(conn, b'OK')
                    elif pkt == 'c' or pkt.startswith('vCont;c'):
                        if ret_addr in bps:
                            cur_rip = ret_addr
                            regs[0] = 22  # smoke_fn(5) = 22
                            regs[7] = stack_base + 8
                        _send_rsp_reply(conn, b'T05swbreak:;thread:1;')
                    elif pkt.startswith('m'):
                        addr_s, len_s = pkt[1:].split(',')
                        addr = int(addr_s, 16)
                        length = int(len_s, 16)
                        if p_vaddr <= addr and addr + length <= p_vaddr + p_filesz:
                            start = addr - p_vaddr
                            _send_rsp_reply(conn, seg_bytes[start:start + length].hex().encode('ascii'))
                        elif stack_base <= addr and addr + length <= stack_base + len(stack_mem):
                            start = addr - stack_base
                            _send_rsp_reply(conn, stack_mem[start:start + length].hex().encode('ascii'))
                        else:
                            _send_rsp_reply(conn, b'E01')
                    elif pkt in ('D', 'k'):
                        _send_rsp_reply(conn, b'OK', require_ack=(pkt == 'D'))
                        if pkt == 'D':
                            detached = True
                        break
                    elif pkt.startswith('qOffsets'):
                        _send_rsp_reply(conn, b'Text=0;Data=0;Bss=0')
                    else:
                        _send_rsp_reply(conn, b'')
        except (OSError, ValueError) as exc:
            errors.append(str(exc))
        finally:
            srv.close()

    t = threading.Thread(target=serve, daemon=True)
    t.start()
    try:
        proc = subprocess.run(
            [
                str(cli), 'runtime', 'diff-exec',
                '--gdb', f'127.0.0.1:{port}',
                '--elf', str(elf),
                '--entry', f'{entry_va:#x}',
                '--timeout-ms', '5000',
                '--on-close', 'detach',
                '--allow-unverified',
                '--format', 'json',
            ],
            cwd=cwd, env=env, capture_output=True, text=True, timeout=15, check=False,
        )
    finally:
        t.join(timeout=5.0)
    if proc.returncode != 0 or errors or not detached:
        raise ValueError(
            f'ir-gdb-adapter mock RSP smoke failed (rc={proc.returncode}, detached={detached}, srv={errors}): '
            f'{proc.stderr or proc.stdout}'
        )
    report = json.loads(proc.stdout)
    if report.get('mode') != 'return_boundary_only' or report.get('status') != 'Returned':
        raise ValueError(f'unexpected gdb diff-exec report: {json.dumps(report)[:400]}')
    return {'status': report['status'], 'mode': report['mode'], 'entry': hex(entry_va)}


def check_mgba_adapter(
    root: Path,
    cwd: Path,
    env: dict[str, str],
    manifest: dict,
    *,
    expect_live: bool,
    allow_nonportable_rpath: bool = False,
) -> dict:
    status = manifest.get('adapters', {}).get('ir-mgba-adapter', 'absent')
    binary = root / 'bin' / 'ir-mgba-adapter'
    has_bin = binary.is_file()
    if has_bin and status == 'absent':
        raise ValueError('bin/ir-mgba-adapter is present but manifest reports absent')
    if expect_live and status not in ('live', 'live_nonportable'):
        raise ValueError(f'expected live ir-mgba-adapter, manifest reports {status!r}')
    if status == 'absent':
        return {'status': 'absent'}
    if not has_bin:
        raise ValueError(f'manifest reports ir-mgba-adapter={status!r}, but binary is missing')
    if status == 'stub':
        with tempfile.TemporaryDirectory(prefix='mgba-stub-rom-') as td:
            fake_rom = Path(td) / 'stub.gba'
            fake_rom.write_bytes(b'\x00' * 192)
            proc = subprocess.run(
                [str(binary), '--rom', str(fake_rom)],
                stdin=subprocess.DEVNULL, cwd=cwd, env=env, capture_output=True, text=True, timeout=10, check=False,
            )
        combined = proc.stderr + proc.stdout
        if proc.returncode == 0 or 'ir-mgba-adapter was built without libmgba (set MGBA_BUILD_DIR)' not in combined:
            raise ValueError(
                f'stub ir-mgba-adapter did not emit expected unavailable diagnostic (rc={proc.returncode}): {combined!r}'
            )
        rd = subprocess.run(['readelf', '-d', str(binary)], cwd=cwd, env=env, capture_output=True, text=True, check=True)
        if 'libmgba' in rd.stdout:
            raise ValueError('manifest labels ir-mgba-adapter as stub, but binary links libmgba')
        return {'status': 'stub_honest'}
    if status == 'live_nonportable' and not allow_nonportable_rpath:
        raise ValueError('ir-mgba-adapter links libmgba with nonportable workstation RPATH')
    # Verify libmgba resolves via ldd and the executable starts cleanly (--help).
    ldd = subprocess.run(['ldd', str(binary)], cwd=cwd, env=env, capture_output=True, text=True, check=True)
    if 'libmgba' not in ldd.stdout:
        raise ValueError(f'manifest labels ir-mgba-adapter as {status}, but ldd shows no libmgba:\n{ldd.stdout}')
    _check_ldd_allowed('ir-mgba-adapter', ldd.stdout, root, allow_nonportable_rpath=allow_nonportable_rpath)
    help_proc = subprocess.run([str(binary), '--help'], cwd=cwd, env=env, capture_output=True, text=True, check=False)
    if help_proc.returncode not in (0, 2) or 'usage:' not in (help_proc.stderr + help_proc.stdout).lower():
        raise ValueError(f'live ir-mgba-adapter failed startup --help check ({help_proc.returncode}): {help_proc.stderr}')
    if status == 'live_nonportable':
        return {'status': 'live_nonportable_linkage_only'}
    return {'status': 'live_linkage_only'}


def smoke(
    archive: Path,
    *,
    expect_live_mgba: bool = False,
    allow_nonportable_rpath: bool = False,
    lean_bin: str | None = None,
) -> dict:
    archive = archive.resolve()
    with tempfile.TemporaryDirectory(prefix='custom-ir-smoke-') as td:
        base = Path(td)
        extract_dir = base / 'extract'
        empty_cwd = base / 'cwd'
        home_dir = base / 'home'
        build_dir = base / 'fixture'
        for d in (extract_dir, empty_cwd, home_dir, build_dir):
            d.mkdir(parents=True)
        env = scrubbed_env(home_dir)
        root = extract_archive(archive, extract_dir)
        verify_checksums(root)
        manifest = json.loads((root / 'MANIFEST.json').read_text(encoding='utf-8'))
        manifest_bins = manifest.get('binaries')
        if not isinstance(manifest_bins, dict):
            raise ValueError('MANIFEST.json missing binaries mapping')
        actual_bins = {p.name for p in (root / 'bin').iterdir()} if (root / 'bin').is_dir() else set()
        expected_bins = set(MANDATORY_BINARIES) | (actual_bins & {'ir-mgba-adapter'}) | (set(manifest_bins) & {'ir-mgba-adapter'})
        if set(manifest_bins) != expected_bins or actual_bins != expected_bins:
            raise ValueError(f'archive bin mismatch: manifest={sorted(manifest_bins)}, actual={sorted(actual_bins)}, expected={sorted(expected_bins)}')
        required = {'MANIFEST.json', *(f'bin/{name}' for name in expected_bins)}
        lic_name = manifest.get('license')
        if lic_name is not None:
            if not isinstance(lic_name, str) or not lic_name or '/' in lic_name or '\\' in lic_name or lic_name in ('.', '..'):
                raise ValueError(f'invalid manifest license filename: {lic_name!r}')
            if not (root / lic_name).is_file():
                raise ValueError(f'manifest advertises license {lic_name!r}, but file is missing')
            required.add(lic_name)
        verify_checksums(root, required_paths=required)
        for name, meta in manifest_bins.items():
            bin_path = root / 'bin' / name
            if not isinstance(meta, dict):
                raise ValueError(f'MANIFEST.json binaries[{name!r}] must be an object')
            actual_size = bin_path.stat().st_size
            actual_sha = sha256_file(bin_path)
            if meta.get('size_bytes') != actual_size or meta.get('sha256') != actual_sha:
                raise ValueError(
                    f'MANIFEST.json metadata mismatch for {name}: '
                    f'manifest=({meta.get("size_bytes")}, {meta.get("sha256")}), '
                    f'actual=({actual_size}, {actual_sha})'
                )
        check_rpaths(root, manifest_bins, env, allow_nonportable_rpath=allow_nonportable_rpath)

        cli = root / 'bin' / 'custom-ir'
        ver_line = check_cli_and_fixtures(cli, empty_cwd, env, manifest)
        elf = build_smoke_elf(build_dir, env)
        mcp_res = check_mcp_stdio(cli, empty_cwd, env, elf=elf, work_dir=build_dir)
        proof_elf = build_proof_smoke_elf(build_dir, env)
        proof_res = check_proof_workflows(cli, proof_elf, empty_cwd, build_dir, env, lean_bin=lean_bin)
        linux_res = check_linux_adapter(cli, elf, empty_cwd, env)
        gdb_res = check_gdb_adapter(cli, elf, empty_cwd, env)
        mgba_res = check_mgba_adapter(
            root, empty_cwd, env, manifest,
            expect_live=expect_live_mgba,
            allow_nonportable_rpath=allow_nonportable_rpath,
        )
        return {
            'status': 'passed',
            'archive': str(archive),
            'version': ver_line,
            'mcp': mcp_res,
            'proof_workflows': proof_res,
            'ir-linux-adapter': linux_res,
            'ir-gdb-adapter': gdb_res,
            'ir-mgba-adapter': mgba_res,
        }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--expect-live-mgba', action='store_true')
    parser.add_argument('--allow-nonportable-rpath', action='store_true')
    parser.add_argument('--lean-bin', default=None, help='optional path to lean binary for kernel-checking export-lean output')
    args = parser.parse_args()
    lean_bin = args.lean_bin or shutil.which('lean')
    try:
        result = smoke(
            args.archive,
            expect_live_mgba=args.expect_live_mgba,
            allow_nonportable_rpath=args.allow_nonportable_rpath,
            lean_bin=lean_bin,
        )
        print(json.dumps(result, indent=2, sort_keys=True))
    except (OSError, ValueError, KeyError, tarfile.TarError, subprocess.TimeoutExpired) as exc:
        parser.exit(1, f'{parser.prog}: {exc}\n')


if __name__ == '__main__':
    main()
