#!/usr/bin/env python3
"""Build and verify a portable Linux x86-64 release archive for custom_ir."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tarfile
import tomllib

sys.dont_write_bytecode = True

BINARIES = ('custom-ir', 'ir-linux-adapter', 'ir-gdb-adapter', 'ir-mgba-adapter')
MANDATORY_BINARIES = ('custom-ir', 'ir-linux-adapter', 'ir-gdb-adapter')
RESERVED_METADATA = frozenset(('MANIFEST.json', 'SHA256SUMS'))
WORKSTATION_PREFIXES = ('/home/', '/Users/', '/tmp/')
SYSTEM_LIB_PREFIXES = ('/lib/', '/lib64/', '/usr/lib/', '/usr/lib64/')
FIXED_MTIME = 1700000000
ARCHIVE_NAME_RE = re.compile(r'^[A-Za-z0-9._-]+$')


def sha256_file(path: Path) -> str:
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def parse_versions(versions_path: Path) -> dict:
    return tomllib.loads(versions_path.read_text(encoding='utf-8'))


def read_solver_rev(repo_root: Path) -> str:
    rev = (repo_root / 'sat_solver.rev').read_text(encoding='utf-8').strip()
    if not re.fullmatch(r'[0-9a-f]{40}', rev):
        raise ValueError(f'invalid sat_solver.rev: {rev!r}')
    return rev


def verify_source_layout(
    repo_root: Path,
    solver_dir: Path | None = None,
    *,
    require_git: bool = False,
    require_canonical_solver: bool = False,
    ignore_paths: tuple[Path, ...] = (),
) -> dict:
    """Validate the two-repo source layout, distinguishing Git pin verification
    from unverified source-archive provenance."""
    repo_root = repo_root.resolve()
    solver_rev = read_solver_rev(repo_root)
    canonical_solver = (repo_root.parent / 'sat_solver').resolve()
    solver = (solver_dir or canonical_solver).resolve()
    if require_canonical_solver and solver != canonical_solver:
        raise ValueError(
            f'--solver-dir {solver} does not match the canonical sibling Cargo uses ({canonical_solver})'
        )
    if not solver.is_dir():
        raise ValueError(f'sibling sat_solver directory not found: {solver}')
    if not (solver / 'Cargo.toml').is_file():
        raise ValueError(f'sat_solver Cargo.toml missing: {solver}')

    repo_is_git = (repo_root / '.git').exists()
    solver_is_git = (solver / '.git').exists()
    if require_git and not (repo_is_git and solver_is_git):
        raise ValueError('source layout requires Git checkouts for both custom_ir and sat_solver')

    if repo_is_git and solver_is_git:
        check_script = repo_root / 'tools' / 'check_solver_pin.sh'
        if not check_script.is_file():
            raise ValueError(f'missing solver pin checker: {check_script}')
        proc = subprocess.run(['sh', str(check_script), str(solver)], capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            raise ValueError(f'check_solver_pin.sh failed: {(proc.stderr or proc.stdout).strip()}')
        head = subprocess.run(['git', '-C', str(repo_root), 'rev-parse', '--verify', 'HEAD'],
                              capture_output=True, text=True, check=True).stdout.strip()
        status_cmd = ['git', '-C', str(repo_root), 'status', '--porcelain', '--untracked-files=normal', '--', '.']
        for p in ignore_paths:
            try:
                rel = p.resolve().relative_to(repo_root).as_posix()
            except ValueError:
                continue
            status_cmd.append(f':(exclude,literal){rel}')
        dirty = bool(subprocess.run(status_cmd, capture_output=True, text=True, check=True).stdout.strip())
        return {
            'source_mode': 'git_checkout',
            'custom_ir_rev': head,
            'custom_ir_dirty': dirty,
            'sat_solver_rev': solver_rev,
            'sat_solver_verified': True,
        }

    return {
        'source_mode': 'source_archive',
        'custom_ir_rev': None,
        'custom_ir_dirty': None,
        'sat_solver_rev': solver_rev,
        'sat_solver_verified': False,
    }


def validate_archive_name(archive_name: str) -> str:
    if '/' in archive_name or '\\' in archive_name or archive_name in ('.', '..'):
        raise ValueError(f'--archive-name must be a single filename without path separators: {archive_name!r}')
    if not ARCHIVE_NAME_RE.fullmatch(archive_name):
        raise ValueError(f'--archive-name must contain only ASCII letters, digits, dot, underscore, or hyphen: {archive_name!r}')
    if archive_name in RESERVED_METADATA:
        raise ValueError(f'--archive-name must not use reserved metadata name {archive_name!r}')
    if archive_name.endswith('.tar.gz'):
        stem = archive_name.removesuffix('.tar.gz')
    elif archive_name.endswith('.tgz'):
        stem = archive_name.removesuffix('.tgz')
    else:
        raise ValueError(f'--archive-name must end with .tar.gz or .tgz: {archive_name!r}')
    if not stem or stem in ('.', '..') or '..' in stem:
        raise ValueError(f'--archive-name must have a safe nonempty stem: {archive_name!r}')
    return stem


def verify_elf_x86_64(path: Path) -> None:
    with path.open('rb') as stream:
        hdr = stream.read(20)
    if len(hdr) < 20 or hdr[:4] != b'\x7fELF':
        raise ValueError(f'{path} is not an ELF file')
    ei_class, ei_data = hdr[4], hdr[5]
    if ei_class != 2 or ei_data != 1:
        raise ValueError(f'{path} must be ELF64 little-endian (class={ei_class}, data={ei_data})')
    e_type, e_machine = struct.unpack_from('<HH', hdr, 16)
    if e_type not in (2, 3):
        raise ValueError(f'{path} must be ET_EXEC or ET_DYN executable (e_type={e_type})')
    if e_machine != 62:
        raise ValueError(f'{path} is not x86-64 ELF (e_machine={e_machine})')


def parse_dynamic_tags(readelf_output: str) -> dict[str, list[str]]:
    """Extract NEEDED, RPATH, and RUNPATH bracketed entries from `readelf -d`."""
    tags: dict[str, list[str]] = {'NEEDED': [], 'RPATH': [], 'RUNPATH': []}
    for line in readelf_output.splitlines():
        m = re.search(r'\((NEEDED|RPATH|RUNPATH)\)\s+[^:]+:\s+\[(.*)\]\s*$', line)
        if m:
            tags[m.group(1)].append(m.group(2))
    return tags


def is_allowed_system_lib_path(path_str: str) -> bool:
    if not path_str.startswith('/'):
        return False
    # Resolve the original path BEFORE normpath so symlink/.. traversals are resolved
    # by the filesystem first rather than lexically erased.
    resolved = str(Path(path_str).resolve(strict=False))
    norm = os.path.normpath(path_str)
    return all(
        any(candidate.startswith(sys_p) or candidate == sys_p.rstrip('/') for sys_p in SYSTEM_LIB_PREFIXES)
        for candidate in (resolved, norm)
    )


def find_forbidden_paths(
    tags: dict[str, list[str]],
    extra_forbidden: tuple[str, ...] = (),
    *,
    bin_path: Path | None = None,
    pkg_root: Path | None = None,
) -> list[str]:
    bad: list[str] = []
    prefixes = WORKSTATION_PREFIXES + tuple(p for p in extra_forbidden if p)
    for kind in ('NEEDED', 'RPATH', 'RUNPATH'):
        for val in tags.get(kind, ()):
            parts = val.split(':')
            for part in parts:
                if not part:
                    if kind in ('RPATH', 'RUNPATH'):
                        bad.append(f'{kind}:<empty>')
                    continue
                if any(part.startswith(prefix) or prefix in part for prefix in prefixes):
                    bad.append(f'{kind}:{part}')
                    continue
                if kind == 'NEEDED':
                    if '/' in part:
                        bad.append(f'{kind}:{part}')
                    continue
                if part.startswith('/'):
                    if not is_allowed_system_lib_path(part):
                        bad.append(f'{kind}:{part}')
                    continue
                if part == '$ORIGIN' or part.startswith('$ORIGIN/'):
                    rel = part[len('$ORIGIN'):].lstrip('/')
                    if pkg_root is not None and bin_path is not None:
                        resolved = (bin_path.parent / rel).resolve(strict=False)
                        try:
                            resolved.relative_to(pkg_root.resolve())
                        except ValueError:
                            bad.append(f'{kind}:{part}')
                    elif '..' in Path(rel).parts:
                        depth = 0
                        for comp in Path(rel).parts:
                            if comp == '..':
                                depth -= 1
                                if depth < -1:
                                    bad.append(f'{kind}:{part}')
                                    break
                            elif comp not in ('', '.'):
                                depth += 1
                    continue
                # Bare relative RPATH/RUNPATH entries depend on process cwd and are never portable.
                bad.append(f'{kind}:{part}')
    return bad


def inspect_binary_elf(path: Path, extra_forbidden: tuple[str, ...] = ()) -> dict:
    verify_elf_x86_64(path)
    proc = subprocess.run(['readelf', '-d', str(path)], capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise ValueError(f'readelf -d failed on {path}: {proc.stderr.strip()}')
    tags = parse_dynamic_tags(proc.stdout)
    forbidden = find_forbidden_paths(tags, extra_forbidden, bin_path=path)
    return {
        'sha256': sha256_file(path),
        'size_bytes': path.stat().st_size,
        'needed': tags['NEEDED'],
        'rpath': tags['RPATH'],
        'runpath': tags['RUNPATH'],
        'forbidden_paths': forbidden,
    }


def classify_mgba_adapter(elf_info: dict) -> str:
    """Only report live mGBA when libmgba is linked AND no workstation RPATH leaks exist."""
    links_mgba = any('libmgba' in name for name in elf_info.get('needed', ()))
    if not links_mgba:
        return 'stub'
    if elf_info.get('forbidden_paths'):
        return 'live_nonportable'
    return 'live'


def probe_tool_version(argv: list[str]) -> str | None:
    try:
        proc = subprocess.run(argv, capture_output=True, text=True, check=False)
    except OSError:
        return None
    if proc.returncode != 0:
        return None
    first = (proc.stdout or proc.stderr).splitlines()
    return first[0].strip() if first else None


def build_portable_release(repo_root: Path, jobs: int | None = None) -> dict[str, Path]:
    """Build portable Linux x86-64 release binaries with explicit MGBA_BUILD_DIR='' opt-out
    and return Cargo's exact emitted executable paths (respecting CARGO_BUILD_TARGET)."""
    env = dict(os.environ)
    env['MGBA_BUILD_DIR'] = ''
    env['RUSTC_WRAPPER'] = ''
    target_dir = (Path(env['CARGO_TARGET_DIR']) if env.get('CARGO_TARGET_DIR') else repo_root / 'target').resolve()
    env['CARGO_TARGET_DIR'] = str(target_dir)
    cmd = [
        'cargo', 'build', '--manifest-path', str(repo_root / 'Cargo.toml'),
        '--target-dir', str(target_dir),
        '--message-format=json-render-diagnostics',
        '--release', '--locked', '--offline',
        '-p', 'ir-cli', '--bin', 'custom-ir',
        '-p', 'ir-linux-adapter', '--bin', 'ir-linux-adapter',
        '-p', 'ir-gdb-adapter', '--bin', 'ir-gdb-adapter',
        '-p', 'ir-mgba-adapter', '--bin', 'ir-mgba-adapter',
    ]
    if jobs:
        cmd.extend(['-j', str(jobs)])
    proc = subprocess.run(cmd, cwd=repo_root, env=env, capture_output=True, text=True, check=False)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        raise ValueError(f'portable cargo release build failed with exit {proc.returncode}')
    emitted: dict[str, Path] = {}
    for line in proc.stdout.splitlines():
        if not line.startswith('{'):
            continue
        msg = json.loads(line)
        if msg.get('reason') != 'compiler-artifact':
            continue
        exe = msg.get('executable')
        target = msg.get('target') or {}
        if exe and 'bin' in (target.get('kind') or ()) and target.get('name') in BINARIES:
            emitted[target['name']] = Path(exe).resolve()
    missing = sorted(set(BINARIES) - set(emitted))
    if missing:
        raise ValueError(f'cargo build did not emit expected executables: {missing}')
    return emitted


def write_deterministic_tar_gz(archive_path: Path, root_prefix: str, files: dict[str, bytes | Path]) -> None:
    """Write a reproducible gzip tarball with sorted paths, normalized metadata, and mtime=0."""
    archive_path.parent.mkdir(parents=True, exist_ok=True)
    with archive_path.open('wb') as raw:
        with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode='w', format=tarfile.USTAR_FORMAT) as tf:
                for rel in sorted(files):
                    item = files[rel]
                    arcname = f'{root_prefix}/{rel}'
                    info = tarfile.TarInfo(name=arcname)
                    info.uid = 0
                    info.gid = 0
                    info.uname = ''
                    info.gname = ''
                    info.mtime = FIXED_MTIME
                    if isinstance(item, Path):
                        data = item.read_bytes()
                        info.mode = 0o755 if os.access(item, os.X_OK) else 0o644
                    else:
                        data = item
                        info.mode = 0o644
                    info.size = len(data)
                    tf.addfile(info, io.BytesIO(data))


def package_release(args: argparse.Namespace) -> dict:
    repo_root = args.repo_root.resolve()
    out_dir = args.out_dir.resolve()
    archive_name = args.archive_name or 'custom-ir-alpha-linux-x86_64.tar.gz'
    root_prefix = validate_archive_name(archive_name)
    ignore_paths = (out_dir / archive_name, out_dir / 'MANIFEST.json', out_dir / 'SHA256SUMS')
    versions = parse_versions(repo_root / 'versions.toml')
    source_info = verify_source_layout(
        repo_root,
        args.solver_dir,
        require_git=not args.allow_non_git,
        require_canonical_solver=bool(args.build),
        ignore_paths=ignore_paths,
    )
    if args.build:
        bin_paths = build_portable_release(repo_root, jobs=args.jobs)
        forbidden_extra = (str(repo_root), *(str(p.parent) for p in bin_paths.values()))
    else:
        bin_dir = args.bin_dir.resolve()
        bin_paths = {name: bin_dir / name for name in BINARIES}
        forbidden_extra = (str(repo_root), str(bin_dir))

    binaries_meta: dict[str, dict] = {}
    adapters: dict[str, str] = {}
    files: dict[str, bytes | Path] = {}

    for name in BINARIES:
        path = bin_paths[name]
        if not path.is_file():
            if name == 'ir-mgba-adapter' and args.allow_missing_mgba:
                adapters[name] = 'absent'
                continue
            raise ValueError(f'required binary missing: {path}')
        info = inspect_binary_elf(path, extra_forbidden=forbidden_extra)
        if info['forbidden_paths'] and not args.allow_nonportable_rpath:
            raise ValueError(f'{name} leaks nonportable ELF paths: {info["forbidden_paths"]}')
        if name == 'ir-mgba-adapter':
            adapters[name] = classify_mgba_adapter(info)
        elif name != 'custom-ir':
            adapters[name] = 'live'
        binaries_meta[name] = info
        files[f'bin/{name}'] = path

    license_name = None
    if args.license_file:
        lic = args.license_file.resolve()
        if not lic.is_file():
            raise ValueError(f'--license-file not found: {lic}')
        license_name = 'LICENSE'
        files[license_name] = lic

    cli_version = probe_tool_version([str(bin_paths['custom-ir']), '--version'])
    if not cli_version:
        raise ValueError(f'custom-ir --version failed or returned empty output for {bin_paths["custom-ir"]}')
    manifest = {
        'schema': 'custom_ir_release_manifest_v1',
        'product': 'custom-ir',
        'platform': 'linux-x86_64',
        'cli_version': cli_version,
        'format_versions': versions,
        'source': source_info,
        'toolchain': {
            'rustc': probe_tool_version(['rustc', '--version']),
            'glibc': probe_tool_version(['ldd', '--version']),
        },
        'adapters': adapters,
        'binaries': binaries_meta,
        'license': license_name,
    }
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode('utf-8')
    files['MANIFEST.json'] = manifest_bytes

    checksum_lines = []
    for rel in sorted(files):
        item = files[rel]
        digest = sha256_file(item) if isinstance(item, Path) else hashlib.sha256(item).hexdigest()
        checksum_lines.append(f'{digest}  {rel}')
    checksum_bytes = ('\n'.join(checksum_lines) + '\n').encode('utf-8')
    files['SHA256SUMS'] = checksum_bytes

    out_dir.mkdir(parents=True, exist_ok=True)
    archive_path = out_dir / archive_name
    write_deterministic_tar_gz(archive_path, root_prefix, files)
    archive_sha = sha256_file(archive_path)

    (out_dir / 'MANIFEST.json').write_bytes(manifest_bytes)
    (out_dir / 'SHA256SUMS').write_text(
        f'{archive_sha}  {archive_name}\n',
        encoding='utf-8',
    )
    return {
        'archive': str(archive_path),
        'archive_sha256': archive_sha,
        'size_bytes': archive_path.stat().st_size,
        'adapters': adapters,
        'source_mode': source_info['source_mode'],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo-root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--solver-dir', type=Path)
    parser.add_argument('--bin-dir', type=Path, help='prebuilt release binary directory (mutually exclusive with --build)')
    parser.add_argument('--build', action='store_true', help='build portable binaries with MGBA_BUILD_DIR=""')
    parser.add_argument('--jobs', type=int, help='optional cargo -j value when using --build')
    parser.add_argument('--out-dir', type=Path)
    parser.add_argument('--archive-name', help='output tarball filename')
    parser.add_argument('--license-file', type=Path, help='optional explicit LICENSE file (never invented)')
    parser.add_argument('--allow-non-git', action='store_true', help='allow unverified source-archive layout')
    parser.add_argument('--allow-missing-mgba', action='store_true', help='package without ir-mgba-adapter if absent')
    parser.add_argument('--allow-nonportable-rpath', action='store_true', help='allow dev workstation RPATH (for dry testing only)')
    parser.add_argument('--verify-source-layout', action='store_true', help='only verify two-repo source layout and print JSON')
    args = parser.parse_args()

    try:
        if args.verify_source_layout:
            info = verify_source_layout(args.repo_root, args.solver_dir, require_git=not args.allow_non_git)
            print(json.dumps(info, indent=2, sort_keys=True))
            return
        if args.build == bool(args.bin_dir):
            parser.error('pass exactly one of --build or --bin-dir')
        if not args.out_dir:
            parser.error('--out-dir is required when packaging')
        result = package_release(args)
        print(json.dumps(result, indent=2, sort_keys=True))
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f'{parser.prog}: {exc}\n')


if __name__ == '__main__':
    main()
