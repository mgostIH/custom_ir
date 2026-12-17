#!/usr/bin/env python3
"""Serial quiet-host certification of two prebuilt custom-ir binaries (Linux)."""

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from profile_index import write_jal_roots

ELFS = ('c_sys_easy', 'c_sys_medium', 'c_sys_hard', 'cpp_hard', 'abi_hard',
        'obf_easy', 'obf_medium', 'obf_hard', 'rust_hard')
TRACE = ('c_sys_easy', 'c_sys_medium', 'cpp_hard', 'rust_hard')
TINY = ('c_sys_easy', 'cpp_hard')
ADAPTER = Path(__file__).resolve().parent / 'trace' / 'linux_trace.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def sm64_project(rom, project):
    count = write_jal_roots(rom, project)
    manifest = json.loads((project / 'manifest.json').read_text())
    require((manifest['version'], manifest['isa'], manifest['abi']) == (1, 'mips', 'o32')
            and len(bytes.fromhex(manifest['sha1'])) == 20, 'invalid SM64 manifest')
    entries = project / 'facts' / 'entries.jsonl'
    previous, n = -1, 0
    with entries.open() as stream:
        for n, line in enumerate(stream, 1):
            row = json.loads(line)
            context, pc = row['address']
            require(context == 0 and pc > previous and pc >> 32 == 0xffffffff and pc % 4 == 0
                    and row['name'] == f'jal_{pc & 0xffffffff:08x}', f'invalid {entries}:{n}')
            previous = pc
    require(count == n == 2300, f'expected 2300 SM64 roots, generated {count}, read {n}')
    return {'entries': count, 'sha1': manifest['sha1'], 'entries_sha256': sha256(entries)}


def matrix(args, project):
    # The dependency names are resolved separately in each binary's own
    # output tree. Never pass a candidate index to the baseline or vice versa.
    for name in TINY if args.dry_run else ELFS:
        yield name, ['elf', args.elf_dir / f'{name}.elf'], ()
    if args.dry_run:
        return
    yield 'emerald', ['inspect', '--real', '--checkout', args.emerald, '--index-private-stack-values'], ()
    yield 'sm64-default', ['n64', '--n64', args.sm64, '--project', project, '--max-functions', '4096'], ()

    def dll(name):
        return ['pe', args.pe_dir / f'{name}.dll', '--index-exports']

    for name in ('zlib1', 'sqlite3', 'fmod', 'libcocos2d', 'libExtensions'):
        yield name + '.alone', dll(name), ()
    yield 'libcocos2d.linked', dll('libcocos2d'), ('zlib1.alone',)
    for suffix in ('', '+optin'):
        flags = ['--observed-vptr-stability'] if suffix else []
        extension = 'libExtensions.linked' + suffix
        yield extension, [*dll('libExtensions'), *flags], ('libcocos2d.linked', 'sqlite3.alone')
        yield 'GeometryDash.linked' + suffix, ['pe', args.pe_dir / 'GeometryDash.exe', *flags], (
            'libcocos2d.linked', extension, 'fmod.alone')


def run(command, log, stdout=None):
    with log.open('wb') as err:
        start = time.perf_counter()
        result = subprocess.run(command, stdout=stdout or err, stderr=err, check=False)
        seconds = time.perf_counter() - start
    require(result.returncode == 0, f'{command[0]} exited {result.returncode}; see {log}')
    return round(seconds, 6)


def build(binary, target, root, jobs, links, *, reusable=False, reuse=None):
    name, flags, dependencies = target
    folder = root / name
    folder.mkdir(parents=True)
    index = folder / 'image.index'
    profile = folder / 'profile.json'
    command = [binary, *flags, '--jobs', str(jobs), '--index-all', '--index-out', index, '--profile-out', profile]
    for dependency in dependencies:
        dll = dependency.split('.')[0] + '.dll'
        command.extend(['--link', f'{dll}={links[dependency]}'])
    if reusable:
        command.append('--index-reusable')
    if reuse:
        command.extend(['--reuse-index', reuse])
    elapsed = run(command, folder / 'index.log')
    data = json.loads(profile.read_bytes())['run']
    reused, analyzed = data['reused_sccs'], data['reanalyzed_sccs']
    misses = sum(data['reuse_misses'].values())
    require(data['jobs'] == jobs and reused + analyzed > 0 and misses == analyzed, f'{name}: invalid SCC profile')
    for key in ('open', 'partial', 'closed'):
        require(data['indirect'][key] >= 0, f'{name}: invalid indirect counts')
    return index, dict(seconds=elapsed, bytes=index.stat().st_size, sha256=sha256(index),
                       reused_sccs=reused, reanalyzed_sccs=analyzed, misses=misses, argv=list(map(str, command)))


def inventory(path):
    """Stream the plain gzip JSONL index. Keep context, owner and individual site identities."""
    states = {name: 0 for name in ('exhaustive', 'corroborated', 'open')}
    transfers = {}
    returns, counts = Counter(), Counter()
    functions = 0
    with gzip.open(path, 'rb') as stream:
        header = json.loads(stream.readline())
        require(header['kind'] == 'header' and header['version'] > 0, f'{path}: invalid header')
        image = header['header']['semantic_contract']['sha1']
        require(len(bytes.fromhex(image)) == 20, f'{path}: invalid image identity')
        end = None
        for line in stream:
            record = json.loads(line)
            if record['kind'] == 'end':
                end = record['functions']
                break
            if record['kind'] != 'function':
                continue
            functions += 1
            row = record['data']
            owner = tuple(row['entry'])
            counts[owner] = row.get('machine_returns', 0)
            returns.update((owner, tuple(pc)) for pc in row.get('machine_return_sites', ()))
            if not row.get('failure'):
                require(isinstance(row.get('indirect_sites'), list), f'{path}: missing indirect inventory for {owner}')
            for site in row.get('indirect_sites') or ():
                # Canonical siblings can share a machine PC. Never net out
                # one sibling's loss against another sibling's promotion.
                source = site['source']
                key = (owner, site['block'], site['kind'], None if source is None else tuple(source))
                if key in transfers:
                    raise ValueError(f'{path}: ambiguous transfer identity {key}')
                state = site['completeness']
                states[state] += 1
                targets = frozenset(map(tuple, site.get('targets', ()))) if state == 'exhaustive' else None
                transfers[key] = state, targets
        require(end == functions and functions > 0 and not stream.read(1), f'{path}: invalid end record')
    states.update(machine_returns=counts.total(), functions=functions, version=header['version'], image_sha1=image)
    return states, transfers, returns, counts


def soundness(baseline, candidate):
    old, before, old_returns, old_counts = inventory(baseline)
    new, after, new_returns, new_counts = inventory(candidate)
    require(old['image_sha1'] == new['image_sha1'], 'paired indexes describe different images')
    lost, promoted = [], []
    for key, (state, targets) in before.items():
        now, current = after.get(key, (None, None))
        if state == 'exhaustive':
            if now != 'exhaustive':
                lost.append(key)
            elif targets != current:
                raise ValueError(f'{candidate}: changed Exhaustive targets at {key}: '
                                 f'lost={sorted(targets - current)}, added={sorted(current - targets)}')
        elif state == 'open' and now == 'exhaustive':
            promoted.append(key)
    missing = old_returns - new_returns
    # Several canonical exits can name one PC, and some have no source at all.
    fewer = old_counts - new_counts
    result = dict(lost_exhaustive=len(lost), open_to_exhaustive=len(promoted),
                  lost_machine_return_sites=missing.total(), lost_machine_returns=fewer.total())
    for label, bad in [('lost Exhaustive', lost), ('Open -> Exhaustive', promoted),
                       ('lost MachineReturn PC', missing), ('lost MachineReturn count', fewer)]:
        if bad:
            raise ValueError(f'{candidate}: {label}: {next(iter(bad))}; {result}')
    return {'baseline': old, 'candidate': new, **result}


def trace_audit(args, name, index):
    folder = args.out / 'trace' / name
    folder.mkdir(parents=True)
    trace = folder / 'live.ndjson'
    run([sys.executable, '-B', ADAPTER, '--image', args.elf_dir / f'{name}.elf', '--call-samples',
         '--output', trace], folder / 'capture.log')
    with trace.open() as stream:
        header = json.loads(stream.readline())
        require(header['trace_version'] == 2 and stream.readline(), f'{name}: missing live v2 observations')
    report = folder / 'audit.json'
    with report.open('wb') as output:
        run([args.candidate, 'trace-audit', index, trace, '--format', 'json'], folder / 'audit.log', output)
    audit = json.loads(report.read_bytes())
    counts = audit['counts']
    require(audit['status'] == 'ok' and audit['image_sha1'] == header['image_sha1'] and not audit['truncated']
            and counts['ambiguous'] == counts['discrepancies'] == 0
            and sum(counts[k] for k in ('matched_closed', 'matched_corroborated', 'newly_witnessed_open')) > 0,
            f'{name}: uncertified trace: {counts}')
    return counts


def save(out, summary):
    lines = [f"# Quiet-host certification: {summary['status']}", '',
             f"Mode: {summary['mode']}; jobs: {summary['jobs']}; SM64 roots: {summary['sm64']['entries']}."]
    if 'error' in summary:
        lines.extend(['', summary['error']])

    def table(title, columns, rows):
        lines.extend(['', '## ' + title, '', '| Target | ' + columns + ' |',
                      '|' + ' --- |' * (columns.count('|') + 2)])
        lines.extend(f'| `{name}` | ' + ' | '.join(map(str, values)) + ' |' for name, values in rows)

    if not summary['skip_b1']:
        table('B.1 Determinism', 'j1 s | j12 s | Bytes | Identical SHA-256 (12)',
              ((name, [r['j1']['seconds'], r['j12']['seconds'], r['j1']['bytes'], r['j1']['sha256'][:12]])
               for name, r in summary['b1'].items()))
    table('B.2 Paired runs and byte-identical replay', 'Baseline s | Candidate s | Baseline B | Candidate B | Cold s | Warm s | Reused | Misses',
          ((name, [r['baseline']['seconds'], r['candidate']['seconds'], r['baseline']['bytes'], r['candidate']['bytes'],
                   r['cold']['seconds'], r['warm']['seconds'], r['warm']['reused_sccs'], r['warm']['misses']])
           for name, r in summary['b2'].items()))
    table('B.2 Per-site soundness (baseline → candidate)', 'Open | Corroborated | Exhaustive | MachineReturn | Lost exhaustive | Open → exhaustive | Lost return PCs | Lost returns',
          ((name, [*(f"{s['baseline'][k]} → {s['candidate'][k]}" for k in ('open', 'corroborated', 'exhaustive', 'machine_returns')),
                   s['lost_exhaustive'], s['open_to_exhaustive'], s['lost_machine_return_sites'], s['lost_machine_returns']])
           for name, r in summary['b2'].items() for s in [r['soundness']]))
    table('B.3 Live trace-audit v2', 'Closed | Corroborated | Newly observed open | Ambiguous | Discrepancies',
          ((name, [r[k] for k in ('matched_closed', 'matched_corroborated', 'newly_witnessed_open', 'ambiguous', 'discrepancies')])
           for name, r in summary['b3'].items()))
    (out / 'cert_b_summary.md').write_text('\n'.join(lines) + '\n', encoding='utf-8')
    (out / 'cert_b_summary.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')


def certify(args):
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), f'refusing nonempty output directory {out}')
    if args.nonpe_out:
        require(args.nonpe_out.resolve() != out.resolve(), '--nonpe-out must differ from --out')
        args.nonpe_out.mkdir(parents=True, exist_ok=True)
        require(not any(args.nonpe_out.iterdir()), f'refusing nonempty export directory {args.nonpe_out}')
    project = out / 'sm64.project'
    summary = dict(status='running', mode='dry-run' if args.dry_run else 'full', jobs=args.jobs,
                   skip_b1=args.skip_b1, sm64=sm64_project(args.sm64, project),
                   baseline_sha256=sha256(args.baseline), candidate_sha256=sha256(args.candidate), b1={}, b2={}, b3={})
    targets = list(matrix(args, project))
    save(out, summary)
    baseline, candidate, serial = {}, {}, {}
    try:
        if not args.skip_b1:
            for target in targets:
                name, flags, _ = target
                print('B.1', name, flush=True)
                first, j1 = build(args.candidate, target, out / 'j1', 1, serial)
                _, j12 = build(args.candidate, target, out / 'j12', 12, serial)
                require(j1['sha256'] == j12['sha256'], f'{name}: j1 != j12')
                serial[name] = first
                if args.nonpe_out and flags[0] != 'pe':
                    shutil.copyfile(first, args.nonpe_out / f'{name}.index')
                summary['b1'][name] = dict(j1=j1, j12=j12, identical=True)
                save(out, summary)
        for target in targets:
            name = target[0]
            print('B.2', name, flush=True)
            baseline[name], a = build(args.baseline, target, out / 'baseline', args.jobs, baseline)
            candidate[name], b = build(args.candidate, target, out / 'candidate', args.jobs, candidate)
            check = soundness(baseline[name], candidate[name])
            archive, cold = build(args.candidate, target, out / 'cold', args.jobs, candidate, reusable=True)
            _, warm = build(args.candidate, target, out / 'warm', args.jobs, candidate, reusable=True, reuse=archive)
            require(cold['reused_sccs'] == 0 and warm['reused_sccs'] == cold['reanalyzed_sccs'] > 0
                    and warm['misses'] == warm['reanalyzed_sccs'] == 0, f'{name}: incomplete replay: {warm}')
            require(cold['sha256'] == warm['sha256'], f'{name}: cold != warm')
            summary['b2'][name] = dict(baseline=a, candidate=b, cold=cold, warm=warm, identical=True, soundness=check)
            save(out, summary)
        for name in TINY if args.dry_run else TRACE:
            print('B.3', name, flush=True)
            summary['b3'][name] = trace_audit(args, name, candidate[name])
            save(out, summary)
    except (OSError, ValueError, KeyError, TypeError, EOFError) as error:
        summary.update(status='failed', error=str(error))
        save(out, summary)
        raise
    summary['status'] = 'passed'
    save(out, summary)
    print(out / 'cert_b_summary.md')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    desktop = Path.home() / 'Desktop'
    for flag in ('baseline', 'candidate', 'out'):
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--dry-run', action='store_true', help='real tiny sweep of two ELFs plus SM64 project validation')
    parser.add_argument('--skip-b1', action='store_true', help='skip candidate j1/j12 determinism')
    parser.add_argument('--jobs', type=int, default=12, help='parallelism within each serial B.2 invocation')
    parser.add_argument('--nonpe-out', type=Path, help='export only the B.1 non-PE j1 archives')
    parser.add_argument('--pe-dir', type=Path, default=Path.home() / '.local/share/Steam/steamapps/common/Geometry Dash')
    parser.add_argument('--elf-dir', type=Path, default=desktop / 'Coding/ir_benchmarks/bin')
    parser.add_argument('--emerald', type=Path, default=desktop / 'Coding/Github/pokeemerald')
    parser.add_argument('--sm64', type=Path, default=desktop / 'Super Mario 64 (USA).n64')
    args = parser.parse_args()
    if args.jobs < 1 or args.nonpe_out and args.skip_b1:
        parser.error('--jobs must be positive; --nonpe-out requires B.1')
    args.baseline = args.baseline.resolve()
    args.candidate = args.candidate.resolve()
    # Trace collection must not depend on debug-symbol network services.
    os.environ['DEBUGINFOD_URLS'] = ''
    try:
        certify(args)
    except (OSError, ValueError, KeyError, TypeError, EOFError) as error:
        parser.exit(1, f'{parser.prog}: {error}\n')


if __name__ == '__main__':
    main()
