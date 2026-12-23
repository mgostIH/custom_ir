#!/usr/bin/env python3
"""Serial quiet-host certification of two prebuilt custom-ir binaries (Linux)."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import tomllib

sys.dont_write_bytecode = True
from profile_index import write_jal_roots

INDEX_VERSION = tomllib.loads(
    (Path(__file__).resolve().parents[1] / 'versions.toml').read_text(encoding='utf-8')
)['schema']['index_version']

ELFS = ('c_sys_easy', 'c_sys_medium', 'c_sys_hard', 'cpp_hard', 'abi_hard',
        'obf_easy', 'obf_medium', 'obf_hard', 'rust_hard')
TRACE = ('c_sys_easy', 'c_sys_medium', 'cpp_hard', 'rust_hard')
TINY = ('c_sys_easy', 'cpp_hard')
GIANTS = frozenset(('sqlite3.alone', 'emerald', 'fmod.alone', 'GeometryDash.linked', 'GeometryDash.linked+optin'))
ADAPTER = Path(__file__).resolve().parent / 'trace' / 'linux_trace.py'


def left_jobs_for(name, full_serial):
    """In routine fast mode, run j4==j12 on giant targets (stressing interleaving
    while cutting ~15-20 min off wall time); --full-serial forces j1==j12 on all."""
    if full_serial:
        return 1
    return 4 if name in GIANTS else 1


def b1_waves(targets):
    """Partition targets into dependency-ordered waves so independent B.1
    determinism checks can run concurrently without reordering linked DLLs."""
    remaining = list(targets)
    done = set()
    waves = []
    while remaining:
        ready = [t for t in remaining if all(dep in done for dep in t[2])]
        require(ready, f'cyclic B.1 dependencies among {[t[0] for t in remaining]}')
        waves.append(ready)
        for t in ready:
            done.add(t[0])
        remaining = [t for t in remaining if t[0] not in done]
    return waves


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


def run(command, log, stdout=None, env=None):
    with log.open('wb') as err:
        start = time.perf_counter()
        result = subprocess.run(command, stdout=stdout or err, stderr=err, env=env, check=False)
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
    # Never let concurrent B.1 workers collide on an inherited census sidecar.
    env = {k: v for k, v in os.environ.items() if k != 'IR_FLOW_CENSUS_OUT'}
    elapsed = run(command, folder / 'index.log', env=env)
    data = json.loads(profile.read_bytes())['run']
    reused, analyzed = data['reused_sccs'], data['reanalyzed_sccs']
    misses = sum(data['reuse_misses'].values())
    require(data['jobs'] == jobs and reused + analyzed > 0 and misses == analyzed, f'{name}: invalid SCC profile')
    for key in ('open', 'partial', 'closed'):
        require(data['indirect'][key] >= 0, f'{name}: invalid indirect counts')
    return index, dict(seconds=elapsed, bytes=index.stat().st_size, sha256=sha256(index),
                       reused_sccs=reused, reanalyzed_sccs=analyzed, misses=misses, argv=list(map(str, command)))


def inventory(path, expected_version=None):
    """Stream the plain gzip JSONL index. Keep context, owner and individual site identities."""
    want = INDEX_VERSION if expected_version is None else expected_version
    states = {name: 0 for name in ('exhaustive', 'corroborated', 'open')}
    transfers = {}
    returns, counts = Counter(), Counter()
    functions = 0
    with gzip.open(path, 'rb') as stream:
        header = json.loads(stream.readline())
        version = header['version']
        require(header['kind'] == 'header' and type(version) is int and version == want,
                f'{path}: invalid header (expected schema V{want}, got {version!r})')
        image = header['header']['semantic_contract']['sha1']
        require(len(bytes.fromhex(image)) == 20, f'{path}: invalid image identity')
        end = None
        failed_entries = set()
        truncated_entries = set()
        for line in stream:
            record = json.loads(line)
            if record['kind'] == 'end':
                end = record['functions']
                require('delegation_truncated' not in record, f'{path}: unexpected V{version} end delegation_truncated')
                break
            if record['kind'] != 'function':
                continue
            functions += 1
            row = record['data']
            owner = tuple(row['entry'])
            require(owner not in counts, f'{path}: duplicate function entry {owner}')
            result = row['component']['result']
            failed = result['kind'] == 'failed'
            local = {} if failed else result['body']['local']
            joined = row['joined']
            trunc = row['component'].get('delegation_truncated')
            require(type(trunc) is bool, f'{path}: missing V{version} bool delegation_truncated for {owner}')
            if failed:
                failed_entries.add(owner)
            if trunc:
                truncated_entries.add(owner)
            counts[owner] = local.get('machine_returns', 0)
            returns.update((owner, tuple(pc)) for pc in local.get('machine_return_sites', ()))
            if not failed:
                require(isinstance(joined.get('indirect_sites'), list), f'{path}: missing indirect inventory for {owner}')
            for site in joined.get('indirect_sites') or ():
                # Canonical siblings can share a machine PC. Never net out
                # one sibling's loss against another sibling's promotion.
                source = site['source']
                key = (owner, site['block'], site['kind'], None if source is None else tuple(source))
                if key in transfers:
                    raise ValueError(f'{path}: ambiguous transfer identity {key}')
                state = site['completeness']
                states[state] += 1
                targets = frozenset(map(tuple, site.get('targets', ())))
                require(len(targets) == len(site.get('targets', ())), f'{path}: duplicate target at {key}')
                details = {k: v for k, v in site.items()
                           if k not in ('block', 'kind', 'source', 'targets', 'completeness')}
                transfers[key] = state, targets, json.dumps(details, sort_keys=True, separators=(',', ':'))
        require(end == functions and functions > 0 and not stream.read(1), f'{path}: invalid end record')
    states.update(machine_returns=counts.total(), functions=functions, failures=len(failed_entries),
                  delegation_truncated=len(truncated_entries), version=header['version'], image_sha1=image)
    return states, transfers, returns, counts, frozenset(failed_entries), frozenset(truncated_entries)


def _normalize_v32_installed(details_json):
    """Map V32's untagged InstalledLoad.crossings to V33's tagged LiveEpoch shape."""
    details = json.loads(details_json)
    installed = details.get('evidence', {}).get('installed')
    if isinstance(installed, dict) and 'crossings' in installed and 'evidence' not in installed:
        installed['evidence'] = {'mode': 'live_epoch', 'crossings': installed.pop('crossings')}
        return json.dumps(details, sort_keys=True, separators=(',', ':'))
    return details_json


def _conditions_monotonic(old_cond, new_cond):
    return all(new_cond.get(k) is True for k, v in old_cond.items() if v is True)


def _validate_v33_to_v34_change(key, old_entry, new_entry, candidate):
    """Allow only additive non-excluding V34 corroborations (secondary_rtti or
    captured_target crossing a bound linked_import); reject everything else."""
    old_state, old_targets, old_details_json = old_entry
    new_state, new_targets, new_details_json = new_entry
    if old_state == 'exhaustive' or new_state != 'corroborated':
        raise ValueError(f'{candidate}: disallowed V33->V34 state change {old_state}->{new_state} at {key}')
    if not old_targets.issubset(new_targets) or not new_targets:
        raise ValueError(f'{candidate}: disallowed V33->V34 target change at {key}')
    old_details = json.loads(old_details_json)
    new_details = json.loads(new_details_json)
    old_ev = old_details.get('evidence', {})
    new_ev = new_details.get('evidence', {})
    if not _conditions_monotonic(old_ev.get('conditions', {}), new_ev.get('conditions', {})):
        raise ValueError(f'{candidate}: V33->V34 dropped condition at {key}')

    # Lane A: negative-vptr secondary_rtti additive corroboration.
    sr = new_ev.get('secondary_rtti')
    if sr:
        slot = new_ev.get('slot')
        if not (isinstance(sr, list) and 1 <= len(sr) <= 8
                and old_state in ('open', 'corroborated')
                and old_details.get('origin') == new_details.get('origin') == 'table_run'
                and isinstance(slot, dict) and slot == old_ev.get('slot')
                and type(slot.get('vptr')) is int and slot['vptr'] < 0
                and all(type(w.get('displacement')) is int and w['displacement'] > 0
                        and slot['vptr'] == -w['displacement']
                        and isinstance(w.get('target'), list) and tuple(w['target']) in new_targets
                        for w in sr)):
            raise ValueError(f'{candidate}: invalid V34 secondary_rtti change at {key}')
        want_reason = ('slot_of_readonly_tables_stored_at_the_vptr_offset'
                       if old_state == 'open' else old_details.get('reason'))
        if new_details.get('reason') != want_reason:
            raise ValueError(f'{candidate}: unexpected V34 secondary_rtti reason at {key}: {new_details.get("reason")!r}')
        for field in (set(old_details) | set(new_details)) - {'evidence', 'reason'}:
            if old_details.get(field) != new_details.get(field):
                raise ValueError(f'{candidate}: unexpected V34 secondary_rtti field {field!r} at {key}')
        for field in (set(old_ev) | set(new_ev)) - {'conditions', 'derivation', 'secondary_rtti', 'writers'}:
            if old_ev.get(field) != new_ev.get(field):
                raise ValueError(f'{candidate}: unexpected V34 secondary_rtti evidence field {field!r} at {key}')
        old_writers = {json.dumps(w, sort_keys=True, separators=(',', ':')) for w in old_ev.get('writers', ())}
        new_writers = {json.dumps(w, sort_keys=True, separators=(',', ':')) for w in new_ev.get('writers', ())}
        if not old_writers.issubset(new_writers):
            raise ValueError(f'{candidate}: V34 secondary_rtti dropped writer at {key}')
        return 'secondary_rtti'

    # Lane B: captured_target crossing at least one bound linked_import.
    inst = new_ev.get('installed')
    iev = inst.get('evidence', {}) if isinstance(inst, dict) else {}
    if isinstance(inst, dict) and iev.get('mode') == 'captured_target':
        crossings = iev.get('crossings')
        cond = new_ev.get('conditions', {})
        has_linked = isinstance(crossings, list) and any(
            isinstance(c, dict) and set(c) == {'linked_import'}
            and isinstance(c['linked_import'], dict)
            and {'block', 'target', 'entry'}.issubset(c['linked_import'])
            for c in crossings
        )
        if not (old_state == 'open' and 'installed' not in old_ev and has_linked
                and not cond.get('observed_vptr_stability')
                and cond.get('linked_library') is True
                and cond.get('open_call_preservation') is True
                and new_details.get('reason') == 'installed_target_captured'):
            raise ValueError(f'{candidate}: invalid V34 captured_target change at {key}')
        if 'slot' in old_ev and old_ev['slot'] != new_ev.get('slot'):
            raise ValueError(f'{candidate}: V34 captured_target changed slot at {key}')
        for field in (set(old_details) | set(new_details)) - {'evidence', 'reason', 'origin'}:
            if old_details.get(field) != new_details.get(field):
                raise ValueError(f'{candidate}: unexpected V34 captured_target field {field!r} at {key}')
        if old_details.get('origin') not in (new_details.get('origin'), 'unclassified') and new_details.get('origin') != 'table_run':
            raise ValueError(f'{candidate}: unexpected V34 captured_target origin at {key}')
        return 'captured_linked_import'

    raise ValueError(f'{candidate}: changed indirect_sites at {key}')


def soundness(baseline, candidate, baseline_version=None, candidate_version=None):
    old, before, old_returns, old_counts, old_failed, old_trunc = inventory(baseline, baseline_version)
    new, after, new_returns, new_counts, new_failed, new_trunc = inventory(
        candidate, INDEX_VERSION if candidate_version is None else candidate_version
    )
    require(old['image_sha1'] == new['image_sha1'], 'paired indexes describe different images')
    if old['version'] == 32 and new['version'] == 33:
        before = {k: (state, targets, _normalize_v32_installed(details)) for k, (state, targets, details) in before.items()}
    lost, promoted = [], []
    for key, (state, targets, _) in before.items():
        now, current, _ = after.get(key, (None, None, None))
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
    # Counter equality treats absent entries as zero. Check the function set
    # independently, including functions with no machine returns or sites.
    require(old_counts.keys() == new_counts.keys(), f'{candidate}: changed function entries')
    require(old_failed == new_failed, f'{candidate}: changed failed entries')
    require(old_trunc == new_trunc, f'{candidate}: changed delegation_truncated entries')
    require(old_counts == new_counts, f'{candidate}: changed machine_returns')
    require(old_returns == new_returns, f'{candidate}: changed machine_return_sites')
    if old['version'] == 33 and new['version'] == 34:
        require(before.keys() == after.keys(), f'{candidate}: changed indirect_sites')
        v34 = Counter()
        for key in before:
            if before[key] != after[key]:
                v34[_validate_v33_to_v34_change(key, before[key], after[key], candidate)] += 1
        result['v34_secondary_rtti_sites'] = v34['secondary_rtti']
        result['v34_captured_linked_import_sites'] = v34['captured_linked_import']
        result['v34_changed_sites'] = sum(v34.values())
    else:
        require(before == after, f'{candidate}: changed indirect_sites')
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
        b1_mode = summary.get('b1_mode', 'full-serial')
        lines.extend(['', f"B.1 mode: {b1_mode}; B.1 wall s: {summary.get('b1_wall_seconds', 'n/a')}."])
        table('B.1 Determinism', 'Left jobs | Left s | j12 s | Bytes | Identical SHA-256 (12)',
              ((name, [r.get('left_jobs', 1), r.get('left', r.get('j1'))['seconds'], r['j12']['seconds'],
                       r.get('left', r.get('j1'))['bytes'], r.get('left', r.get('j1'))['sha256'][:12]])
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
    v34_rows = [(name, [s['v34_secondary_rtti_sites'], s['v34_captured_linked_import_sites'], s['v34_changed_sites']])
                for name, r in summary['b2'].items() for s in [r['soundness']] if s.get('v34_changed_sites', 0)]
    if v34_rows:
        table('V33 → V34 additive corroboration', 'secondary_rtti | captured_target (linked_import) | Changed sites', v34_rows)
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
    b1_mode = 'full-serial (j1==j12 all)' if args.full_serial else 'fast (j4==j12 giants, parallel waves)'
    summary = dict(status='running', mode='dry-run' if args.dry_run else 'full', jobs=args.jobs,
                   skip_b1=args.skip_b1, full_serial=args.full_serial, b1_mode=b1_mode,
                   sm64=sm64_project(args.sm64, project),
                   baseline_sha256=sha256(args.baseline), candidate_sha256=sha256(args.candidate), b1={}, b2={}, b3={})
    targets = list(matrix(args, project))
    save(out, summary)
    baseline, candidate, serial = {}, {}, {}
    try:
        if not args.skip_b1:
            b1_start = time.perf_counter()
            if args.full_serial:
                for target in targets:
                    name, flags, _ = target
                    left_j = left_jobs_for(name, True)
                    print(f'B.1 {name} (j{left_j}==j12)', flush=True)
                    first, left = build(args.candidate, target, out / f'j{left_j}', left_j, serial)
                    _, j12 = build(args.candidate, target, out / 'j12', 12, serial)
                    require(left['sha256'] == j12['sha256'], f'{name}: j{left_j} != j12')
                    serial[name] = first
                    if args.nonpe_out and flags[0] != 'pe':
                        shutil.copyfile(first, args.nonpe_out / f'{name}.index')
                    summary['b1'][name] = dict(left_jobs=left_j, j1=left, left=left, j12=j12, identical=True)
                    save(out, summary)
            else:
                def run_b1_target(target, dep_links):
                    name, flags, _ = target
                    left_j = left_jobs_for(name, False)
                    print(f'B.1 {name} (j{left_j}==j12)', flush=True)
                    first, left = build(args.candidate, target, out / f'j{left_j}', left_j, dep_links)
                    _, j12 = build(args.candidate, target, out / 'j12', 12, dep_links)
                    require(left['sha256'] == j12['sha256'], f'{name}: j{left_j} != j12')
                    return name, flags[0], first, dict(left_jobs=left_j, left=left, j12=j12, identical=True)

                for wave in b1_waves(targets):
                    dep_snapshot = dict(serial)
                    # Keep concurrency modest so combined threads don't thrash CPU/RAM.
                    workers = min(len(wave), max(1, args.jobs // 4))
                    with ThreadPoolExecutor(max_workers=workers) as pool:
                        futs = [pool.submit(run_b1_target, t, dep_snapshot) for t in wave]
                        results = []
                        for fut in as_completed(futs):
                            results.append(fut.result())
                        # Commit exports and summary rows together in matrix order.
                        order = {t[0]: i for i, t in enumerate(wave)}
                        for name, kind, first, record in sorted(results, key=lambda item: order[item[0]]):
                            serial[name] = first
                            if args.nonpe_out and kind != 'pe':
                                shutil.copyfile(first, args.nonpe_out / f'{name}.index')
                            summary['b1'][name] = record
                        save(out, summary)
            summary['b1_wall_seconds'] = round(time.perf_counter() - b1_start, 3)
            save(out, summary)
        for target in targets:
            name = target[0]
            print('B.2', name, flush=True)
            baseline[name], a = build(args.baseline, target, out / 'baseline', args.jobs, baseline)
            candidate[name], b = build(args.candidate, target, out / 'candidate', args.jobs, candidate)
            check = soundness(baseline[name], candidate[name], args.baseline_version)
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
    parser.add_argument('--full-serial', action='store_true', help='run sequential j1==j12 on every target including giants (release mode)')
    parser.add_argument('--jobs', type=int, default=12, help='parallelism within each serial B.2 invocation')
    parser.add_argument('--baseline-version', type=int, default=INDEX_VERSION,
                        help=f'expected schema version of --baseline archives (default: {INDEX_VERSION})')
    parser.add_argument('--nonpe-out', type=Path, help='export only the B.1 non-PE left archives (j1 in --full-serial, j4 on Emerald in fast mode)')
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
