#!/usr/bin/env python3
"""Serial quiet-host certification of two prebuilt custom-ir binaries (Linux)."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import errno
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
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


def index_command(binary, target, folder, jobs, links, *, baseline=False, reusable=False, reuse=None):
    """Keep the frozen R89 argv independent of the candidate launcher."""
    _, flags, dependencies = target
    if not baseline:
        if flags[:2] == ['inspect', '--real']:
            flags = ['gba', *flags[2:]]
        elif flags[:2] == ['n64', '--n64']:
            flags = ['n64', *flags[2:]]
        flags = ['index', *flags]
    command = [binary, *flags, '--jobs', str(jobs)]
    if baseline:
        command.append('--index-all')
    command.extend(['--index-out', folder / 'image.index', '--profile-out', folder / 'profile.json'])
    for dependency in dependencies:
        dll = dependency.split('.')[0] + '.dll'
        command.extend(['--link', f'{dll}={links[dependency]}'])
    if reusable or (reuse and not baseline):
        command.append('--index-reusable' if baseline else '--replay')
    if reuse:
        command.extend(['--reuse-index' if baseline else '--source', reuse])
    return command


def build(binary, target, root, jobs, links, *, baseline=False, reusable=False, reuse=None):
    name = target[0]
    folder = root / name
    folder.mkdir(parents=True)
    index = folder / 'image.index'
    profile = folder / 'profile.json'
    command = index_command(binary, target, folder, jobs, links, baseline=baseline, reusable=reusable, reuse=reuse)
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
    unmodeled_here = 0
    unmodeled_transitive = 0
    mxcsr_guard_sites = 0
    isa = None
    with gzip.open(path, 'rb') as stream:
        header = json.loads(stream.readline())
        version = header['version']
        require(header['kind'] == 'header' and type(version) is int and version == want,
                f'{path}: invalid header (expected schema V{want}, got {version!r})')
        contract = header['header']['semantic_contract']
        image = contract['sha1']
        isa = contract.get('isa')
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
            unmodeled_here += int(bool(local.get('unmodeled_here')))
            unmodeled_transitive += int(bool(local.get('unmodeled')))
            mxcsr_guard_sites += int(local.get('mxcsr_guard_sites', 0))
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
                  delegation_truncated=len(truncated_entries), version=header['version'], image_sha1=image,
                  unmodeled_here=unmodeled_here, unmodeled_transitive=unmodeled_transitive,
                  mxcsr_guard_sites=mxcsr_guard_sites, isa=isa)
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


def expansion_diff(baseline, candidate, baseline_version=None, candidate_version=None, *,
                   baseline_sha=None, candidate_sha=None, cached_states=None, target_name=None,
                   require_byte_parity=False):
    """Compare two indexes under opt-in --audit-lifter-expansion mode.

    Matches indirect sites semantically by (owner, kind, source) across pure IR
    block-ID shifts without silently forgiving any real lost exhaustive site,
    changed target set, ambiguous sibling mismatch, or open->exhaustive promotion.
    """
    want_base = INDEX_VERSION if baseline_version is None else baseline_version
    want_cand = INDEX_VERSION if candidate_version is None else candidate_version
    if baseline_sha is None:
        baseline_sha = sha256(baseline)
    if candidate_sha is None:
        candidate_sha = sha256(candidate)
    if baseline_sha == candidate_sha and want_base == want_cand:
        audit_keys = ('unmodeled_here', 'unmodeled_transitive', 'mxcsr_guard_sites', 'isa')
        if cached_states is not None and all(k in cached_states for k in audit_keys):
            require(cached_states.get('version') == want_cand,
                    f'{candidate}: cached baseline version {cached_states.get("version")!r} != V{want_cand}')
            states = dict(cached_states)
        else:
            states = inventory(candidate, want_cand)[0]
        return {
            'baseline': states, 'candidate': states, 'byte_identical': True,
            'non_x86_parity_ok': True, 'hard_soundness_ok': True,
            'lost_exhaustive': 0, 'exhaustive_target_changes': 0,
            'block_id_shifted_exhaustive': 0, 'added_exhaustive': 0,
            'open_to_exhaustive': 0, 'corroborated_to_exhaustive': 0,
            'ambiguous_siblings': 0, 'lost_machine_return_sites': 0,
            'lost_machine_returns': 0, 'machine_returns_delta': 0,
            'unmodeled_here_delta': 0, 'unmodeled_transitive_delta': 0,
            'mxcsr_guard_sites_delta': 0, 'failures_delta': 0,
            'truncation_delta': 0, 'issues': [], 'details': {},
        }
    old, before, old_returns, old_counts, old_failed, old_trunc = inventory(baseline, want_base)
    new, after, new_returns, new_counts, new_failed, new_trunc = inventory(candidate, want_cand)
    require(old['image_sha1'] == new['image_sha1'], 'paired indexes describe different images')
    non_x86 = require_byte_parity or old.get('isa') != 'x86' or new.get('isa') != 'x86'
    issues = []
    if old.get('isa') != new.get('isa'):
        issues.append(f"{target_name or candidate}: ISA changed {old.get('isa')!r} -> {new.get('isa')!r}")
    if non_x86:
        issues.append(f'{target_name or candidate}: non-x86 target changed SHA-256 ({baseline_sha[:12]} -> {candidate_sha[:12]})')

    # Group indirect sites semantically by (owner, kind, source) while preserving
    # canonical sibling multiplicity.
    def group(sites):
        grouped = {}
        for (owner, block, kind, source), (state, targets, details_json) in sites.items():
            grouped.setdefault((owner, kind, source), []).append((block, state, targets, details_json))
        return grouped

    old_groups = group(before)
    new_groups = group(after)
    lost_exhaustive = []
    target_changes = []
    shifted_exhaustive = 0
    added_exhaustive = []
    open_to_exhaustive = []
    corroborated_to_exhaustive = []
    ambiguous_siblings = []
    residual_by_ok = {}

    def note_residual(owner, kind, source, *, is_old, count):
        if count <= 0:
            return
        bucket = residual_by_ok.setdefault((owner, kind), [set(), set()])
        bucket[0 if is_old else 1].add(source is None)

    for sem_key in sorted(set(old_groups) | set(new_groups), key=lambda k: (k[0], k[1], k[2] or (-1, -1))):
        old_list = old_groups.get(sem_key, [])
        new_list = new_groups.get(sem_key, [])
        if len(old_list) == 1 and len(new_list) == 1:
            ob, os_, ot, _ = old_list[0]
            nb, ns, nt, _ = new_list[0]
            if os_ == 'exhaustive':
                if ns != 'exhaustive':
                    lost_exhaustive.append({'key': list(sem_key), 'old_block': ob, 'new_block': nb, 'new_state': ns})
                elif ot != nt:
                    target_changes.append({
                        'key': list(sem_key), 'old_block': ob, 'new_block': nb,
                        'lost_targets': [list(t) for t in sorted(ot - nt)],
                        'added_targets': [list(t) for t in sorted(nt - ot)],
                    })
                elif ob != nb:
                    shifted_exhaustive += 1
            elif os_ == 'open' and ns == 'exhaustive':
                open_to_exhaustive.append({'key': list(sem_key), 'old_block': ob, 'new_block': nb})
            elif os_ == 'corroborated' and ns == 'exhaustive':
                corroborated_to_exhaustive.append({'key': list(sem_key), 'old_block': ob, 'new_block': nb})
            continue

        # Multi-sibling or changed-multiplicity groups: match exact (block, state, targets)
        # first, then pair conflicting shared non-None block IDs directly (so two same-PC
        # siblings swapping Exhaustive/Open at unchanged block IDs never cancel), then match
        # pure block-ID permutations by (state, targets) across disjoint block IDs.
        rem_old = Counter((b, s, t) for b, s, t, _ in old_list)
        rem_new = Counter((b, s, t) for b, s, t, _ in new_list)
        exact = rem_old & rem_new
        rem_old -= exact
        rem_new -= exact

        old_by_b = {b: (s, t) for (b, s, t) in rem_old if b is not None}
        new_by_b = {b: (s, t) for (b, s, t) in rem_new if b is not None}
        shared_blocks = sorted(set(old_by_b) & set(new_by_b))
        for b in shared_blocks:
            os_, ot = old_by_b[b]
            ns, nt = new_by_b[b]
            del rem_old[(b, os_, ot)]
            del rem_new[(b, ns, nt)]
            if os_ == 'exhaustive':
                if ns != 'exhaustive':
                    lost_exhaustive.append({'key': list(sem_key), 'old_block': b, 'new_block': b, 'new_state': ns})
                elif ot != nt:
                    target_changes.append({
                        'key': list(sem_key), 'old_block': b, 'new_block': b,
                        'lost_targets': [list(t) for t in sorted(ot - nt)],
                        'added_targets': [list(t) for t in sorted(nt - ot)],
                    })
            elif os_ == 'open' and ns == 'exhaustive':
                open_to_exhaustive.append({'key': list(sem_key), 'old_block': b, 'new_block': b})
            elif os_ == 'corroborated' and ns == 'exhaustive':
                corroborated_to_exhaustive.append({'key': list(sem_key), 'old_block': b, 'new_block': b})
            else:
                ambiguous_siblings.append({
                    'key': list(sem_key),
                    'old_block': b, 'new_block': b,
                    'old_state': os_, 'new_state': ns,
                    'old_multiplicity': len(old_list), 'new_multiplicity': len(new_list),
                })

        # Reject ambiguous contractions/expansions where multiplicity changed and we
        # had to pair remaining rows without a shared block-ID correspondence
        # (e.g. old {Exhaustive(T), Open} vs new {Exhaustive(T)} at disjoint blocks).
        if len(old_list) != len(new_list) and rem_old and rem_new:
            ambiguous_siblings.append({
                'key': list(sem_key),
                'old_multiplicity': len(old_list),
                'new_multiplicity': len(new_list),
                'unmatched_old': [{'block': b, 'state': s, 'targets': len(t), 'count': n} for (b, s, t), n in rem_old.items()],
                'unmatched_new': [{'block': b, 'state': s, 'targets': len(t), 'count': n} for (b, s, t), n in rem_new.items()],
            })
            continue

        old_st = Counter((s, t) for (_b, s, t), n in rem_old.items() for _ in range(n))
        new_st = Counter((s, t) for (_b, s, t), n in rem_new.items() for _ in range(n))
        perm = old_st & new_st
        for (s, _t), n in perm.items():
            if s == 'exhaustive':
                shifted_exhaustive += n
        old_st -= perm
        new_st -= perm
        if not old_st and not new_st:
            continue
        if old_st and new_st and (len(old_list) > 1 or len(new_list) > 1):
            ambiguous_siblings.append({
                'key': list(sem_key),
                'old_multiplicity': len(old_list),
                'new_multiplicity': len(new_list),
                'unmatched_old': [{'state': s, 'targets': len(t), 'count': n} for (s, t), n in old_st.items()],
                'unmatched_new': [{'state': s, 'targets': len(t), 'count': n} for (s, t), n in new_st.items()],
            })
        else:
            for (s, _t), n in old_st.items():
                note_residual(sem_key[0], sem_key[1], sem_key[2], is_old=True, count=n)
                if s == 'exhaustive':
                    for _ in range(n):
                        lost_exhaustive.append({'key': list(sem_key), 'old_multiplicity': len(old_list), 'new_multiplicity': len(new_list)})
            for (s, _t), n in new_st.items():
                note_residual(sem_key[0], sem_key[1], sem_key[2], is_old=False, count=n)
                if s == 'exhaustive':
                    for _ in range(n):
                        added_exhaustive.append({'key': list(sem_key), 'old_multiplicity': len(old_list), 'new_multiplicity': len(new_list)})

    # Catch missing-source transitions at identical non-None blocks (even if the
    # old unsourced record is matched elsewhere via block renumbering).
    def by_block(sites):
        mapped = {}
        for (owner, block, kind, source), (state, targets, _details) in sites.items():
            if block is not None:
                mapped.setdefault((owner, block, kind), []).append((source, state, targets))
        return mapped

    old_blocks = by_block(before)
    new_blocks = by_block(after)
    for bkey in sorted(set(old_blocks) & set(new_blocks)):
        old_srcs = {src for src, _s, _t in old_blocks[bkey]}
        new_srcs = {src for src, _s, _t in new_blocks[bkey]}
        if old_srcs != new_srcs and (None in old_srcs or None in new_srcs):
            ambiguous_siblings.append({
                'key': [list(bkey[0]), bkey[2], None],
                'block': bkey[1],
                'reason': 'shared_block_source_transition',
            })

    # Catch missing-source transitions (same block or renumbered block) ONLY across
    # residual unmatched sites so legitimate pure block renumbering passes cleanly.
    for (owner, kind), (old_none_flags, new_none_flags) in sorted(residual_by_ok.items()):
        if (True in old_none_flags and False in new_none_flags) or (True in new_none_flags and False in old_none_flags):
            ambiguous_siblings.append({
                'key': [list(owner), kind, None],
                'reason': 'ambiguous_source_transition',
            })

    missing = old_returns - new_returns
    fewer = old_counts - new_counts
    failures_delta = len(new_failed) - len(old_failed)
    trunc_delta = len(new_trunc) - len(old_trunc)
    new_failures = sorted(new_failed - old_failed)
    new_truncs = sorted(new_trunc - old_trunc)
    if lost_exhaustive:
        issues.append(f'lost_exhaustive={len(lost_exhaustive)}')
    if target_changes:
        issues.append(f'exhaustive_target_changes={len(target_changes)}')
    if open_to_exhaustive:
        issues.append(f'open_to_exhaustive={len(open_to_exhaustive)}')
    if corroborated_to_exhaustive:
        issues.append(f'corroborated_to_exhaustive={len(corroborated_to_exhaustive)}')
    if ambiguous_siblings:
        issues.append(f'ambiguous_siblings={len(ambiguous_siblings)}')
    if new_failures:
        issues.append(f'new_failures={len(new_failures)}')
    if new_truncs:
        issues.append(f'new_delegation_truncated={len(new_truncs)}')
    if old_counts.keys() != new_counts.keys():
        issues.append('changed_function_entries')

    hard_ok = not issues
    return {
        'baseline': old, 'candidate': new, 'byte_identical': False,
        'non_x86_parity_ok': not non_x86, 'hard_soundness_ok': hard_ok,
        'lost_exhaustive': len(lost_exhaustive),
        'exhaustive_target_changes': len(target_changes),
        'block_id_shifted_exhaustive': shifted_exhaustive,
        'added_exhaustive': len(added_exhaustive),
        'open_to_exhaustive': len(open_to_exhaustive),
        'corroborated_to_exhaustive': len(corroborated_to_exhaustive),
        'ambiguous_siblings': len(ambiguous_siblings),
        'lost_machine_return_sites': missing.total(),
        'lost_machine_returns': fewer.total(),
        'machine_returns_delta': new['machine_returns'] - old['machine_returns'],
        'unmodeled_here_delta': new['unmodeled_here'] - old['unmodeled_here'],
        'unmodeled_transitive_delta': new['unmodeled_transitive'] - old['unmodeled_transitive'],
        'mxcsr_guard_sites_delta': new['mxcsr_guard_sites'] - old['mxcsr_guard_sites'],
        'failures_delta': failures_delta,
        'truncation_delta': trunc_delta,
        'issues': issues,
        'details': {
            'lost_exhaustive': lost_exhaustive[:20],
            'exhaustive_target_changes': target_changes[:20],
            'open_to_exhaustive': open_to_exhaustive[:20],
            'corroborated_to_exhaustive': corroborated_to_exhaustive[:20],
            'ambiguous_siblings': ambiguous_siblings[:20],
            'lost_machine_return_sites': [[list(owner), list(pc), count] for (owner, pc), count in sorted(missing.items())[:20]],
            'new_failures': [list(e) for e in new_failures[:20]],
            'new_delegation_truncated': [list(e) for e in new_truncs[:20]],
        },
    }


def soundness(baseline, candidate, baseline_version=None, candidate_version=None, *,
              baseline_sha=None, candidate_sha=None, cached_states=None):
    want_base = INDEX_VERSION if baseline_version is None else baseline_version
    want_cand = INDEX_VERSION if candidate_version is None else candidate_version
    if baseline_sha is None:
        baseline_sha = sha256(baseline)
    if candidate_sha is None:
        candidate_sha = sha256(candidate)
    if baseline_sha == candidate_sha and want_base == want_cand:
        audit_keys = ('unmodeled_here', 'unmodeled_transitive', 'mxcsr_guard_sites', 'isa')
        if cached_states is not None and all(k in cached_states for k in audit_keys):
            require(cached_states.get('version') == want_cand,
                    f'{candidate}: cached baseline version {cached_states.get("version")!r} != V{want_cand}')
            states = dict(cached_states)
        else:
            states = inventory(candidate, want_cand)[0]
        return {'baseline': states, 'candidate': states, 'lost_exhaustive': 0, 'open_to_exhaustive': 0,
                'lost_machine_return_sites': 0, 'lost_machine_returns': 0, 'byte_identical': True}
    old, before, old_returns, old_counts, old_failed, old_trunc = inventory(baseline, want_base)
    new, after, new_returns, new_counts, new_failed, new_trunc = inventory(candidate, want_cand)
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


def input_fingerprint(args, sm64_info):
    """Identify the exact benchmark inputs and matrix options so cached baseline V34 archives never go stale."""
    entries = {
        'matrix_version': 1,
        'dry_run': bool(args.dry_run),
        'jobs': int(args.jobs),
        'sm64_entries_sha256': sm64_info['entries_sha256'],
        'sm64_sha1': sm64_info['sha1'],
    }
    paths = []
    for name in TINY if args.dry_run else ELFS:
        paths.append(('elf:' + name, args.elf_dir / f'{name}.elf'))
    if not args.dry_run:
        paths.append(('emerald:rom', args.emerald / 'pokeemerald.gba'))
        paths.append(('emerald:elf', args.emerald / 'pokeemerald.elf'))
        for name in ('zlib1', 'sqlite3', 'fmod', 'libcocos2d', 'libExtensions'):
            paths.append(('pe:' + name, args.pe_dir / f'{name}.dll'))
        paths.append(('pe:GeometryDash', args.pe_dir / 'GeometryDash.exe'))
    for key, path in paths:
        if path.is_file():
            entries[key] = sha256(path)
    return hashlib.sha256(json.dumps(entries, sort_keys=True).encode('utf-8')).hexdigest()


CACHE_OWNER_MARKER = 'cert_round_cache_v1'


def _read_cache_manifest(cache_dir):
    manifest_path = cache_dir / 'manifest.json'
    if not manifest_path.is_file():
        return None
    try:
        manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    except (OSError, json.JSONDecodeError):
        return None
    if not isinstance(manifest, dict) or manifest.get('format') != CACHE_OWNER_MARKER:
        return None
    return manifest


def _validate_cache_dir_ownership(cache_dir):
    require(not cache_dir.is_symlink(), f'cache path {cache_dir} must not be a symlink')
    if not cache_dir.exists():
        return
    require(cache_dir.is_dir(), f'cache path {cache_dir} exists and is not a directory')
    lock_path = cache_dir / '.cache.lock'
    if lock_path.exists() or lock_path.is_symlink():
        require(stat.S_ISREG(os.lstat(lock_path).st_mode), f'cache lock {lock_path} must be a regular file')
    if not any(p.name != '.cache.lock' for p in cache_dir.iterdir()):
        return
    require(_read_cache_manifest(cache_dir) is not None,
            f'refusing to modify nonempty directory {cache_dir} without a {CACHE_OWNER_MARKER} manifest')


def _cache_identity_mismatch(manifest, binary_sha, version, inputs_sha):
    reasons = []
    if manifest.get('binary_sha256') != binary_sha:
        reasons.append(f"binary_sha256 {manifest.get('binary_sha256')!r} != {binary_sha!r}")
    if manifest.get('index_version') != version:
        reasons.append(f"index_version {manifest.get('index_version')!r} != {version!r}")
    if manifest.get('inputs_sha256') != inputs_sha:
        reasons.append(f"inputs_sha256 {manifest.get('inputs_sha256')!r} != {inputs_sha!r}")
    return ', '.join(reasons)


def _guard_existing_cache(cache_dir, label, binary_sha, version, inputs_sha, allow_replace):
    manifest = _read_cache_manifest(cache_dir)
    if manifest is None or allow_replace:
        return
    reason = _cache_identity_mismatch(manifest, binary_sha, version, inputs_sha)
    require(not reason,
            f'refusing to overwrite {label} {cache_dir} ({reason}); '
            'use a fresh directory or pass --allow-cache-replace')


def _prepare_cache_dirs(baseline_cache, save_candidate_cache, baseline_sha256, baseline_version,
                        candidate_sha256, inputs_sha, allow_cache_replace):
    if baseline_cache and save_candidate_cache:
        require(baseline_cache.resolve() != save_candidate_cache.resolve(),
                f'--baseline-cache and --save-candidate-cache must be distinct directories ({baseline_cache})')
    if baseline_cache:
        _validate_cache_dir_ownership(baseline_cache)
        _guard_existing_cache(baseline_cache, '--baseline-cache', baseline_sha256,
                              baseline_version, inputs_sha, allow_cache_replace)
    if save_candidate_cache:
        _validate_cache_dir_ownership(save_candidate_cache)
        _guard_existing_cache(save_candidate_cache, '--save-candidate-cache', candidate_sha256,
                              INDEX_VERSION, inputs_sha, allow_cache_replace)


def load_baseline_cache(cache_dir, binary_sha, version, inputs_sha, target_names):
    manifest = _read_cache_manifest(cache_dir)
    if (manifest is None
            or manifest.get('binary_sha256') != binary_sha
            or manifest.get('index_version') != version
            or manifest.get('inputs_sha256') != inputs_sha):
        return None
    gen_name = manifest.get('generation')
    if not isinstance(gen_name, str) or not gen_name or '/' in gen_name or '\\' in gen_name or gen_name in ('.', '..'):
        return None
    gen_dir = cache_dir / 'generations' / gen_name
    targets = manifest.get('targets')
    if not isinstance(targets, dict) or not gen_dir.is_dir():
        return None
    loaded = {}
    for name in target_names:
        entry = targets.get(name)
        if not isinstance(entry, dict):
            return None
        meta = entry.get('meta')
        states = entry.get('states')
        if not isinstance(meta, dict) or not isinstance(states, dict) or states.get('version') != version:
            return None
        path = gen_dir / f'{name}.index'
        if not path.is_file():
            return None
        actual_sha = sha256(path)
        expected_sha = entry.get('sha256')
        if actual_sha != expected_sha or meta.get('sha256') != actual_sha:
            return None
        meta_copy = dict(meta)
        meta_copy['sha256'] = actual_sha
        loaded[name] = (path, meta_copy, dict(states))
    return loaded


def _manifest_publish_state_fd(dir_fd):
    fd = -1
    try:
        fd = os.open('manifest.json', os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=dir_fd)
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            return ('unknown', None)
        with os.fdopen(fd, 'r', encoding='utf-8') as stream:
            fd = -1
            manifest = json.load(stream)
    except FileNotFoundError:
        return ('missing', None)
    except (OSError, json.JSONDecodeError):
        return ('unknown', None)
    finally:
        if fd >= 0:
            os.close(fd)
    if not isinstance(manifest, dict):
        return ('unknown', None)
    return ('parsed', manifest)


def _read_cache_manifest_fd(dir_fd):
    state, manifest = _manifest_publish_state_fd(dir_fd)
    if state != 'parsed' or manifest.get('format') != CACHE_OWNER_MARKER:
        return None
    return manifest


def _validate_cache_dir_ownership_fd(dir_fd, cache_dir):
    try:
        lock_st = os.stat('.cache.lock', dir_fd=dir_fd, follow_symlinks=False)
    except FileNotFoundError:
        pass
    else:
        require(stat.S_ISREG(lock_st.st_mode), f'cache lock {cache_dir / ".cache.lock"} must be a regular file')
    if not any(name != '.cache.lock' for name in os.listdir(dir_fd)):
        return
    require(_read_cache_manifest_fd(dir_fd) is not None,
            f'refusing to modify nonempty directory {cache_dir} without a {CACHE_OWNER_MARKER} manifest')


def _guard_existing_cache_fd(dir_fd, cache_dir, label, binary_sha, version, inputs_sha, allow_replace,
                             *, create_only=False):
    manifest = _read_cache_manifest_fd(dir_fd)
    if manifest is None:
        return
    if create_only:
        raise ValueError(f'refusing to overwrite existing {label} {cache_dir} in create-only mode')
    if allow_replace:
        return
    reason = _cache_identity_mismatch(manifest, binary_sha, version, inputs_sha)
    require(not reason,
            f'refusing to overwrite {label} {cache_dir} ({reason}); '
            'use a fresh directory or pass --allow-cache-replace')


def write_baseline_cache(cache_dir, binary_sha, version, inputs_sha, entries, *,
                         allow_replace=False, create_only=False):
    """Publish an immutable cache generation behind an exclusive dir-fd-pinned lock and atomic replace."""
    require(not cache_dir.is_symlink(), f'cache path {cache_dir} must not be a symlink')
    if cache_dir.exists():
        require(cache_dir.is_dir(), f'cache path {cache_dir} exists and is not a directory')
    cache_dir.mkdir(parents=True, exist_ok=True)
    dir_fd = os.open(cache_dir, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    lock_fd = -1
    gens_fd = -1
    gen_fd = -1
    try:
        try:
            lock_fd = os.open(
                '.cache.lock',
                os.O_CREAT | os.O_WRONLY | os.O_NOFOLLOW | os.O_NONBLOCK,
                0o600,
                dir_fd=dir_fd,
            )
        except OSError as err:
            if err.errno in (errno.ENXIO, errno.ELOOP):
                raise ValueError(f'cache lock {cache_dir / ".cache.lock"} must be a regular file') from err
            raise
        if not stat.S_ISREG(os.fstat(lock_fd).st_mode):
            raise ValueError(f'cache lock {cache_dir / ".cache.lock"} must be a regular file')
        fcntl.flock(lock_fd, fcntl.LOCK_EX)
        try:
            _validate_cache_dir_ownership_fd(dir_fd, cache_dir)
            _guard_existing_cache_fd(dir_fd, cache_dir, 'cache', binary_sha, version, inputs_sha,
                                     allow_replace, create_only=create_only)
            try:
                os.mkdir('generations', dir_fd=dir_fd)
            except FileExistsError:
                pass
            gens_fd = os.open('generations', os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=dir_fd)
            gen_name = f'{binary_sha[:12]}-{inputs_sha[:12]}-{os.getpid()}-{int(time.time() * 1000)}'
            gen_created = False
            os.mkdir(gen_name, dir_fd=gens_fd)
            gen_created = True
            gen_fd = os.open(gen_name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=gens_fd)
            tmp_name = f'.manifest.tmp-{os.getpid()}'
            tmp_created = False
            publish_attempted = False
            copied_files = []
            try:
                targets = {}
                for name, (src_path, meta, states) in entries.items():
                    file_name = f'{name}.index'
                    digest = hashlib.sha256()
                    with Path(src_path).open('rb') as src_file:
                        dst_fd = os.open(file_name, os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_NOFOLLOW,
                                         0o644, dir_fd=gen_fd)
                        copied_files.append(file_name)
                        with os.fdopen(dst_fd, 'wb') as dst_file:
                            while chunk := src_file.read(1 << 20):
                                dst_file.write(chunk)
                                digest.update(chunk)
                    actual_sha = digest.hexdigest()
                    meta_copy = dict(meta)
                    meta_copy['sha256'] = actual_sha
                    targets[name] = {'sha256': actual_sha, 'meta': meta_copy, 'states': dict(states)}
                manifest = {
                    'format': CACHE_OWNER_MARKER,
                    'generation': gen_name,
                    'binary_sha256': binary_sha,
                    'index_version': version,
                    'inputs_sha256': inputs_sha,
                    'targets': targets,
                }
                payload = (json.dumps(manifest, indent=2) + '\n').encode('utf-8')
                tmp_fd = os.open(tmp_name, os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_NOFOLLOW, 0o644, dir_fd=dir_fd)
                tmp_created = True
                with os.fdopen(tmp_fd, 'wb') as tmp_file:
                    tmp_file.write(payload)
                publish_attempted = True
                if create_only:
                    try:
                        os.link(tmp_name, 'manifest.json', src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                    except FileExistsError as err:
                        raise ValueError(f'refusing to overwrite existing cache {cache_dir} in create-only mode') from err
                    os.unlink(tmp_name, dir_fd=dir_fd)
                else:
                    os.replace(tmp_name, 'manifest.json', src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                tmp_created = False
            except BaseException:
                if tmp_created:
                    try:
                        os.unlink(tmp_name, dir_fd=dir_fd)
                    except OSError:
                        pass
                # Once publication was attempted, delete the generation only when the
                # manifest is unambiguously missing or references another generation.
                # Unknown/unreadable readback errors preserve the generation to avoid
                # deleting indexes referenced by a committed manifest.
                safe_to_delete = not publish_attempted
                if publish_attempted:
                    state, published = _manifest_publish_state_fd(dir_fd)
                    safe_to_delete = (
                        state == 'missing'
                        or (state == 'parsed' and published.get('generation') != gen_name)
                    )
                if safe_to_delete:
                    for file_name in copied_files:
                        try:
                            os.unlink(file_name, dir_fd=gen_fd)
                        except OSError:
                            pass
                    if gen_fd >= 0:
                        os.close(gen_fd)
                        gen_fd = -1
                    if gen_created:
                        try:
                            os.rmdir(gen_name, dir_fd=gens_fd)
                        except OSError:
                            pass
                raise
        finally:
            fcntl.flock(lock_fd, fcntl.LOCK_UN)
    finally:
        if gen_fd >= 0:
            os.close(gen_fd)
        if gens_fd >= 0:
            os.close(gens_fd)
        if lock_fd >= 0:
            os.close(lock_fd)
        os.close(dir_fd)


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
    lines.extend(['', f"B.2 flags: reuse_b1_j12={summary.get('reuse_b1_j12', False)}; "
                  f"baseline_cache_hit={summary.get('baseline_cache_hit', False)}; "
                  f"skip_cold_warm={summary.get('skip_cold_warm', False)}."])
    def b2_row(r):
        if r.get('cold') is None or r.get('warm') is None:
            return [r['baseline']['seconds'], r['candidate']['seconds'], r['baseline']['bytes'],
                    r['candidate']['bytes'], 'n/a', 'n/a', 'n/a', 'n/a']
        return [r['baseline']['seconds'], r['candidate']['seconds'], r['baseline']['bytes'], r['candidate']['bytes'],
                r['cold']['seconds'], r['warm']['seconds'], r['warm']['reused_sccs'], r['warm']['misses']]

    table('B.2 Paired runs and byte-identical replay', 'Baseline s | Candidate s | Baseline B | Candidate B | Cold s | Warm s | Reused | Misses',
          ((name, b2_row(r)) for name, r in summary['b2'].items()))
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
    if summary.get('audit_lifter_expansion'):
        table(
            'Lifter-expansion audit deltas (baseline → candidate)',
            'Exact SHA | unm_here | unm_trans | MXCSR | Shifted ex. | Added ex. | Lost ex. | Target chg | Ambig. | Ret Δ (lost PCs) | Fail/Trunc Δ | OK',
            ((name, [
                s.get('byte_identical', False),
                f"{s['baseline'].get('unmodeled_here', 0)} → {s['candidate'].get('unmodeled_here', 0)}",
                f"{s['baseline'].get('unmodeled_transitive', 0)} → {s['candidate'].get('unmodeled_transitive', 0)}",
                f"{s['baseline'].get('mxcsr_guard_sites', 0)} → {s['candidate'].get('mxcsr_guard_sites', 0)}",
                s.get('block_id_shifted_exhaustive', 0),
                s.get('added_exhaustive', 0),
                s.get('lost_exhaustive', 0),
                s.get('exhaustive_target_changes', 0),
                s.get('ambiguous_siblings', 0),
                f"{s.get('machine_returns_delta', 0):+d} ({s.get('lost_machine_return_sites', 0)})",
                f"{s.get('failures_delta', 0):+d}/{s.get('truncation_delta', 0):+d}",
                s.get('hard_soundness_ok', True),
            ])
             for name, r in summary['b2'].items() for s in [r['soundness']]))
        if summary.get('expansion_issues'):
            lines.extend(['', '## Expansion-audit hard failures', ''])
            lines.extend(f'- {item}' for item in summary['expansion_issues'])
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
    sm64_info = sm64_project(args.sm64, project)
    inputs_sha = input_fingerprint(args, sm64_info) if (args.baseline_cache or args.save_candidate_cache) else None
    b1_mode = 'full-serial (j1==j12 all)' if args.full_serial else 'fast (j4==j12 giants, parallel waves)'
    baseline_sha256 = sha256(args.baseline)
    candidate_sha256 = sha256(args.candidate)
    targets = list(matrix(args, project))
    _prepare_cache_dirs(args.baseline_cache, args.save_candidate_cache, baseline_sha256,
                        args.baseline_version, candidate_sha256, inputs_sha, args.allow_cache_replace)
    cached_baseline = (load_baseline_cache(args.baseline_cache, baseline_sha256, args.baseline_version,
                                           inputs_sha, [t[0] for t in targets])
                       if args.baseline_cache else None)
    summary = dict(status='running', mode='dry-run' if args.dry_run else 'full', jobs=args.jobs,
                   audit_lifter_expansion=bool(args.audit_lifter_expansion),
                   skip_b1=args.skip_b1, skip_cold_warm=args.skip_cold_warm,
                   reuse_b1_j12=(not args.skip_b1 and args.jobs == 12),
                   baseline_cache_hit=(cached_baseline is not None),
                   full_serial=args.full_serial, b1_mode=b1_mode,
                   sm64=sm64_info,
                   baseline_sha256=baseline_sha256, candidate_sha256=candidate_sha256, b1={}, b2={}, b3={},
                   expansion_issues=[])
    save(out, summary)
    baseline, candidate, serial = {}, {}, {}
    b1_j12 = {}
    baseline_cache_entries = {}
    candidate_cache_entries = {}
    try:
        if not args.skip_b1:
            b1_start = time.perf_counter()
            if args.full_serial:
                for target in targets:
                    name, flags, _ = target
                    left_j = left_jobs_for(name, True)
                    print(f'B.1 {name} (j{left_j}==j12)', flush=True)
                    first, left = build(args.candidate, target, out / f'j{left_j}', left_j, serial)
                    second, j12 = build(args.candidate, target, out / 'j12', 12, serial)
                    require(left['sha256'] == j12['sha256'], f'{name}: j{left_j} != j12')
                    serial[name] = first
                    b1_j12[name] = (second, j12)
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
                    second, j12 = build(args.candidate, target, out / 'j12', 12, dep_links)
                    require(left['sha256'] == j12['sha256'], f'{name}: j{left_j} != j12')
                    return name, flags[0], first, second, dict(left_jobs=left_j, left=left, j12=j12, identical=True)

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
                        for name, kind, first, second, record in sorted(results, key=lambda item: order[item[0]]):
                            serial[name] = first
                            b1_j12[name] = (second, record['j12'])
                            if args.nonpe_out and kind != 'pe':
                                shutil.copyfile(first, args.nonpe_out / f'{name}.index')
                            summary['b1'][name] = record
                        save(out, summary)
            summary['b1_wall_seconds'] = round(time.perf_counter() - b1_start, 3)
            save(out, summary)
        for target in targets:
            name, flags, _ = target
            print('B.2', name, flush=True)
            cached_states = None
            if cached_baseline is not None:
                baseline[name], a, cached_states = cached_baseline[name]
            else:
                baseline[name], a = build(args.baseline, target, out / 'baseline', args.jobs, baseline, baseline=True)
            if name in b1_j12 and args.jobs == 12:
                candidate[name], b = b1_j12[name]
            else:
                candidate[name], b = build(args.candidate, target, out / 'candidate', args.jobs, candidate)
            if args.audit_lifter_expansion:
                check = expansion_diff(
                    baseline[name], candidate[name], args.baseline_version,
                    baseline_sha=a['sha256'], candidate_sha=b['sha256'], cached_states=cached_states,
                    target_name=name, require_byte_parity=(flags[0] in ('inspect', 'n64')),
                )
                if not check['hard_soundness_ok']:
                    summary['expansion_issues'].append(f"{name}: {', '.join(check['issues'])}")
            else:
                check = soundness(
                    baseline[name], candidate[name], args.baseline_version,
                    baseline_sha=a['sha256'], candidate_sha=b['sha256'], cached_states=cached_states,
                )
            if args.baseline_cache and cached_baseline is None:
                baseline_cache_entries[name] = (baseline[name], a, check['baseline'])
            if args.save_candidate_cache:
                candidate_cache_entries[name] = (candidate[name], b, check['candidate'])
            if args.skip_cold_warm:
                cold, warm = None, None
                replay_identical = None
            else:
                archive, cold = build(args.candidate, target, out / 'cold', args.jobs, candidate, reusable=True)
                _, warm = build(args.candidate, target, out / 'warm', args.jobs, candidate, reusable=True, reuse=archive)
                replay_ok = (cold['reused_sccs'] == 0 and warm['reused_sccs'] == cold['reanalyzed_sccs'] > 0
                             and warm['misses'] == warm['reanalyzed_sccs'] == 0 and cold['sha256'] == warm['sha256'])
                if args.audit_lifter_expansion:
                    replay_identical = replay_ok
                    if not replay_ok:
                        summary['expansion_issues'].append(f'{name}: cold/warm replay mismatch or misses')
                else:
                    require(cold['reused_sccs'] == 0 and warm['reused_sccs'] == cold['reanalyzed_sccs'] > 0
                            and warm['misses'] == warm['reanalyzed_sccs'] == 0, f'{name}: incomplete replay: {warm}')
                    require(cold['sha256'] == warm['sha256'], f'{name}: cold != warm')
                    replay_identical = True
            summary['b2'][name] = dict(baseline=a, candidate=b, cold=cold, warm=warm, identical=replay_identical, soundness=check)
            save(out, summary)
        for name in TINY if args.dry_run else TRACE:
            print('B.3', name, flush=True)
            if args.audit_lifter_expansion:
                try:
                    summary['b3'][name] = trace_audit(args, name, candidate[name])
                except (OSError, ValueError, KeyError, TypeError, EOFError) as err:
                    summary['b3'][name] = {'error': str(err), 'matched_closed': 0, 'matched_corroborated': 0,
                                           'newly_witnessed_open': 0, 'ambiguous': 0, 'discrepancies': 1}
                    summary['expansion_issues'].append(f'trace {name}: {err}')
            else:
                summary['b3'][name] = trace_audit(args, name, candidate[name])
            save(out, summary)
    except (OSError, ValueError, KeyError, TypeError, EOFError) as error:
        summary.update(status='failed', error=str(error))
        save(out, summary)
        raise
    if args.audit_lifter_expansion and summary['expansion_issues']:
        summary.update(status='failed', error='lifter-expansion audit failed hard soundness gates; candidate cache NOT saved')
        save(out, summary)
        if args.baseline_cache and cached_baseline is None and _read_cache_manifest(args.baseline_cache) is None:
            try:
                write_baseline_cache(args.baseline_cache, baseline_sha256, args.baseline_version, inputs_sha,
                                     baseline_cache_entries, allow_replace=False, create_only=True)
            except ValueError as err:
                if 'create-only' not in str(err):
                    raise
        raise ValueError(summary['error'])
    if args.baseline_cache and cached_baseline is None:
        write_baseline_cache(args.baseline_cache, baseline_sha256, args.baseline_version, inputs_sha,
                             baseline_cache_entries, allow_replace=args.allow_cache_replace)
    if args.save_candidate_cache:
        write_baseline_cache(args.save_candidate_cache, candidate_sha256, INDEX_VERSION, inputs_sha,
                             candidate_cache_entries, allow_replace=args.allow_cache_replace)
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
    parser.add_argument('--skip-cold-warm', action='store_true', help='skip B.2 cold/warm SCC replay (Tier 1 runtime/CLI rounds)')
    parser.add_argument('--audit-lifter-expansion', action='store_true',
                        help='opt-in ISA-expansion audit mode: run all targets, match block-ID shifts semantically, enforce exact non-x86 parity, and refuse cache save on soundness failures')
    parser.add_argument('--baseline-cache', type=Path, help='reuse/populate verified baseline V34 archive cache directory')
    parser.add_argument('--save-candidate-cache', type=Path, help='save passed candidate V34 archives as baseline cache for the next round')
    parser.add_argument('--allow-cache-replace', action='store_true',
                        help='explicitly allow replacing an existing cache manifest whose binary SHA, schema version, or inputs differ')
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
