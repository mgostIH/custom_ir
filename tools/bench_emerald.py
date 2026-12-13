#!/usr/bin/env python3
"""Run exact verify and the division-receipt caller sweep against an ELF/ROM pair.

Example: systemd-run --user --scope -p MemoryMax=8G python3 tools/bench_emerald.py
  --bin /tmp/r7/target/release/custom-ir --checkout ../Github/pokeemerald
  --index /tmp/r7/emerald.index --out /tmp/r7/verify-suite
The index must have been built from this ROM. --limit-callers is a smoke run,
never a full-sweep number. Each output directory is new; runs are serial.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import time

HELPERS = ('__udivsi3', '__divsi3', '__modsi3')


def digest(path: Path, algorithm: str) -> str:
    with path.open('rb') as f:
        return hashlib.file_digest(f, algorithm).hexdigest()


def sweep(binary, checkout, receipts, callers):
    """A guarded replacement is an application even if its fallback is reachable."""
    applied = dict.fromkeys(HELPERS, 0)
    guarded = dict.fromkeys(HELPERS, 0)
    refused, inconclusive = [], []
    for name, (ctx, address) in callers:
        cmd = [binary, 'check', '--real', '--checkout', checkout, '--entry', hex(address | int(ctx == 1)),
               '--private-stack', '--callee-summary', receipts, '--emit-ir', '--format', 'json']
        r = subprocess.run(cmd, capture_output=True, text=True, check=False)
        record = json.loads(r.stdout) if r.stdout else {}
        if record and record.get('format') != 'custom-ir-check-v3':
            raise SystemExit('division sweep requires custom-ir-check-v3 with structured receipt applications')
        if record.get('verdict') not in ('holds', 'unknown', 'refuted'):
            refused.append({'name': name, 'entry': [ctx, address], 'error': record.get('error') or r.stderr})
            continue
        if r.returncode:
            inconclusive.append({'name': name, 'entry': [ctx, address], 'verdict': record['verdict']})
        for event in record['receipt_applications']:
            helper = event['name']
            if helper in applied:
                applied[helper] += 1
                guarded[helper] += event['guarded']
    return {'selected': len(callers), 'applied': applied, 'guarded': guarded,
            'inconclusive_callers': inconclusive, 'refused': refused}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('bin', 'checkout', 'index', 'out'):
        p.add_argument('--' + key, required=True, type=Path)
    p.add_argument('--limit-callers', type=int)
    p.add_argument('--suite-only', action='store_true')
    args = p.parse_args()
    # A bare filename passed to subprocess is looked up on PATH, unlike Path.open.
    args.bin = args.bin.resolve(strict=True)
    if args.limit_callers is not None and args.limit_callers < 0:
        p.error('--limit-callers must be nonnegative')
    # Scope the complete process tree once (not each caller or solver process).
    cgroup = Path('/sys/fs/cgroup') / Path('/proc/self/cgroup').read_text().split('::', 1)[1].strip().lstrip('/')
    if not any((d / 'memory.max').is_file() and (v := (d / 'memory.max').read_text().strip()).isdigit() and int(v) <= 8 << 30 for d in (cgroup, *cgroup.parents)):
        p.error('run under systemd-run --user --scope -p MemoryMax=8G')
    if not args.suite_only:
        help_text = subprocess.run([args.bin, 'check', '--help'], capture_output=True, text=True, check=True).stdout
        if 'custom-ir-check-v3' not in help_text:
            p.error('--bin must emit custom-ir-check-v3 receipt events (older binaries cannot be counted)')
    image = digest(args.checkout / 'pokeemerald.gba', 'sha1')
    with gzip.open(args.index, 'rt') as f:
        hdr = json.loads(next(f))
        if hdr.get('version') != 21:
            p.error(f"unsupported index version {hdr.get('version')} (expected 21)")
        contract = hdr['header']['semantic_contract']
        if contract['sha1'] != image or contract['isa'] != 'gba':
            p.error('index/image mismatch')
        functions = [r['data'] for row in f if (r := json.loads(row))['kind'] == 'function']
    targets = {tuple(f['entry']) for f in functions if f['name'] in HELPERS}
    if len(targets) != 3:
        p.error('full index must contain the three division helper entries')
    callers = sorted((f['name'], f['entry']) for f in functions if any(e['kind'] in ('direct', 'direct_external') and tuple(e['target']) in targets for e in f.get('calls', [])))
    if not args.suite_only and args.limit_callers is None and (image != 'f3ae088181bf583e55daf962a92bb46f4f1d07b7' or len(callers) != 452):
        p.error('full reference sweep requires the reference ROM and its 452 indexed direct callers; use --limit-callers for subsets')
    args.out.mkdir(parents=True, exist_ok=False)
    runs: list[dict[str, object]] = []
    summary: dict[str, object] = {'binary_sha256': digest(args.bin, 'sha256'), 'rom_sha1': image, 'direct_callers': len(callers), 'limit_callers': args.limit_callers, 'runs': runs}
    def run(label, argv, expected=0):
        start = time.monotonic(); r = subprocess.run([args.bin, *argv], capture_output=True, text=True, check=False)
        row: dict[str, object] = {'name': label, 'args': list(map(str, argv)), 'exit': r.returncode, 'seconds': time.monotonic()-start}
        if r.stdout:
            record = json.loads(r.stdout)
            row['verdict'] = record['verdict']; row['evidence_kind'] = record.get('evidence_kind')
            (args.out / (label + '.json')).write_text(r.stdout)
        if r.stderr: row['stderr'] = r.stderr
        runs.append(row)
        (args.out/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
        return r.returncode == expected
    base = ['verify','--real','--checkout',args.checkout,'--format','json','--require','exact-total','--max-ticks','40000000000']
    ok = True
    for name in ('GetCameraCoords', 'SetCameraCoords', 'SanitizeItemId', 'GetItemHoldEffect', 'CalculateChecksum'):
        ok &= run(name, [*base,'--demo',name,'--max-blocks','100000'])
    if not args.suite_only:
        for variant, opts in [('r0',[]), ('extra',['--extra-results']), ('nonzero',['--extra-results','--entry-range','r1=1:0xffffffff'])]:
            receipts = args.out / ('receipts-' + variant)
            exported = [run(variant+'-'+name, [*base, '--demo', name, '--inductive',
                *(['--entry-range','r0=0:0x1fffffff'] if name == '__modsi3' else ['--invariant','multiplicative',*opts]),
                '--export-summary', receipts]) for name in HELPERS]
            ok &= all(exported)
            if not all(exported): continue
            summary[variant] = sweep(args.bin, args.checkout, receipts, callers[:args.limit_callers])
    (args.out/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
    return int(not ok)


if __name__ == '__main__':
    raise SystemExit(main())
