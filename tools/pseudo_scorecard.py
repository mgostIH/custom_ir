#!/usr/bin/env python3
"""Measure root-only pseudo output and compare the unmodified strict bytes."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def _env_path(name):
    val = os.environ.get(name)
    return Path(val) if val else None


ELF = _env_path('CUSTOM_IR_BENCH_DIR')
PE = _env_path('CUSTOM_IR_PE_DIR')
GBA = _env_path('POKEEMERALD_DIR')
N64 = _env_path('CUSTOM_IR_SM64_ROM')


def targets(bench_dir, pe_dir, emerald_dir, sm64_rom):
    suite = {
        **{f'{image}::{symbol}': ('--elf', bench_dir / f'{image}.elf', '--symbol', symbol)
           for image, symbol in [('obf_medium', 'decode_rolling_string'), ('obf_hard', 'op_add_mba'),
                                 ('c_sys_easy', 'step_global_fsm'), ('abi_hard', 'caller_mixed_abis')]},
        'SetGpuReg_ForcedBlank': ('--real', emerald_dir, '--symbol', 'SetGpuReg_ForcedBlank'),
        **{f'SM64::{pc}': ('--n64', sm64_rom, '--entry', pc) for pc in ('0x80249494', '0x80254f44')},
    }
    if pe_dir is not None:
        suite['sqlite3::sqlite3_strnicmp'] = ('--pe', pe_dir / 'sqlite3.dll', '--symbol', 'sqlite3_strnicmp')
        suite['libcocos2d::CCDirector::sharedDirector'] = (
            '--pe', pe_dir / 'libcocos2d.dll', '--symbol', '?sharedDirector@CCDirector@cocos2d@@SAPEAV12@XZ'
        )
    return suite


# Preserve line boundaries through block comments; quoted previews are one
# token, not code. SSA names, registers and multi-character operators are atoms.
TRIVIA = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"', re.S)
TOKEN = re.compile(r'%\d+|\$?\w+|>>s|>>|<<|->|::|[<>!=]=|\S')
LABEL = re.compile(r'^\s*bb\d+\(([^()]*)\)\s*:', re.M)
COLUMNS = {'lines': 'Lines', 'tokens': 'Tokens', 'sbb': 'SBB', 'adc': 'ADC',
           'sign_tests': 'Sign', 'shift_masks': 'Mask', 'block_params': 'Params',
           'gotos': 'Goto', 'do_loops': 'Do', 'while_loops': 'While', 'field_m': 'Field−'}


def bit_patterns(tokens):
    # A shift's count has the operand width in L1. Check both annotations
    # and the operand itself when present. Parentheses delimit the *whole*
    # left shift: ((a | (b << n)) >> n) is not a mask.
    widths = {}
    opens = {}
    stack = []
    for i, token in enumerate(tokens):
        if token == '(':
            stack.append(i)
        elif token == ')' and stack:
            opens[i] = stack.pop()
        elif token == ':' and i and i + 1 < len(tokens) and re.fullmatch(r'bv\d+', tokens[i + 1]):
            widths[tokens[i - 1]] = int(tokens[i + 1][2:])

    def operand_width(i):
        while i < len(tokens) and tokens[i] == '(':
            i += 1
        # The token metric splits entry_$reg into entry_ and $reg.
        if i + 1 < len(tokens) and tokens[i] == 'entry_' and tokens[i + 1].startswith('$'):
            i += 1
        if i >= len(tokens):
            return None
        cast = re.fullmatch(r'(?:zext|sext|trunc)(\d+)', tokens[i])
        if cast:
            return int(cast[1])
        if tokens[i] == 'extract' and tokens[i + 1:i + 2] == ['<']:
            i += 4
        elif tokens[i + 1:i + 2] in (['<'], [':']):
            i += 2
        else:
            return widths.get(tokens[i])
        if i < len(tokens) and re.fullmatch(r'bv\d+', tokens[i]):
            return int(tokens[i][2:])
        return None

    def count(i):
        if i >= len(tokens) or not re.fullmatch(r'0x[0-9a-fA-F]+|\d+', tokens[i]):
            return None, None, i
        if tokens[i + 1:i + 2] == [':']:
            return int(tokens[i], 0), operand_width(i), i + 3
        return int(tokens[i], 0), None, i + 1

    signs = masks = 0
    for i, op in enumerate(tokens):
        if op == 'extract' and tokens[i + 3:i + 7] == [',', 'bv1', '>', '(']:
            width = operand_width(i + 7)
            signs += width in (8, 16, 32, 64) and tokens[i + 2] == str(width - 1)
        elif op == '<<':
            n, left, end = count(i + 1)
            if not n or end not in opens:
                continue
            start = opens[end]
            while opens.get(end + 1) == start - 1:
                start -= 1
                end += 1
            if start and tokens[start - 1] != 'return' and (
                    tokens[start - 1] == '>' or re.fullmatch(r'\w+', tokens[start - 1])):
                continue  # Call or cast, not grouping parentheses.
            if end + 1 >= len(tokens) or tokens[end + 1] not in ('>>', '>>s'):
                continue
            m, right, _ = count(end + 2)
            sizes = {operand_width(start + 1), left, right} - {None}
            masks += n == m and len(sizes) == 1 and sizes.pop() - n in (8, 16, 32)
    return signs, masks


def metrics(text):
    def strip(match):
        item = match[0]
        return 'STRING' if item.startswith('"') else ' ' + '\n' * item.count('\n')

    code = TRIVIA.sub(strip, text)
    tokens = TOKEN.findall(code)
    signs, masks = bit_patterns(tokens)
    return {
        'lines': sum(bool(line.strip()) for line in code.splitlines()),
        'tokens': len(tokens),
        'sbb': len(re.findall(r'\bsbb\s*(?=<|\()', code)),
        'adc': len(re.findall(r'\badc\s*(?=<|\()', code)),
        'sign_tests': signs,
        'shift_masks': masks,
        'block_params': sum(len(re.findall(r'%\d+\s*:', args)) for args in LABEL.findall(code)),
        'gotos': len(re.findall(r'\bgoto\s+bb\d+\b', code)),
        'do_loops': len(re.findall(r'\bdo\s*\{', code)),
        'while_loops': len(re.findall(r'^\s*while\s*\(', code, re.M)),
        'field_m': len(re.findall(r'\bfield_m[0-9a-fA-F]+\b', code)),
    }


def render(binary, target, strict):
    cmd = [binary, 'inspect', *target, '--root-only', '--max-functions', '8', '--format', 'pseudo']
    if strict:
        cmd.append('--pseudo-strict')
    data = subprocess.check_output(cmd)
    if len(re.findall(rb'^fn ', data, re.M)) != 1:
        raise ValueError(f'{binary}: expected one root for {target[-1]}')
    return data


def score(binaries, targets):
    totals = {side: dict.fromkeys(COLUMNS, 0) for side in binaries}
    functions = {}
    mismatches = []
    for name, target in targets.items():
        sides = {}
        for side, binary in binaries.items():
            counts = metrics(render(binary, target, False).decode('utf-8'))
            strict = hashlib.sha256(render(binary, target, True)).hexdigest()
            sides[side] = {'metrics': counts, 'strict_sha256': strict}
            for k, count in counts.items():
                totals[side][k] += count
        functions[name] = sides
        if len({s['strict_sha256'] for s in sides.values()}) > 1:
            mismatches.append(name)
    return {'binaries': binaries, 'functions': functions, 'totals': totals, 'strict_mismatches': mismatches}


def markdown(report):
    sides = report['binaries']
    rows = ['| Function | ' + ' | '.join(COLUMNS.values()) + ' | Strict |',
            '|---|' + '---:|' * len(COLUMNS) + '---|']

    def row(name, counts, strict):
        cells = ['→'.join(str(counts[side][key]) for side in sides) for key in COLUMNS]
        rows.append('| ' + ' | '.join([name, *cells, strict]) + ' |')

    for name, data in report['functions'].items():
        status = 'FAIL' if name in report['strict_mismatches'] else 'OK'
        if len(sides) == 1:
            status = data['binary']['strict_sha256'][:12]
        row(name, {side: sample['metrics'] for side, sample in data.items()}, status)
    total = len(report['functions'])
    matches = total - len(report['strict_mismatches'])
    row('**Total**', report['totals'], f'{matches}/{total}' if len(sides) > 1 else 'SHA-256')
    return '\n'.join(rows) + '\n'


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--binary')
    mode.add_argument('--baseline')
    parser.add_argument('--candidate')
    parser.add_argument('--non-pe-only', action='store_true')
    parser.add_argument('--bench-dir', type=Path, default=ELF)
    parser.add_argument('--pe-dir', type=Path, default=PE)
    parser.add_argument('--emerald-dir', type=Path, default=GBA)
    parser.add_argument('--sm64-rom', type=Path, default=N64)
    parser.add_argument('--json-out', type=Path)
    parser.add_argument('--md-out', type=Path)
    args = parser.parse_args(argv)
    if bool(args.baseline) != bool(args.candidate):
        parser.error('--baseline and --candidate must be supplied together')
    missing = [name for name, val in [
        ('--bench-dir / CUSTOM_IR_BENCH_DIR', args.bench_dir),
        ('--emerald-dir / POKEEMERALD_DIR', args.emerald_dir),
        ('--sm64-rom / CUSTOM_IR_SM64_ROM', args.sm64_rom),
        *([('--pe-dir / CUSTOM_IR_PE_DIR', args.pe_dir)] if not args.non_pe_only else []),
    ] if val is None]
    if missing:
        parser.error('missing target path(s): ' + ', '.join(missing))
    binaries = {'binary': args.binary} if args.binary else {'baseline': args.baseline, 'candidate': args.candidate}
    suite = targets(args.bench_dir, args.pe_dir, args.emerald_dir, args.sm64_rom)
    if args.non_pe_only:
        suite = {k: v for k, v in suite.items() if v[0] != '--pe'}
    try:
        report = score(binaries, suite)
        if args.json_out:
            args.json_out.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        table = markdown(report)
        if args.md_out:
            args.md_out.write_text(table, encoding='utf-8')
        else:
            sys.stdout.write(table)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(2, f'pseudo scorecard: {exc}\n')
    if report['strict_mismatches']:
        print('Strict SHA-256 mismatch: ' + ', '.join(report['strict_mismatches']), file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
