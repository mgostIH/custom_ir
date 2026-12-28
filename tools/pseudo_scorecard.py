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
        'SetGpuReg_ForcedBlank': ('--gba', emerald_dir, '--symbol', 'SetGpuReg_ForcedBlank'),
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
EXTENDED_COLUMNS = {
    'bytes': 'Bytes',
    'physical_lines': 'Phys',
    'comment_bytes': 'CmtB',
    'max_line_len': 'MaxL',
    'p95_line_len': 'P95L',
    'repeated_call_lhs': 'RepLHS',
    'fp_policy_brackets': 'FPPol',
    'sticky_concat6': 'Cct6',
    'retained_call_pushes': 'RetPush',
    'display_summaries': 'Summ',
    'concat': 'Concat',
    'extract': 'Extract',
    'redundant_zext': 'ZExt−',
    'repeated_rm': 'RepRM',
    'observable_ops': 'Obs',
}
# Explicit pseudo event spellings, not a claim about optimized-away effects.
OBSERVABLE = re.compile(r'\b(read_input|device_read|device_write|observe|barrier|trap|trap_exit|havoc)\s*(?=[<\[(])')
NON_CALL_OPS = (
    r'(?:(?:zext|sext|trunc)\d+\('
    r'|(?:select|extract|concat|read_reg|havoc|lane_map|byte_select|'
    r'adc|sbb|udiv|sdiv|urem|srem|shl|lshr|ashr|rol|ror)<'
    r'|(?:read_input|device_read|device_write|trap|barrier|observe|'
    r'fadd|fsub|fmul|fdiv|fsqrt|ffma|feq|flt|fle|funordered|ftoi|itof|fconvert|'
    r'fp_[a-z_]+)\['
    r'|(?:rm|sse_status|sse_complete|insert_low8|insert_low32|fp_complete)\()'
)
STACK_PREP = r'(?:(?:entry_)?(?:rsp|esp)(?::bv(?:32|64))?\s*=\s*[^;\n]+;\s*)'
CALL_TARGET = r'(?!' + NON_CALL_OPS + r')(?:STRING|0x[0-9a-fA-F]+|[A-Za-z_%][^\s(;]*)\('
CALL_LHS = re.compile(
    r'^\s*(?!//)(?:' + STACK_PREP + r')*(?:return\s+tail_call\s+)?'
    r'(?:\(([^)]+)\)|([A-Za-z0-9_$,]+))\s*=\s*' + CALL_TARGET,
    re.M,
)
FP_POLICY = re.compile(r'\[[^\]]*\bdaz=[^\]]*\]')
STICKY_CONCAT6 = re.compile(r'\bconcat<bv6>')
PUSH_STORE = re.compile(
    r'^\s*\*\(bv(?:32|64)\*\)\([^\n;]*(?:\b(?:entry_)?(?:rsp|esp)\b|%\d+)[^\n;]*\)\s*=\s*0x[0-9a-fA-F]+[^\n;]*;\s*$'
)
PUSH_SUMMARY = re.compile(r'\bpush_return(?:32|64)\.le\(')
RIP_WRITE = re.compile(r'^\s*rip(?::bv64)?\s*=\s*[^\n;]+;\s*$')
CALL_LINE = re.compile(
    r'^\s*(?:' + STACK_PREP + r')*(?:return\s+tail_call\s+|(?:\([^)]+\)|[A-Za-z0-9_$,]+)\s*=\s*)?' + CALL_TARGET
)
SIMPLE_STMT = re.compile(r'^\s*[^\n;]+;\s*$')


def _count_retained_pushes(code):
    count = len(PUSH_SUMMARY.findall(code))
    lines = code.splitlines()
    for i, line in enumerate(lines):
        if not PUSH_STORE.match(line):
            continue
        for j in range(i + 1, min(len(lines), i + 10)):
            if RIP_WRITE.match(lines[j]):
                for k in range(j + 1, min(len(lines), j + 4)):
                    if CALL_LINE.match(lines[k]):
                        count += 1
                        break
                    if not SIMPLE_STMT.match(lines[k]) or lines[k].lstrip().startswith('trap_exit') or PUSH_STORE.match(lines[k]):
                        break
                break
            if not SIMPLE_STMT.match(lines[j]) or lines[j].lstrip().startswith('trap_exit') or PUSH_STORE.match(lines[j]):
                break
    return count
DISPLAY_SUMMARY = re.compile(
    r'\b(?:sse_status|sse_complete|insert_low8|insert_low32|fp_complete)\s*\(|\bcommit\s*\{'
)


def _strip_comments_and_strings(text):
    comment_bytes = 0

    def strip(match):
        nonlocal comment_bytes
        item = match[0]
        if item.startswith('"'):
            return 'STRING'
        comment_bytes += len(item.encode('utf-8'))
        return ' ' + '\n' * item.count('\n')

    return TRIVIA.sub(strip, text), comment_bytes


def _extended(text, code, comment_bytes, redundant_zext, repeated_rm):
    line_lengths = sorted(len(line.encode('utf-8')) for line in text.splitlines())
    if line_lengths:
        p95_index = max(0, min(len(line_lengths) - 1, (95 * len(line_lengths) + 99) // 100 - 1))
        max_len = line_lengths[-1]
        p95_len = line_lengths[p95_index]
    else:
        max_len = p95_len = 0
    seen_lhs = set()
    repeated_lhs = 0
    for match in CALL_LHS.finditer(code):
        lhs = re.sub(r'\s+', ' ', (match[1] or match[2]).strip())
        if lhs in seen_lhs:
            repeated_lhs += 1
        else:
            seen_lhs.add(lhs)
    return {
        'bytes': len(text.encode('utf-8')),
        'physical_lines': len(line_lengths),
        'comment_bytes': comment_bytes,
        'max_line_len': max_len,
        'p95_line_len': p95_len,
        'repeated_call_lhs': repeated_lhs,
        'fp_policy_brackets': len(FP_POLICY.findall(code)),
        'sticky_concat6': len(STICKY_CONCAT6.findall(code)),
        'retained_call_pushes': _count_retained_pushes(code),
        'display_summaries': len(DISPLAY_SUMMARY.findall(code)),
        'concat': len(re.findall(r'\bconcat\s*(?=<|\()', code)),
        'extract': len(re.findall(r'\bextract\s*(?=<|\()', code)),
        'redundant_zext': redundant_zext,
        'repeated_rm': repeated_rm,
        'observable_ops': sum(1 for _ in OBSERVABLE.finditer(code)),
    }


def fp_targets(pe_dir):
    cocos = pe_dir / 'libcocos2d.dll'
    return {
        'libcocos2d::CCAffineTransformInvert': (
            '--pe', cocos, '--symbol', 'CCAffineTransformInvert', '--assume-default-mxcsr',
        ),
        'libcocos2d::clampf': (
            '--pe', cocos, '--symbol', 'clampf', '--assume-default-mxcsr',
        ),
    }


def gd_stress_targets(gd_exe, gd_index=None):
    pcs = ('0x140512390', '0x140471660')
    suite = {f'GD::{pc}(standalone)': (
        'pseudo', '--pe', gd_exe, '--entry', pc, '--max-functions', '1', '--assume-default-mxcsr',
    ) for pc in pcs}
    if gd_index is not None:
        for pc in pcs:
            suite[f'GD::{pc}(indexed)'] = (
                'pseudo', '--pe', gd_exe, '--index', gd_index, '--entry', pc, '--assume-default-mxcsr',
            )
        suite['GD::function:0x140470d30'] = ('index', '--query', gd_index, '--function', '0x140470d30')
    return suite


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

    def operand_token(i):
        # The token metric splits entry_$reg into entry_ and $reg.
        if i + 1 < len(tokens) and tokens[i] == 'entry_' and tokens[i + 1].startswith('$'):
            return i + 1
        return i

    def operand_width(i):
        while i < len(tokens) and tokens[i] == '(':
            i += 1
        i = operand_token(i)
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

    # Compare complete rm operands (including nested calls), ignoring trivia.
    seen_rm = set()
    repeated_rm = 0
    redundant_zext = set()
    for end, start in opens.items():
        if not start:
            continue
        op = tokens[start - 1]
        if op == 'rm':
            operand = tuple(tokens[start + 1:end])
            if operand in seen_rm:
                repeated_rm += 1
            else:
                seen_rm.add(operand)
        elif re.fullmatch(r'zext\d+', op) and start + 1 < end:
            width = int(op[4:])
            arg = operand_token(start + 1)
            # A no-op cast can also be the redundant inner cast of a wider
            # extension. Both observations name the same operator position.
            if end == arg + 1 or (end == arg + 3 and tokens[arg + 1] == ':'):
                if operand_width(arg) == width:
                    redundant_zext.add(start - 1)
            elif opens.get(end - 1) == arg + 1 and re.fullmatch(r'zext\d+', tokens[arg]):
                inner_width = int(tokens[arg][4:])
                if inner_width == width:
                    redundant_zext.add(start - 1)
                elif inner_width < width:
                    redundant_zext.add(arg)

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
    return signs, masks, len(redundant_zext), repeated_rm


def _measure(text):
    code, comment_bytes = _strip_comments_and_strings(text)
    tokens = TOKEN.findall(code)
    signs, masks, redundant_zext, repeated_rm = bit_patterns(tokens)
    counts = {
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
    return counts, _extended(text, code, comment_bytes, redundant_zext, repeated_rm)


def metrics(text):
    return _measure(text)[0]


def extended_metrics(text):
    return _measure(text)[1]


def _side_cmd(side, target):
    # Only the frozen R89 binary speaks the old launcher dialect. GD has
    # explicit budgets/index selection; ordinary targets use an eight-body cap.
    if target[:2] == ('index', '--query'):
        return ('query', *target[2:]) if side == 'baseline' else target
    if target[0] == 'pseudo':
        args = target[1:]
    else:
        args = (*target, '--max-functions', '8')
    if side != 'baseline':
        return ('pseudo', *args)
    if args[0] == '--gba':
        args = ('--real', *args[1:])
    return ('inspect', *args, '--root-only', '--format', 'pseudo')


def render_cmd(binary, cmd_args, strict=False):
    cmd = [binary, *map(str, cmd_args)]
    if strict:
        cmd.append('--pseudo-strict' if cmd_args[0] == 'inspect' else '--strict')
    data = subprocess.check_output(cmd)
    if cmd_args[0] in ('inspect', 'pseudo') and len(re.findall(rb'^fn ', data, re.M)) != 1:
        raise ValueError(f'{binary}: expected one root for {cmd_args}')
    return data


def _projections(binary, command, zoom, json_size):
    # Neither projection replaces the complete unmodified strict-byte check.
    result = {}
    if json_size:
        result['json_bytes'] = len(subprocess.check_output([binary, *command, '--format', 'json']))
    if zoom:
        args = [binary, *command, '--zoom', zoom]
        data = subprocess.check_output(args)
        counts, extended = _measure(data.decode('utf-8'))
        result['zoom'] = {'spec': zoom, 'metrics': counts, 'extended': extended}
        if json_size:
            result['zoom']['json_bytes'] = len(subprocess.check_output([*args, '--format', 'json']))
    return result


def _zoom_selectors(zoom, *suites):
    selectors = {}
    if isinstance(zoom, str):
        zoom = (zoom,)
    for value in zoom or ():
        name, sep, spec = value.partition('=')
        if not sep:
            name, spec = None, value
        elif not any(suite and name in suite and suite[name][:2] != ('index', '--query') for suite in suites):
            raise ValueError(f'unknown --zoom pseudo target: {name!r}')
        if not spec:
            raise ValueError('empty --zoom selector')
        if name in selectors:
            raise ValueError(f'duplicate --zoom for {name or "the suite"}')
        selectors[name] = spec
    return selectors


def _score_group(binaries, suite, selectors, json_size):
    totals = {side: dict.fromkeys(COLUMNS, 0) for side in binaries}
    ext_totals = {side: dict.fromkeys(EXTENDED_COLUMNS, 0) for side in binaries}
    functions = {}
    mismatches = []
    for name, target in suite.items():
        zoom = selectors.get(name, selectors.get(None))
        sides = {}
        for side, binary in binaries.items():
            side_target = _side_cmd(side, target)
            text = render_cmd(binary, side_target).decode('utf-8')
            counts, ext = _measure(text)
            entry = {'metrics': counts, 'extended': ext}
            if side_target[0] in ('pseudo', 'inspect'):
                entry['strict_sha256'] = hashlib.sha256(render_cmd(binary, side_target, True)).hexdigest()
            if side_target[0] == 'pseudo' and (zoom or json_size):
                entry.update(_projections(binary, side_target, zoom, json_size))
            sides[side] = entry
            for k, count in counts.items():
                totals[side][k] += count
            for k, count in ext.items():
                if k in ('max_line_len', 'p95_line_len'):
                    ext_totals[side][k] = max(ext_totals[side][k], count)
                else:
                    ext_totals[side][k] += count
        functions[name] = sides
        if len({s['strict_sha256'] for s in sides.values() if 'strict_sha256' in s}) > 1:
            mismatches.append(name)
    return {
        'functions': functions,
        'totals': totals,
        'extended_totals': ext_totals,
        'strict_mismatches': mismatches,
    }


def score(binaries, targets, fp_suite=None, gd_suite=None, *, zoom=None, json_size=False):
    selectors = _zoom_selectors(zoom, targets, fp_suite, gd_suite)
    base = _score_group(binaries, targets, selectors, json_size)
    report = {
        'binaries': binaries,
        'functions': base['functions'],
        'totals': base['totals'],
        'extended_totals': base['extended_totals'],
        'strict_mismatches': base['strict_mismatches'],
    }
    if fp_suite:
        fp_res = _score_group(binaries, fp_suite, selectors, json_size)
        report['fp_targets'] = fp_res['functions']
        report['fp_totals'] = fp_res['totals']
        report['fp_extended_totals'] = fp_res['extended_totals']
        report['strict_mismatches'].extend(fp_res['strict_mismatches'])
    if gd_suite:
        gd_res = _score_group(binaries, gd_suite, selectors, json_size)
        report['gd_stress'] = gd_res['functions']
        report['strict_mismatches'].extend(gd_res['strict_mismatches'])
    return report


def _markdown_table(sides, functions, totals, columns, strict_mismatches, include_strict=True):
    header = ['Function', *columns.values()]
    align = ['---', *(['---:'] * len(columns))]
    if include_strict:
        header.append('Strict')
        align.append('---')
    rows = ['| ' + ' | '.join(header) + ' |', '|' + '|'.join(align) + '|']

    def row(name, counts, strict=None):
        cells = ['→'.join(str(counts[side][key]) for side in sides) for key in columns]
        if include_strict:
            cells.append(strict)
        rows.append('| ' + ' | '.join([name, *cells]) + ' |')

    for name, data in functions.items():
        if include_strict:
            if 'strict_sha256' not in next(iter(data.values())):
                status = 'n/a'
            elif name in strict_mismatches:
                status = 'FAIL'
            elif len(sides) == 1:
                status = data['binary']['strict_sha256'][:12]
            else:
                status = 'OK'
        else:
            status = None
        row(name, data, status)
    if totals is not None:
        if include_strict:
            strict_total = len(functions)
            matches = strict_total - sum(1 for n in functions if n in strict_mismatches)
            total_status = f'{matches}/{strict_total}' if len(sides) > 1 else 'SHA-256'
        else:
            total_status = None
        row('**Total**', totals, total_status)
    return '\n'.join(rows) + '\n'


def markdown(report):
    sides = report['binaries']
    mismatches = report['strict_mismatches']
    out = [_markdown_table(
        sides,
        {k: {s: v[s]['metrics'] | ({'strict_sha256': v[s]['strict_sha256']} if 'strict_sha256' in v[s] else {}) for s in sides} for k, v in report['functions'].items()},
        report['totals'],
        COLUMNS,
        mismatches,
        include_strict=True,
    )]
    if 'extended_totals' in report:
        out.append('\n### Extended Metrics (Standard Suite; total P95L is max per-function p95)\n')
        out.append(_markdown_table(
            sides,
            {k: {s: v[s]['extended'] for s in sides} for k, v in report['functions'].items()},
            report['extended_totals'],
            EXTENDED_COLUMNS,
            mismatches,
            include_strict=False,
        ))
    if report.get('fp_targets'):
        out.append('\n### FP Targets (assumed default MXCSR)\n')
        out.append(_markdown_table(
            sides,
            {k: {s: v[s]['metrics'] | ({'strict_sha256': v[s]['strict_sha256']} if 'strict_sha256' in v[s] else {}) for s in sides} for k, v in report['fp_targets'].items()},
            report['fp_totals'],
            COLUMNS,
            mismatches,
            include_strict=True,
        ))
        out.append(_markdown_table(
            sides,
            {k: {s: v[s]['extended'] for s in sides} for k, v in report['fp_targets'].items()},
            report['fp_extended_totals'],
            EXTENDED_COLUMNS,
            mismatches,
            include_strict=False,
        ))
    if report.get('gd_stress'):
        out.append('\n### Large-PE Stress Lane (GeometryDash)\n')
        out.append(_markdown_table(
            sides,
            {k: {s: v[s]['extended'] | ({'strict_sha256': v[s]['strict_sha256']} if 'strict_sha256' in v[s] else {}) for s in sides} for k, v in report['gd_stress'].items()},
            None,
            EXTENDED_COLUMNS,
            mismatches,
            include_strict=True,
        ))
    current = 'binary' if 'binary' in sides else 'candidate'
    projections = []
    for group in ('functions', 'fp_targets', 'gd_stress'):
        for name, row in report.get(group, {}).items():
            entry = row[current]
            if 'json_bytes' not in entry and 'zoom' not in entry:
                continue
            zoom = entry.get('zoom', {})
            projections.append(f"| {name} | {entry.get('json_bytes', '-')} | {zoom.get('spec', '-')} | "
                               f"{zoom.get('extended', {}).get('bytes', '-')} | {zoom.get('json_bytes', '-')} |")
    if projections:
        out.extend([f'### Projections ({current} only)', '',
                    '| Function | JSON B | Zoom | Zoom B | Zoom JSON B |',
                    '| --- | ---: | --- | ---: | ---: |', *projections, ''])
    return '\n'.join(out)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--binary')
    mode.add_argument('--baseline')
    parser.add_argument('--candidate')
    parser.add_argument('--non-pe-only', action='store_true')
    parser.add_argument('--include-fp', action='store_true')
    parser.add_argument('--zoom', action='append', nargs='?', const='bb0', metavar='[TARGET=]SPEC',
                        help='also score candidate/binary zooms; use a suite-wide spec (default: bb0) '
                             'or repeat with exact target names to override it, e.g. '
                             "'GD::0x140512390(standalone)=pc:0x140512390'")
    parser.add_argument('--json-size', action='store_true',
                        help='also measure candidate/binary --format json byte sizes')
    parser.add_argument('--gd-exe', type=Path)
    parser.add_argument('--gd-index', type=Path)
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
        *([('--pe-dir / CUSTOM_IR_PE_DIR', args.pe_dir)] if (not args.non_pe_only or args.include_fp) else []),
    ] if val is None]
    if missing:
        parser.error('missing target path(s): ' + ', '.join(missing))
    binaries = {'binary': args.binary} if args.binary else {'baseline': args.baseline, 'candidate': args.candidate}
    suite = targets(args.bench_dir, args.pe_dir, args.emerald_dir, args.sm64_rom)
    if args.non_pe_only:
        suite = {k: v for k, v in suite.items() if v[0] != '--pe'}
    fp_suite = fp_targets(args.pe_dir) if args.include_fp else None
    gd_suite = gd_stress_targets(args.gd_exe, args.gd_index) if args.gd_exe else None
    if args.gd_index and not args.gd_exe:
        parser.error('--gd-index requires --gd-exe')
    try:
        report = score(binaries, suite, fp_suite=fp_suite, gd_suite=gd_suite,
                       zoom=args.zoom, json_size=args.json_size)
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
