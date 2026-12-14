#!/usr/bin/env python3
"""Convert mGBA's instruction trace to ROM-scoped ir-trace witnesses (not bus replay)."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

ROM = 0x08000000
ROM_END = ROM + (32 << 20)
MAX_INPUT = 128 << 20
MAX_LINE = (1 << 20) + 128
MAX_ROWS = 1 << 17


def cpu(fields):
    if len(fields) != 17:
        raise ValueError('CPU row must have CPSR and 16 registers')
    words = [int(value, 16) for value in fields]
    if any(not 0 <= word <= 0xFFFFFFFF for word in words):
        raise ValueError('CPU word outside u32')
    cpsr, *registers = words
    if registers[-1] % (2 if cpsr & 32 else 4):
        raise ValueError('misaligned CPU instruction PC')
    state = dict(zip([*(f'r{i}' for i in range(13)), 'sp', 'lr', 'pc'], map(hex, registers)))
    state.update({name: hex((cpsr >> bit) & 1) for name, bit in dict(n=31, z=30, c=29, v=28, t=5).items()})
    return registers[-1], 't' if cpsr & 32 else 'a', state


def lines(infile):
    total = 0
    while raw := infile.readline(MAX_LINE + 1):
        total += len(raw)
        if total > MAX_INPUT or len(raw) > MAX_LINE:
            raise ValueError('mGBA trace exceeds parser bounds')
        fields = raw.decode('ascii').split()
        if not fields:
            raise ValueError('unexpected blank line')
        yield fields


def parse(infile):
    rows = lines(infile)
    if next(rows) != ['mgba-trace', '1', 'gba-le']:
        raise ValueError('unsupported mGBA trace version/platform')
    meta = next(rows)
    if len(meta) != 5 or meta[0] != 'meta' or not re.fullmatch('[0-9a-f]{40}', meta[2]):
        raise ValueError('invalid mGBA metadata/ROM SHA-1')
    initial = next(rows)
    if initial[0] != 'initial':
        raise ValueError('missing initial CPU state')
    entry, initial_mode, regs = cpu(initial[1:])
    boundary = (entry, initial_mode)
    memory, hits, edges = [], Counter(), Counter()
    accesses = set()
    row = next(rows)
    while row[0] == 'ram':
        _, addr, data = row
        start = int(addr, 16)
        if len(data) % 2 or not re.fullmatch(r'[0-9a-fA-F]+', data):
            raise ValueError('invalid hex RAM snapshot')
        end = start + len(data) // 2
        if not 0 <= start < end <= 1 << 32:
            raise ValueError('invalid RAM snapshot extent')
        memory.append(dict(addr=hex(start), bytes_hex=data.lower(), writable=True))
        if len(memory) > 256 or sum(len(r['bytes_hex']) for r in memory) > 1 << 20:
            raise ValueError('RAM snapshot exceeds mGBA bounds')
        row = next(rows)
    memory.sort(key=lambda r: int(r['addr'], 16))
    for first, second in zip(memory, memory[1:]):
        if int(first['addr'], 16) + len(first['bytes_hex']) // 2 > int(second['addr'], 16):
            raise ValueError('overlapping mGBA RAM ranges')
    if not memory:
        raise ValueError('missing initial RAM snapshots')
    step = result = None
    nsteps = 0
    previous = None
    while row[0] != 'final':
        match row:
            case ['step', pc, mode, opcode] if mode in ('a', 't'):
                if step and result is None:
                    raise ValueError('step has no state row')
                pc, opcode = int(pc, 16), int(opcode, 16)
                if not 0 <= pc <= 0xFFFFFFFF or not 0 <= opcode < (1 << (16 if mode == 't' else 32)):
                    raise ValueError('invalid step address/opcode')
                if (pc, mode) != boundary:
                    raise ValueError('step PC or mode disagrees with preceding CPU boundary')
                step, result = (pc, mode), None
                nsteps += 1
                if nsteps > 1 << 18:
                    raise ValueError('mGBA step count exceeds cap')
                if ROM <= pc < ROM_END:
                    hits[step] += 1
            case ['state', *fields] if step and result is None:
                pc, mode, _ = cpu(fields)
                result = boundary = (pc, mode)
            case ['edge', src, smode, dst, dmode] if step and result and previous == 'state':
                src, dst = int(src, 16), int(dst, 16)
                if (src, smode) != step or (dst, dmode) != result:
                    raise ValueError('edge does not match the recorded step and result')
                if ROM <= src < ROM_END and ROM <= dst < ROM_END:
                    edges[src, dst, smode, dmode] += 1
            case ['read' | 'write' as operation, size, address, value] if step and result is None:
                addr, size = int(address, 16), int(size)
                if size not in (1, 2, 4) or not 0 <= addr <= (1 << 32) - size or not 0 <= int(value, 16) < 1 << (size * 8):
                    raise ValueError('invalid bus access')
                if ROM <= step[0] < ROM_END:
                    accesses.add((step, addr, addr + size - 1, operation == 'write'))
            case ['irq', 'enter' | 'exit', *fields] if not step or result:
                pc, mode, _ = cpu(fields)
                boundary = (pc, mode)
            case ['dma', *_] if not step or result:
                pass
            case _:
                raise ValueError(f'unexpected mGBA record {row[0]}')
        if len(hits) + len(edges) + len(accesses) + 1 > MAX_ROWS:
            raise ValueError('ir-trace record cap exceeded')
        previous = row[0]
        row = next(rows)
    if step and result is None:
        raise ValueError('step has no state row')
    if cpu(row[1:])[:2] != boundary:
        raise ValueError('final PC or mode disagrees with preceding CPU boundary')
    for row in rows:
        if row == ['end']:
            if next(rows, None) is not None:
                raise ValueError('trailing data after mGBA end')
            break
        if len(row) != 3 or row[0] != 'endram':
            raise ValueError('expected mGBA endram or end')
    else:
        raise ValueError('missing mGBA end')
    snapshot = None
    if ROM <= entry < ROM_END:
        snapshot = dict(kind='snapshot', id='initial', entry_rva=hex(entry - ROM), regs=regs, memory=memory,
                        note='mGBA initial boundary, before any recorded DMA or IRQ events; not a bus replay')
    return meta[2], snapshot, hits, edges, accesses


def convert(src, dst):
    with src.open('rb') as infile:
        digest, snapshot, hits, edges, accesses = parse(infile)
    output = [dict(trace_version=2, image_sha1=digest, module_base=hex(ROM), arch='gba')]
    if snapshot:
        output.append(snapshot)
    output.extend(dict(kind='hit', rva=hex(pc - ROM), context=int(mode == 't'), count=n)
                  for (pc, mode), n in sorted(hits.items()))
    # The mGBA stream witnesses dynamic PC updates, not an ABI call/link classification.
    output.extend(dict(kind='edge', src_rva=hex(src - ROM), dst_rva=hex(dst - ROM), edge_kind='indirect_jump',
                       src_context=int(smode == 't'), dst_context=int(dmode == 't'), count=n)
                  for (src, dst, smode, dmode), n in sorted(edges.items()))
    output.extend(dict(kind='mem_range', pc_rva=hex(pc - ROM), context=int(mode == 't'),
                       min_addr=hex(lo), max_addr=hex(hi), write=write)
                  for (pc, mode), lo, hi, write in sorted(accesses))
    text = ''.join(json.dumps(row, separators=(',', ':'), sort_keys=True) + '\n' for row in output)
    if len(text) > 16 << 20:
        raise ValueError('ir-trace output exceeds 16 MiB')
    with dst.open('x', encoding='utf-8', newline='\n') as out:
        out.write(text)
    return len(hits), len(edges), bool(snapshot)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    try:
        hits, edges, snapshot = convert(args.input, args.output)
        print(f'ir-trace hit_sites={hits} indirect_edges={edges} initial_snapshot={snapshot}')
    except (OSError, ValueError, StopIteration) as err:
        print(f'mgba_to_ir_trace: {err or "truncated mGBA trace"}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
