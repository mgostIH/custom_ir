#!/usr/bin/env python3
"""Capture selected x86-64 ELF branches/snapshots with GDB, or import perf brstack."""

import argparse
from bisect import bisect_right
from collections import Counter
import hashlib
import json
from itertools import chain
import os
from pathlib import Path
import re
import stat
import struct
import subprocess
import sys


MAX_RECORDS = 1 << 17
MAX_FILE = 16 << 20
MAX_SITES = 256
MAX_AUTO_SITES = 4096
PAGE_SIZE = 4096  # Linux x86-64 base page, including for huge-page mappings.
MAX_SNAPSHOT_BYTES = 1 << 20
MAX_SNAPSHOT_REGIONS = 256
MAX_POINTER_CHASE_DEPTH = 2
MAX_POINTER_CHASE_PAGES = MAX_SNAPSHOT_BYTES // PAGE_SIZE
REGS = 'rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15'.split()
ARG_REGS = 'rdi rsi rdx rcx r8 r9'.split()
FLAGS = dict(cf=0, pf=2, af=4, zf=6, sf=7, of=11)
BRANCH = re.compile(r'^\s*([0-9a-f]+):\s+(?:(?:bnd|notrack)\s+)?(callq?|jmpq?)\s+(\*?)[^\s]')
PERF = re.compile(r'(?:^|\s)(?:0x)?([0-9a-fA-F]+)/(?:0x)?([0-9a-fA-F]+)/\S+')


def elf_bind_now(binary, segments):
    if not any(typ == 3 for typ, *_ in segments):  # PT_INTERP
        return False
    for typ, _, _, va, _, _, size, _ in reversed(segments):
        if typ != 2 or not size:  # PT_DYNAMIC
            continue
        # Replay reads the loaded table, not PT_DYNAMIC's own file offset or size.
        load = next(((off + va - start, filesz - (va - start))
                     for kind, _, off, start, _, filesz, memsz, _ in segments
                     if kind == 1 and start <= va and va + size <= start + memsz), None)
        if load is None:
            return True  # Unknown table: do not probe RELRO.
        off, file_left = load
        binary.seek(off)
        for _ in range(size // 16):
            count = min(16, max(0, file_left))
            entry = binary.read(count)
            if len(entry) != count:
                return True
            file_left -= count
            tag, value = struct.unpack('<QQ', entry.ljust(16, b'\0'))
            if tag == 0:  # DT_NULL
                return False
            if tag == 24 or (tag == 30 and value & 8) or (tag == 0x6ffffffb and value & 1):
                return True  # DT_BIND_NOW, DT_FLAGS/DF_BIND_NOW, DT_FLAGS_1/DF_1_NOW
        return False
    return False


def elf_layout(path):
    with path.open('rb') as binary:
        hdr = binary.read(64)
        if len(hdr) != 64 or hdr[:7] != b'\x7fELF\x02\x01\x01':
            raise ValueError('expected little-endian ELF64')
        kind, machine = struct.unpack_from('<HH', hdr, 16)
        phoff, = struct.unpack_from('<Q', hdr, 32)
        entsize, num = struct.unpack_from('<HH', hdr, 54)
        if kind not in (2, 3) or machine != 62 or entsize != 56 or not 1 <= num <= 4096:
            raise ValueError('expected an x86-64 ELF executable with program headers')
        binary.seek(phoff)
        segments = [struct.unpack('<IIQQQQQQ', binary.read(56)) for _ in range(num)]
        relro = [(va, (va + size) & -PAGE_SIZE) for typ, _, _, va, _, _, size, _ in segments
                 if typ == 0x6474e552]  # PT_GNU_RELRO
        # Snapshot replay treats RELRO as immutable only with eager binding.
        eager_relro = [span for span in relro if span[0] < span[1]] if relro and elf_bind_now(binary, segments) else []
    origin = min(vaddr & ~4095 for typ, _, off, vaddr, *_ in segments if typ == 1 and off < 4096)
    code = [(vaddr, vaddr + size) for typ, flags, _, vaddr, _, size, _, _ in segments if typ == 1 and flags & 1]
    protected = [(va, va + size) for typ, flags, _, va, _, _, size, _ in segments
                 if typ == 1 and size and (flags & 1 or flags & 6 == 4)]
    return kind == 3, origin, code, protected + eager_relro


def instructions(text):
    sites = {}
    for line in text.splitlines():
        if m := BRANCH.match(line):
            pc, mnemonic, indirect = m.groups()
            if mnemonic.startswith('call'):
                sites[int(pc, 16)] = 'indirect_call' if indirect else 'direct_call'
            elif indirect:
                sites[int(pc, 16)] = 'indirect_jump'
    return sites


def digest_file(path):
    with path.open('rb') as binary:
        return hashlib.file_digest(binary, 'sha1').hexdigest()


def trace_rows(hits, edges, vptr_offset=None):
    yield from (dict(kind='hit', rva=hex(pc), count=count) for pc, count in sorted(hits.items()))
    for (src, dst, kind, vptr), count in sorted(edges.items(), key=lambda row: (*row[0][:3], row[0][3] is not None, row[0][3] or 0)):
        row = dict(kind='edge', src_rva=hex(src), dst_rva=hex(dst), edge_kind=kind, count=count)
        if vptr is not None:
            row['vptr_rva'] = hex(vptr)
            if vptr_offset is not None:
                row['vptr_offset'] = vptr_offset
        yield row


def seed_arguments(path, sha, entry):
    """Project a replayed SysV witness onto native integer argument registers only."""
    with path.open('rb') as f:
        data = f.read(MAX_FILE + 1)
    if len(data) > MAX_FILE:
        raise ValueError('seed exceeds size cap')
    def unique(items):
        obj = dict(items)
        if len(obj) != len(items):
            raise ValueError('duplicate seed key')
        return obj

    seed = json.loads(data, object_pairs_hook=unique)
    flags = {'aligned', 'mxcsr', 'ram', 'private_stack', 'replayed'}
    keys = flags | {'seed_version', 'provenance', 'image_sha1', 'image_base', 'entry', 'isa', 'abi', 'target',
                    'registers', 'memory', 'inputs', 'inline_depth'}
    if not isinstance(seed, dict) or set(seed) != keys or any(type(seed[k]) is not bool for k in flags) or \
            type(seed['seed_version']) is not int or seed['seed_version'] != 1 or not seed['replayed'] or \
            type(seed['inline_depth']) is not int or seed['inline_depth'] != 0 or seed['aligned'] or \
            not isinstance(seed['target'], str) or not re.fullmatch(r'bb[0-9]+|return|0x[0-9a-fA-F]{1,16}', seed['target']) or \
            seed.get('provenance') != 'smt-replayed-witness' or seed.get('image_sha1') != sha or \
            seed.get('isa') != 'x86' or seed.get('abi') != 'sysv':
        raise ValueError('expected replayed x86 SysV seed for this image')

    def word(value):
        if not isinstance(value, str) or not re.fullmatch('0x[0-9a-fA-F]{1,16}', value):
            raise ValueError('invalid seed word')
        return int(value, 16)
    memory = seed['memory']
    if not isinstance(memory, dict) or len(memory) > 1 << 20 or any(
            not re.fullmatch(r'0|[1-9][0-9]{0,19}', addr) or int(addr) >= 1 << 64 or
            type(value) is not int or not 0 <= value <= 255 for addr, value in memory.items()):
        raise ValueError('invalid seed bytes')
    if not isinstance(seed['inputs'], list):
        raise ValueError('invalid seed inputs')
    for reply in seed['inputs']:
        if not isinstance(reply, dict) or set(reply) != {'block', 'inst', 'source', 'width', 'value'} or \
                any(type(reply[k]) is not int or not 0 <= reply[k] < 1 << 32 for k in ('block', 'inst', 'source', 'width')) or \
                not 1 <= reply['width'] <= 1024 or not isinstance(reply['value'], str) or \
                not re.fullmatch('0x[0-9a-fA-F]{1,256}', reply['value']) or int(reply['value'], 16).bit_length() > reply['width']:
            raise ValueError('invalid seed input reply')


    rva = word(seed['entry']) - word(seed['image_base'])
    if rva < 0 or entry is not None and rva != entry:
        raise ValueError('seed entry mismatch')
    regs = seed['registers']
    if not isinstance(regs, dict) or len(regs) > 64 or any(
            not re.fullmatch(r'[a-z][a-z0-9_]*', name) or not isinstance(value, str) or
            not re.fullmatch('0x[0-9a-fA-F]{1,32}', value) for name, value in regs.items()):
        raise ValueError('invalid seed registers')
    args = {name: word(regs[name]) for name in ARG_REGS if name in regs}
    if not args:
        raise ValueError('seed contains no integer argument registers')
    if len(args) != len(regs) or seed['memory'] or seed['inputs']:
        print('linux_trace: projecting seed onto SysV integer arguments only; use eval --seed for exact replay', file=sys.stderr)
    return rva, args


def samples(config, site, dst, regs, receiver, observed, vptr, sp):
    if config['call_samples'] and regs and dst is not None:
        yield dict(kind='call_sample', site_rva=hex(site), callee_rva=hex(dst), regs=regs)
    if config['mem_ranges'] and regs and sp is not None:
        # A completed near CALL pushed its 8-byte return address. Do not
        # mistake debugger reads of candidate receivers for guest accesses.
        yield dict(kind='mem_range', pc_rva=hex(site), min_addr=hex(sp), max_addr=hex(sp + 7), write=True)
    if config['vptr_samples'] and observed is not None:
        pointer = dict(vptr_rva=hex(vptr)) if vptr is not None else dict(vptr_value=hex(observed))
        if config.get('vptr_offset') is not None:
            pointer['vptr_offset'] = config['vptr_offset']
        yield dict(kind='vptr_sample', site_rva=hex(site), receiver_addr=hex(receiver), **pointer)


def write_trace(path, sha, base, rows, *, truncated=False):
    # Check before publishing; do not replace existing traces.
    header = dict(trace_version=2, image_sha1=sha, module_base=hex(base), arch='x86')
    if truncated:
        header['truncated'] = True
    wire = [json.dumps(header, separators=(',', ':'))]
    size = len(wire[0]) + 1
    for n, row in enumerate(rows):
        line = json.dumps(row, separators=(',', ':'), sort_keys=True)
        size += len(line) + 1
        if n == MAX_RECORDS or len(line) > 3 << 20 or size > MAX_FILE:
            raise ValueError('capture exceeds ir-trace bounds')
        wire.append(line)
    with open(path, 'x', encoding='utf-8', newline='\n') as out:
        out.writelines(line + '\n' for line in wire)


def import_perf(path, base, sites, code):
    hits, edges = Counter(), Counter()
    size = 0
    with path.open('rb') as infile:
        while line := infile.readline(MAX_FILE + 1):
            size += len(line)
            if size > MAX_FILE:
                raise ValueError('perf text exceeds 16 MiB')
            for m in PERF.finditer(line.decode('utf-8')):
                src, dst = (int(value, 16) - base for value in m.groups())
                if src in sites and any(lo <= dst < hi for lo, hi in code):
                    hits[src] += 1
                    edges[src, dst, sites[src], None] += 1
                    if len(hits) + len(edges) > MAX_RECORDS:
                        raise ValueError('perf input exceeds trace record cap')
    return hits, edges


def proc_maps(pid):
    result = []
    with open(f'/proc/{pid}/maps', encoding='utf-8') as mappings:
        for line in mappings:
            extent, mode, off, _, _, *label = line.rstrip('\n').split(maxsplit=5)
            start, end = (int(s, 16) for s in extent.split('-'))
            result.append((start, end, mode, int(off, 16), label[0] if label else ''))
    return result


def proc_vm_flags(pid):
    flags = {}
    try:
        with open(f'/proc/{pid}/smaps', encoding='utf-8', errors='surrogateescape') as smaps:
            extent = None
            for line in smaps:
                header = re.match(r'^([0-9a-f]+)-([0-9a-f]+)\s', line)
                if header:
                    extent = tuple(int(value, 16) for value in header.groups())
                elif extent is not None and line.startswith('VmFlags:'):
                    flags[extent] = set(line.split()[1:])
    except OSError:
        return {}
    return flags


def chase_mappings(maps, image, immutable, vm_flags):
    """Keep private data VMAs and carve out any pages with immutable image bytes."""
    excluded = sorted((lo & -PAGE_SIZE, (hi + PAGE_SIZE - 1) & -PAGE_SIZE) for lo, hi in immutable)
    i = 0
    for lo, hi, mode, off, label in maps:
        flags = vm_flags.get((lo, hi))
        if flags is not None and not flags.isdisjoint(('io', 'pf')):
            continue
        if mode not in ('r--p', 'rw-p'):
            continue
        if label.startswith('/'):
            # The main ELF's lazy RELRO is live data even though the loader made it read-only.
            blocked = ('/dev/', '/sys/', '/proc/')
            if flags is None or label.startswith(blocked) or (mode != 'rw-p' and label != image):
                continue
            try:
                path = os.path.realpath(label)
                if path.startswith(blocked) or not stat.S_ISREG(os.stat(path).st_mode):
                    continue
            except OSError:
                continue
        elif label not in ('', '[heap]', '[stack]') and not label.startswith('[anon:'):
            continue
        while i < len(excluded) and excluded[i][1] <= lo:
            i += 1
        start = lo
        j = i
        while j < len(excluded) and excluded[j][0] < hi:
            low, high = excluded[j]
            if start < low:
                yield start, low, mode, off + start - lo, label
            start = max(start, high)
            j += 1
        if start < hi:
            yield start, hi, mode, off + start - lo, label


def chase_pointer_pages(read_memory, maps, registers, regions, depth, page_budget):
    """Breadth-first from GPRs and seed bytes. All regions and mappings are page-aligned."""
    starts = [lo for lo, _, _, _, _ in maps]
    seen = {page for lo, data, _ in regions for page in range(lo, lo + len(data), PAGE_SIZE)}
    seed_bytes = sum(len(data) for _, data, _ in regions)
    remaining = min((MAX_SNAPSHOT_BYTES - seed_bytes) // PAGE_SIZE, MAX_SNAPSHOT_REGIONS - len(regions))
    frontier = regions
    attempted = added = 0
    for level in range(depth):
        if not remaining or attempted == page_budget:
            break
        words = (value for _, data, _ in frontier for (value,) in struct.iter_unpack('<Q', data))
        following = []
        for value in chain(registers.values(), words) if level == 0 else words:
            if not value or value & 7:
                continue
            page = value & -PAGE_SIZE
            if page in seen:
                continue
            i = bisect_right(starts, page) - 1
            if i < 0:
                continue
            _, hi, mode, _, _ = maps[i]
            if page >= hi:
                continue
            seen.add(page)
            attempted += 1
            data = read_memory(page, PAGE_SIZE)
            if data is not None:
                following.append((page, data, mode[1] == 'w'))
                added += 1
                remaining -= 1
            if not remaining or attempted == page_budget:
                break
        if not following:
            break
        regions.extend(following)
        frontier = following
    return (f'pointer_chase depth={depth} pages={added} attempted={attempted}/{page_budget} '
            f'snapshot_bytes={seed_bytes + added * PAGE_SIZE}/{MAX_SNAPSHOT_BYTES}')


def snapshot_memory(read_memory, maps, registers, config, *, image=None, immutable=(), vm_flags=None):
    """Read seed regions and optional chase pages. Unreadable probe pages return None."""
    rsp = registers['rsp']
    requests = [(max(0, rsp - config['stack_bytes']), rsp + 256)]
    requests.extend((registers[name] & ~255, registers[name] + size) for name, size in config['memory'])
    depth = config['pointer_chase_depth']
    if depth:
        maps = list(chase_mappings(maps, image, immutable, vm_flags or {}))
    regions = []
    for lo, hi, mode, _, label in maps:
        if mode[0] != 'r' or mode[2] == 'x' or label.startswith('/'):
            continue
        spans = [(max(lo, a), min(hi, b)) for a, b in requests if a < hi and lo < b]
        if label == '[heap]' and config['heap_bytes']:
            spans.append((lo, min(hi, lo + config['heap_bytes'])))
        writable = mode[1] == 'w'
        for start, end in sorted(spans):
            if depth:
                # Whole seed pages let the chase deduplicate without holes or overlapping rows.
                start = start & -PAGE_SIZE
                end = (end + PAGE_SIZE - 1) & -PAGE_SIZE
            if regions and regions[-1][1] >= start and regions[-1][2] == writable:
                old_start, old_end, _ = regions[-1]
                regions[-1] = (old_start, max(old_end, end), writable)
            else:
                regions.append((start, end, writable))
    if sum(end - start for start, end, _ in regions) > MAX_SNAPSHOT_BYTES:
        raise ValueError('requested snapshot exceeds 1 MiB')
    if len(regions) > MAX_SNAPSHOT_REGIONS:
        raise ValueError('requested snapshot exceeds 256 memory regions')
    captured = []
    for start, end, writable in regions:
        data = read_memory(start, end - start)
        if data is None:
            raise ValueError(f'cannot read requested snapshot memory at {start:#x}')
        captured.append((start, data, writable))
    note = None
    if depth:
        note = chase_pointer_pages(read_memory, maps, registers, captured, depth, config['pointer_chase_pages'])
        captured.sort(key=lambda region: region[0])
    return [dict(addr=hex(lo), bytes_hex=data.hex(), writable=writable) for lo, data, writable in captured], note


def step_transfer(gdb):
    """Only a trap after this thread's instruction witnesses a transfer."""
    thread = gdb.selected_thread().global_num
    stops = []
    callback = stops.append
    gdb.events.stop.connect(callback)
    try:
        gdb.execute('stepi', to_string=True)
    finally:
        gdb.events.stop.disconnect(callback)
    active = gdb.selected_thread()
    if active is None or active.global_num != thread or len(stops) != 1:
        raise ValueError('single-step did not stop on the initiating thread')
    stop = stops[0]
    signal = getattr(stop, 'stop_signal', None)
    reason = getattr(stop, 'details', {}).get('reason')
    if signal != 'SIGTRAP' and (signal is not None or reason not in ('end-stepping-range', 'breakpoint-hit')):
        raise ValueError(f'indirect transfer did not complete: {signal or reason}')


def capture(config):
    """Called in GDB's embedded Python. Bytes read only from selected inferior ranges."""
    import gdb

    def reg(name):
        return int(gdb.parse_and_eval('$' + name)) & ((1 << 64) - 1)

    def word(address):
        return int.from_bytes(inferior.read_memory(address, 8), 'little')

    def read_memory(address, size):
        try:
            return bytes(inferior.read_memory(address, size))
        except gdb.MemoryError:
            return None

    gdb.execute('set pagination off')
    gdb.execute('set confirm off')
    gdb.execute('set disable-randomization ' + ('off' if config['keep_aslr'] else 'on'))
    gdb.execute('starti', to_string=True)
    inferior = gdb.selected_inferior()
    maps = proc_maps(inferior.pid)
    path = config['image']
    backing = [(lo, hi) for lo, hi, _, _, name in maps if name == path]
    anchors = [lo for lo, _, _, off, name in maps if off == 0 and name == path]
    if not anchors:
        raise ValueError('image has no offset-zero mapping')
    base = min(anchors) - config['origin'] if config['pie'] else 0
    sites = {base + int(pc): kind for pc, kind in config['sites'].items()}
    entry = None if config['entry'] is None else base + config['entry']
    if any(not any(lo <= pc < hi for lo, hi in backing) for pc in (*sites, *([] if entry is None else [entry]))):
        raise ValueError('requested breakpoint is not mapped in the image')
    for pc in sorted(set(sites) | ({entry} if entry is not None else set())):
        gdb.Breakpoint(f'*{pc:#x}', internal=True)
    hits, edges = Counter(), Counter()
    sampled = []
    snapshot, observation, native = None, None, None
    stop = None
    steps = 0
    ready = False
    truncated = False
    while gdb.selected_thread() is not None:
        if not ready:
            gdb.execute('continue', to_string=True)
            if gdb.selected_thread() is None:
                break
        ready = False
        pc = reg('pc')
        steps += 1
        if steps > config['max_stops']:
            truncated = True
            gdb.execute('kill', to_string=True)
            break
        if stop and (pc, reg('rsp'), gdb.selected_thread().global_num) == stop[:3]:
            native = reg('rax')
            stop[3].delete()
            stop = None
        if pc == entry and snapshot is None:
            for name, value in config['seed_args'].items():
                gdb.execute(f'set ${name} = {value:#x}', to_string=True)
            registers = {name: reg(name) for name in REGS}
            flags = reg('eflags')
            values = {**registers, 'mxcsr': reg('mxcsr'), **{n: (flags >> bit) & 1 for n, bit in FLAGS.items()}}
            for i in range(16):
                n = f'xmm{i}'
                values[n] = int(gdb.parse_and_eval(f'${n}.uint128')) & ((1 << 128) - 1)
            pid = inferior.pid
            memory, note = snapshot_memory(
                read_memory, proc_maps(pid), registers, config, image=path,
                immutable=[(base + lo, base + hi) for lo, hi in config['protected']],
                vm_flags=proc_vm_flags(pid) if config['pointer_chase_depth'] else None)
            snapshot = dict(kind='snapshot', id=config['snapshot_id'], entry_rva=hex(pc - base),
                            regs={name: hex(value) for name, value in values.items()}, memory=memory)
            if note is not None:
                snapshot['note'] = note
            if config['observe']:
                observed = {n: values[n] for n in config['observe']}
                observation = dict(kind='observation', entry_rva=hex(pc - base),
                                   reg_ranges={n: [hex(v), hex(v)] for n, v in observed.items()},
                                   non_null_regs=[n for n, v in observed.items() if v])
            ret = word(registers['rsp'])
            stop = (ret, registers['rsp'] + 8, gdb.selected_thread().global_num, gdb.Breakpoint(f'*{ret:#x}', internal=True))
        if pc in sites:
            hits[pc - base] += 1
            call = sites[pc] == 'indirect_call' and (config['call_samples'] or config['mem_ranges'])
            regs = {name: hex(reg(name)) for name in ARG_REGS} if call else None
            old_sp = reg('rsp') if call else None
            receiver = reg(config['receiver'])
            observed = None
            try:
                addr = receiver + (config['vptr_offset'] or 0)
                if not 0 <= addr <= (1 << 64) - 8:
                    raise ValueError('receiver displacement overflow')
                observed = word(addr)
                vptr = observed - base if any(lo <= observed < hi for lo, hi in backing) else None
            except (gdb.MemoryError, ValueError):
                vptr = None
            step_transfer(gdb)
            dst = reg('pc')
            in_image = any(lo <= dst - base < hi for lo, hi in config['code'])
            if in_image:
                edges[pc - base, dst - base, sites[pc], vptr] += 1
            sp = reg('rsp') if call else None
            sampled.extend(samples(config, pc - base, dst - base if in_image else None, regs,
                                   receiver, observed, vptr, sp if call and sp + 8 == old_sp else None))
            if len(sampled) + len(edges) + len(hits) > MAX_RECORDS:
                raise ValueError('sample count exceeds ir-trace bounds')
            ready = dst != pc and (dst in sites or dst == entry or stop and dst == stop[0])
        elif pc != entry and native is None and (not stop or pc != stop[0]):
            raise ValueError(f'unexpected debugger stop at {pc:#x}')
    if not truncated and entry is not None and (snapshot is None or native is None):
        raise ValueError('selected entry did not complete a native return')
    rows = (row for row in (snapshot, observation) if row is not None)
    write_trace(config['output'], config['image_sha1'], base,
                chain(rows, trace_rows(hits, edges, config['vptr_offset']), sampled), truncated=truncated)
    if truncated:
        print(f'linux_trace: GDB stop budget ({config["max_stops"]}) exhausted; wrote a truncated trace', file=sys.stderr)
    print(f'ir-trace module_base={base:#x} edges={len(edges)} edge_hits={sum(edges.values())} '
          f'snapshot={config["snapshot_id"] if snapshot is not None else "none"} '
          f'native_rax={hex(native) if native is not None else "none"}' + (' truncated=true' if truncated else ''))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--image', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--perf-script', type=Path, help='text generated by perf script -F brstack')
    p.add_argument('--module-base', type=lambda s: int(s, 16), help='required with --perf-script (0 for ET_EXEC)')
    p.add_argument('--site', type=lambda s: int(s, 16), action='append', default=[], help='ELF virtual address/RVA (repeatable); default all indirect sites')
    p.add_argument('--entry', type=lambda s: int(s, 16), help='ELF virtual address/RVA for one entry snapshot')
    p.add_argument('--seed', type=Path, help='set SysV integer arguments on first entry from a replayed check seed')
    p.add_argument('--call-samples', action='store_true', help='record SysV integer arguments before in-image indirect calls')
    p.add_argument('--mem-ranges', action='store_true', help='record native call return-address stack writes')
    p.add_argument('--vptr-samples', action='store_true', help='record receiver words including external values')
    p.add_argument('--snapshot-id', default='entry')
    p.add_argument('--stack-bytes', type=int, default=4096, help='bytes below SP, plus 256 above')
    p.add_argument('--heap-bytes', type=int, default=0, help='maximum bytes from the start of [heap]')
    p.add_argument('--memory', action='append', default=[], help='capture anonymous memory around REG:SIZE (decimal)')
    p.add_argument('--pointer-chase-depth', type=int, choices=range(MAX_POINTER_CHASE_DEPTH + 1), default=0,
                   help='snapshot pointer hops from GPRs and whole seed pages (default: 0)')
    p.add_argument('--pointer-chase-pages', type=int, default=128,
                   help='maximum extra pages probed (default: 128; total snapshot capped at 1 MiB)')
    p.add_argument('--observe', action='append', default=[], choices=REGS, help='record this captured register as a hypothesis')
    p.add_argument('--receiver', choices=REGS, default='rdi', help='pointer to candidate vptr on an indirect branch')
    p.add_argument('--vptr-offset', type=lambda s: int(s, 0), help='verified dispatch load displacement from receiver')
    p.add_argument('--max-stops', type=int, default=10000)
    p.add_argument('--keep-aslr', action='store_true', help='leave address-space randomization enabled in GDB')
    p.add_argument('args', nargs=argparse.REMAINDER, help='inferior arguments after --')
    args = p.parse_args()
    try:
        if args.vptr_offset is not None and (args.perf_script or not -(1 << 63) <= args.vptr_offset < 1 << 63):
            raise ValueError('--vptr-offset requires GDB and a signed 64-bit displacement')
        if args.perf_script and args.keep_aslr:
            raise ValueError('--keep-aslr cannot be combined with --perf-script')
        if args.perf_script and (args.seed or args.call_samples or args.mem_ranges or args.vptr_samples):
            raise ValueError('samples and seed arguments require GDB')
        if args.pointer_chase_depth and (args.entry is None and not args.seed or args.perf_script):
            raise ValueError('--pointer-chase-depth requires a GDB --entry snapshot')
        if not 1 <= args.pointer_chase_pages <= MAX_POINTER_CHASE_PAGES:
            raise ValueError(f'--pointer-chase-pages must be in 1..{MAX_POINTER_CHASE_PAGES}')
        path = args.image.resolve(strict=True)
        pie, origin, code, protected = elf_layout(path)
        sha = digest_file(path)
        seed_args = {}
        if args.seed:
            args.entry, seed_args = seed_arguments(args.seed, sha, args.entry)
            if not any(lo <= args.entry < hi for lo, hi in code):
                raise ValueError('seed entry outside executable image')
        dump = subprocess.run(['objdump', '-d', '--no-show-raw-insn', str(path)], text=True, capture_output=True, check=True, timeout=30)
        sites = instructions(dump.stdout)
        if args.perf_script:
            if args.module_base is None or args.module_base < 0 or args.module_base >= 1 << 64 or not pie and args.module_base != 0:
                raise ValueError('--perf-script requires a valid --module-base (0 for fixed ELF)')
            if args.entry is not None or args.args:
                raise ValueError('perf import cannot capture snapshots or run the image')
            if args.site:
                sites = {pc: sites[pc] for pc in args.site}
            hits, edges = import_perf(args.perf_script, args.module_base, sites, code)
            write_trace(args.output, sha, args.module_base, trace_rows(hits, edges))
            return 0
        if args.module_base is not None:
            raise ValueError('GDB discovers module_base; --module-base is for --perf-script')
        indirect = {pc: kind for pc, kind in sites.items() if kind != 'direct_call'}
        selected = {pc: indirect[pc] for pc in args.site} if args.site else indirect
        if len(selected) > (MAX_SITES if args.site else MAX_AUTO_SITES):
            raise ValueError('too many sites; use explicit --site values')
        if not 1 <= args.max_stops <= MAX_RECORDS // 2:
            raise ValueError('invalid stop budget')
        if not re.fullmatch(r'[!-~]{1,128}', args.snapshot_id):
            raise ValueError('invalid snapshot ID')
        memory = [item.split(':', 1) for item in args.memory]
        memory = [(reg, int(size)) for reg, size in memory]
        if len(memory) > 64 or any(reg not in REGS or not 1 <= size <= 1 << 20 for reg, size in memory) or \
                not 0 <= args.stack_bytes <= 1 << 20 or not 0 <= args.heap_bytes <= 1 << 20:
            raise ValueError('invalid stack/heap capture size or capture register')
        config = dict(image=str(path), image_sha1=sha, output=str(args.output.resolve()), origin=origin, pie=pie, code=code,
                      protected=protected, vptr_offset=args.vptr_offset,
                      seed_args=seed_args, call_samples=args.call_samples, mem_ranges=args.mem_ranges, vptr_samples=args.vptr_samples,
                      sites=selected, entry=args.entry, snapshot_id=args.snapshot_id, receiver=args.receiver, memory=memory,
                      stack_bytes=args.stack_bytes, heap_bytes=args.heap_bytes, observe=args.observe, max_stops=args.max_stops,
                      pointer_chase_depth=args.pointer_chase_depth, pointer_chase_pages=args.pointer_chase_pages,
                      keep_aslr=args.keep_aslr)
        script = str(Path(__file__).resolve()).encode().hex()
        encoded = json.dumps(config).encode().hex()
        cmd = f"import runpy, json; runpy.run_path(bytes.fromhex('{script}').decode())['capture'](json.loads(bytes.fromhex('{encoded}')))"
        rest = args.args[1:] if args.args[:1] == ['--'] else args.args
        subprocess.run(['gdb', '--batch', '-nx', '-iex', 'set auto-load off', '-ex', 'python ' + cmd,
                        '--args', str(path), *rest], check=True, timeout=120)
    except (OSError, ValueError, KeyError, RecursionError, struct.error, subprocess.SubprocessError) as err:
        print(f'linux_trace: {err}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
