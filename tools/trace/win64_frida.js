'use strict';

// Load into a Win64 x86-64 process with Frida. Call start(config), then stop().
const GPRS = ['rax', 'rbx', 'rcx', 'rdx', 'rsi', 'rdi', 'rbp', 'rsp',
    'r8', 'r9', 'r10', 'r11', 'r12', 'r13', 'r14', 'r15'];
const MAX_ROWS = 1 << 17;
let active = null;

function bytesHex(bytes) {
    return Array.from(new Uint8Array(bytes), x => x.toString(16).padStart(2, '0')).join('');
}

function mergeSpans(spans) {
    spans.sort((a, b) => a.lo.compare(b.lo));
    const merged = [];
    for (const span of spans) {
        const last = merged[merged.length - 1];
        const relation = last ? last.hi.compare(span.lo) : -1;
        if (relation >= 0 && last.writable === span.writable) {
            if (last.hi.compare(span.hi) < 0) last.hi = span.hi;
        } else {
            if (relation > 0) throw new Error('conflicting snapshot memory permissions');
            merged.push(span);
        }
    }
    return merged;
}

// IR trace v2 uses image-relative PCs and a separate runtime module base.
// Win64 only supports x86 long mode (context 0). Snapshot memory stays absolute.
function traceText(imageSha1, base, snapshot, hits, edges) {
    const rows = [{ trace_version: 2, arch: 'x86', image_sha1: imageSha1.toLowerCase(), module_base: base.toString() }];
    if (snapshot !== null) rows.push(snapshot);
    for (const pc of [...hits.keys()].sort())
        rows.push({ kind: 'hit', rva: pc, context: 0, count: hits.get(pc) });
    for (const key of [...edges.keys()].sort()) {
        const edge = edges.get(key);
        rows.push({ ...edge, src_context: 0, dst_context: 0 });
    }
    const text = rows.map(row => JSON.stringify(row) + '\n').join('');
    if (text.length > 16 * 1024 * 1024) throw new Error('trace byte cap exceeded');
    return text;
}

rpc.exports = {
    start(config) {
        if (active || Process.arch !== 'x64' || Process.pointerSize !== 8)
            throw new Error('one x86-64 capture at a time');
        if (!/^[\da-fA-F]{40}$/.test(config.imageSha1) || !Number.isInteger(config.threadId) ||
            !Array.isArray(config.sites) || config.sites.length > 256)
            throw new Error('supply the image SHA-1, thread ID, and at most 256 branch RVAs');
        const image = config.module ? Process.getModuleByName(config.module) : Process.mainModule;
        const base = image.base;
        const end = base.add(image.size);
        const inImage = p => base.compare(p) <= 0 && p.compare(end) < 0;
        const rva = p => p.sub(base).toString();
        const address = value => {
            if (typeof value !== 'string' || !/^0x[\da-fA-F]+$/.test(value) || ptr(value).compare(ptr(image.size)) >= 0)
                throw new Error('expected an in-module hexadecimal RVA');
            return base.add(ptr(value));
        };
        const sites = new Map(config.sites.map(value => {
            const at = address(value);
            const insn = Instruction.parse(at);
            const kind = { call: 'indirect_call', jmp: 'indirect_jump' }[insn.mnemonic];
            if (!kind || !['reg', 'mem'].includes(insn.operands[0].type))
                throw new Error(`expected a decoded indirect branch at ${value}`);
            return [at.toString(), kind];
        }));
        const entry = config.entry === undefined ? null : address(config.entry).toString();
        const id = config.snapshotId === undefined ? 'entry' : config.snapshotId;
        if (typeof id !== 'string' || !/^[!-~]{1,128}$/.test(id))
            throw new Error('invalid snapshot ID');
        const memoryPlan = config.memory === undefined ? [] : config.memory;
        if (!Array.isArray(memoryPlan) || memoryPlan.length > 32 || memoryPlan.some(r =>
            !GPRS.includes(r.reg) || !Number.isInteger(r.size) || r.size < 1 || r.size > 16384))
            throw new Error('invalid snapshot memory ranges');
        let pending = null;
        let snapshot = null;
        let capped = false;
        const hits = new Map();
        const edges = new Map();
        function atBlock(pc) {
            if (pending && inImage(pc)) {
                const key = `${pending.src}:${rva(pc)}:${pending.kind}:${pending.vptr || ''}`;
                const previous = edges.get(key);
                if (previous) previous.count++;
                else if (edges.size < MAX_ROWS - 257) {
                    const edge = { kind: 'edge', src_rva: pending.src, dst_rva: rva(pc), edge_kind: pending.kind, count: 1 };
                    if (pending.vptr) edge.vptr_rva = pending.vptr;
                    edges.set(key, edge);
                } else capped = true;
            }
            pending = null;
        }
        function atSite(pc, kind, context) {
            const src = rva(pc);
            hits.set(src, (hits.get(src) || 0) + 1);
            let vptr;
            try {
                const value = context.rcx.readPointer();
                if (inImage(value)) vptr = rva(value);
            } catch (_) { /* no in-module pointer was read */ }
            pending = { src, kind, vptr };
        }
        function atEntry(pc, context) {
            if (snapshot !== null) return;
            const regs = Object.fromEntries(GPRS.map(name => [name, context[name].toString()]));
            const stackStart = context.rsp.sub(1024);
            const ranges = [[stackStart, context.rsp.add(256), context.rsp]];
            for (const { reg, size } of memoryPlan)
                ranges.push([context[reg], context[reg].add(size), context[reg]]);
            const spans = [];
            for (let [lo, hi, point] of ranges) {
                const mapping = Process.findRangeByAddress(point);
                if (!mapping || !mapping.protection.includes('r') || mapping.protection.includes('x')) continue;
                if (lo.compare(mapping.base) < 0) lo = mapping.base;
                const limit = mapping.base.add(mapping.size);
                if (hi.compare(limit) > 0) hi = limit;
                if (lo.compare(hi) < 0 && (hi.compare(base) <= 0 || lo.compare(end) >= 0))
                    spans.push({ lo, hi, writable: mapping.protection.includes('w') });
            }
            const merged = mergeSpans(spans);
            const memory = merged.map(({lo, hi, writable}) => ({ addr: lo.toString(),
                bytes_hex: bytesHex(lo.readByteArray(hi.sub(lo).toUInt32())), writable }));
            snapshot = { kind: 'snapshot', id, entry_rva: rva(pc), regs, memory };
        }
        const output = new File(config.output, 'w');
        active = { output, threadId: config.threadId, publish() {
            if (capped) throw new Error('trace row cap exceeded');
            output.write(traceText(config.imageSha1, base, snapshot, hits, edges));
            output.flush();
        }};
        try {
            Stalker.follow(config.threadId, { transform(iterator) {
                let insn = iterator.next();
                if (insn === null) return;
                const first = insn.address;
                iterator.putCallout(() => atBlock(first));
                do {
                    const pc = insn.address;
                    const key = pc.toString();
                    if (key === entry) iterator.putCallout(context => atEntry(pc, context));
                    const kind = sites.get(key);
                    if (kind) iterator.putCallout(context => atSite(pc, kind, context));
                    iterator.keep();
                } while ((insn = iterator.next()) !== null);
            }});
        } catch (error) {
            output.close();
            active = null;
            throw error;
        }
        return { module_base: base.toString() };
    },
    stop() {
        if (!active) throw new Error('no active capture');
        const capture = active;
        active = null;
        try {
            Stalker.unfollow(capture.threadId);
            Stalker.flush();
            capture.publish();
        } finally {
            capture.output.close();
        }
    }
};
