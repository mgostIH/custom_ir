-- Load in mGBA's scripting console with the GBA paused. See README for config.
-- The core exposes CRC32 only on some versions: bind the host's ROM SHA-1.
local ROM = 0x08000000
local function reg(name)
    return assert(tonumber(emu:readRegister(name))) % 0x100000000
end

local function instruction()
    -- Between steps ARM7 r15 is one prefetch ahead, not the operand PC.
    local thumb = math.floor(reg('cpsr') / 32) % 2 == 1
    return reg('pc') - (thumb and 2 or 4), thumb
end

local function hex(n) return string.format('"0x%x"', n) end
local function rva(pc) return hex(pc - ROM) end

-- Only unconditional Thumb immediate-offset load/store instructions. Do not
-- extrapolate an interval from unrelated events or include debugger reads.
local function transfer(op)
    if op < 0x6000 or op >= 0x9000 then return end
    local width = op < 0x7000 and 4 or (op < 0x8000 and 1 or 2)
    local base = reg('r' .. (math.floor(op / 8) % 8))
    local addr = (base + (math.floor(op / 64) % 32) * width) % 0x100000000
    -- The 8-bit save bus uses the unaligned byte address even for STR/LDR.
    if addr >= 0x0e000000 and addr < 0x10000000 then width = 1 end
    addr = addr - addr % width
    return addr, addr + width - 1, math.floor(op / 2048) % 2 == 0
end

function irTrace(config)
    assert(emu:platform() == C.PLATFORM.GBA, 'expected GBA')
    local limit = ROM + math.min(emu:romSize(), 0x2000000)
    local function inside(pc) return pc >= ROM and pc < limit end
    local sha = config.image_sha1
    assert(#sha == 40 and sha:match('^%x+$'), 'expected ROM SHA-1')
    local steps = config.steps or 4096
    assert(steps >= 1 and steps <= 16384 and steps % 1 == 0, 'invalid step budget')
    local rows = {string.format('{"trace_version":2,"image_sha1":"%s","module_base":"0x8000000","arch":"gba","truncated":true}', sha)}
    local function emit(fmt, ...) rows[#rows + 1] = string.format(fmt, ...) end
    for _ = 1, steps do
        local pc, thumb = instruction()
        if inside(pc) then
            local site = (config.sites or {})[pc - ROM]
            local op = thumb and emu:read16(pc) or emu:read32(pc)
            local lo, hi, write
            if config.mem_ranges and thumb then lo, hi, write = transfer(op) end
            local regs, receiver, ptr
            if site then
                if site.call then
                    regs = string.format('{"r0":%s,"r1":%s,"r2":%s,"r3":%s}', hex(reg('r0')), hex(reg('r1')), hex(reg('r2')), hex(reg('r3')))
                end
                if site.receiver then
                    assert(site.receiver:match('^r[0-9]$') or site.receiver:match('^r1[0-2]$'))
                    receiver = reg(site.receiver)
                    local off = site.vptr_offset or 0
                    assert(type(off) == 'number' and off % 1 == 0 and math.abs(off) <= 0xffffffff)
                    local cell = receiver + off
                    if cell % 4 == 0 and ((cell >= 0x02000000 and cell < 0x02040000) or
                       (cell >= 0x03000000 and cell < 0x03008000) or (inside(cell) and inside(cell + 3))) then
                        ptr = emu:read32(cell)
                    end
                end
            end
            emu:step()
            local dst, dstThumb = instruction()
            local srcCtx = thumb and 1 or 0
            emit('{"kind":"hit","rva":%s,"context":%s,"count":1}', rva(pc), srcCtx)
            if lo and dst == pc + 2 then
                emit('{"kind":"mem_range","pc_rva":%s,"context":%s,"min_addr":%s,"max_addr":%s,"write":%s}', rva(pc), srcCtx, hex(lo), hex(hi), tostring(write))
            end
            if site and inside(dst) then
                local dstCtx = dstThumb and 1 or 0
                emit('{"kind":"edge","src_rva":%s,"dst_rva":%s,"src_context":%s,"dst_context":%s,"edge_kind":"%s","count":1}',
                     rva(pc), rva(dst), srcCtx, dstCtx, site.call and 'indirect_call' or 'indirect_jump')
                if regs then
                    emit('{"kind":"call_sample","site_rva":%s,"callee_rva":%s,"site_context":%s,"callee_context":%s,"regs":%s}',
                         rva(pc), rva(dst), srcCtx, dstCtx, regs)
                end
                if ptr then
                    local field = inside(ptr) and ('"vptr_rva":' .. rva(ptr)) or ('"vptr_value":' .. hex(ptr))
                    if site.vptr_offset ~= nil then field = field .. string.format(',"vptr_offset":%d', site.vptr_offset) end
                    emit('{"kind":"vptr_sample","site_rva":%s,"site_context":%s,"receiver_addr":%s,%s}', rva(pc), srcCtx, hex(receiver), field)
                end
            end
        else
            emu:step()
        end
    end
    local data = table.concat(rows, '\n') .. '\n'
    assert(#rows <= 131073 and #data <= 16777216, 'trace bounds exceeded')
    if not config.output then return data end
    -- Never fall back to a check-then-truncate sequence on Lua builds
    -- that reject exclusive create. Callers can request the bytes instead.
    local ok, out, err = pcall(io.open, config.output, 'wx')
    assert(ok and out, 'exclusive create failed; omit output to return NDJSON: ' .. tostring(err or out))
    assert(out:write(data))
    assert(out:close())
end
