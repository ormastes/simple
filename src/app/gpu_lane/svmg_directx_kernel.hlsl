// SVM-G stack-machine interpreter -- DirectX HLSL Compute Shader 5.0 kernel.
// Exact 50-opcode + DBG-1 port matching svmg_metal_kernel.metal and ref_vm.spl.

RWStructuredBuffer<uint> arena : register(u0);

static const uint ARENA_DATA_SIZE       = 0x10000u;
static const uint RAM_SENTINEL_OFFSET   = 0x08000u;
static const uint LOG_RING_BASE_OFFSET  = 0x10020u;
static const uint LOG_HEAD_OFFSET       = LOG_RING_BASE_OFFSET + 0x00u;
static const uint LOG_CAP_OFFSET        = LOG_RING_BASE_OFFSET + 0x04u;
static const uint LOG_DATA_OFFSET       = LOG_RING_BASE_OFFSET + 0x08u;
static const uint RECORD_SIZE           = 12u;

static const uint SENTINEL_EXIT_MASK    = 0xCAFE0000u;
static const uint SENTINEL_TIMEOUT      = 0xDEAD0000u;
static const uint SENTINEL_DEBUG_BREAK  = 0xCAFE00DBu;

static const uint TRAP_OOB              = 1u;
static const uint TRAP_DIV0             = 2u;
static const uint TRAP_CALLOF           = 3u;
static const uint TRAP_OOB_EXIT_CODE    = 0x7Fu;

static const uint DBG_BASE_OFFSET               = 0x1F000u;
static const uint DBG_MAX_BREAKPOINTS           = 16u;
static const uint DBG_FLAGS_OFFSET              = DBG_BASE_OFFSET + 0x000u;
static const uint DBG_BREAK_COUNT_OFFSET        = DBG_BASE_OFFSET + 0x004u;
static const uint DBG_BREAK_PCS_OFFSET          = DBG_BASE_OFFSET + 0x008u;
static const uint DBG_SAVED_PC_OFFSET           = DBG_BASE_OFFSET + 0x048u;
static const uint DBG_SAVED_SP_OFFSET           = DBG_BASE_OFFSET + 0x04Cu;
static const uint DBG_SAVED_CSP_OFFSET          = DBG_BASE_OFFSET + 0x050u;
static const uint DBG_STEP_COUNT_OFFSET         = DBG_BASE_OFFSET + 0x054u;
static const uint DBG_SAVED_STACK_OFFSET        = DBG_BASE_OFFSET + 0x058u;
static const uint DBG_SAVED_CALLS_OFFSET        = DBG_BASE_OFFSET + 0x458u;
static const uint DBG_SAVED_SEQ_OFFSET          = DBG_BASE_OFFSET + 0x4D8u;
static const uint DBG_SAVED_RECORD_COUNT_OFFSET = DBG_BASE_OFFSET + 0x4DCu;

static const uint DBG_FLAG_ENABLED     = 0x1u;
static const uint DBG_FLAG_RESUME      = 0x2u;
static const uint DBG_FLAG_SINGLE_STEP = 0x4u;

static const uint OPERAND_STACK_SIZE = 256u;
static const uint CALL_STACK_SIZE    = 32u;

static const uint OP_NOP=0x00u,  OP_HALT=0x01u, OP_TRAP=0x02u;
static const uint OP_PUSHI=0x10u,OP_PUSHF=0x11u,OP_DUP=0x12u, OP_DROP=0x13u, OP_SWAP=0x14u;
static const uint OP_ADD=0x20u,  OP_SUB=0x21u,  OP_MUL=0x22u, OP_DIV=0x23u,  OP_REM=0x24u;
static const uint OP_FADD=0x28u, OP_FSUB=0x29u, OP_FMUL=0x2Au,OP_FDIV=0x2Bu;
static const uint OP_AND=0x30u,  OP_OR=0x31u,   OP_XOR=0x32u, OP_SHL=0x33u,  OP_SHR=0x34u, OP_SAR=0x35u;
static const uint OP_EQ=0x38u,   OP_NE=0x39u,   OP_LT=0x3Au,  OP_LE=0x3Bu,   OP_GT=0x3Cu,  OP_GE=0x3Du;
static const uint OP_FEQ=0x3Eu,  OP_FNE=0x3Fu,  OP_FLT=0x40u, OP_FLE=0x41u,  OP_FGT=0x42u, OP_FGE=0x43u;
static const uint OP_LOAD32=0x50u, OP_STORE32=0x51u, OP_LOAD8=0x52u, OP_STORE8=0x53u;
static const uint OP_JMP=0x60u,  OP_JZ=0x61u,   OP_JNZ=0x62u;
static const uint OP_CALL=0x68u, OP_RET=0x69u;
static const uint OP_SYS_PUTC=0x70u, OP_SYS_EXIT=0x71u, OP_SYS_RESULT=0x72u;
static const uint OP_TID=0x78u,  OP_NTID=0x79u, OP_PARFOR=0x7Au;

uint a_u8(uint off) {
    return (arena[off >> 2u] >> ((off & 3u) * 8u)) & 0xFFu;
}

void a_w8(uint off, uint v) {
    uint word = off >> 2u;
    uint shift = (off & 3u) * 8u;
    uint mask = 0xFFu << shift;
    arena[word] = (arena[word] & ~mask) | ((v & 0xFFu) << shift);
}

uint a_u32(uint off) {
    return a_u8(off)
         | (a_u8(off + 1u) << 8u)
         | (a_u8(off + 2u) << 16u)
         | (a_u8(off + 3u) << 24u);
}

void a_w32(uint off, uint v) {
    a_w8(off,      v          & 0xFFu);
    a_w8(off + 1u, (v >> 8u)  & 0xFFu);
    a_w8(off + 2u, (v >> 16u) & 0xFFu);
    a_w8(off + 3u, (v >> 24u) & 0xFFu);
}

uint a_u16(uint off) {
    return a_u8(off) | (a_u8(off + 1u) << 8u);
}

int a_i16(uint off) {
    uint raw = a_u16(off);
    return (raw >= 0x8000u) ? ((int)raw - 65536) : (int)raw;
}

uint operand_len_of(uint opcode) {
    if (opcode == OP_HALT || opcode == OP_TRAP) { return 1u; }
    if (opcode == OP_PUSHI || opcode == OP_PUSHF) { return 4u; }
    if (opcode == OP_JMP || opcode == OP_JZ || opcode == OP_JNZ) { return 2u; }
    if (opcode == OP_CALL || opcode == OP_PARFOR) { return 2u; }
    return 0u;
}

bool bounds_ok(uint offset_bits, uint width) {
    int off = asint(offset_bits);
    if (off < 0) { return false; }
    return ((uint)off + width) <= ARENA_DATA_SIZE;
}

[numthreads(1, 1, 1)]
void svmg_interpret(uint3 gid : SV_DispatchThreadID) {
    if (gid.x != 0u || gid.y != 0u || gid.z != 0u) { return; }

    uint code_off    = a_u32(8u);
    uint code_len    = a_u32(12u);
    uint step_budget = a_u32(24u);
    uint entry_pc    = a_u32(28u);

    uint log_cap  = a_u32(LOG_CAP_OFFSET);
    uint rec_base = LOG_DATA_OFFSET + log_cap;

    uint stack[256];
    uint callstack[32];
    uint i;
    for (i = 0u; i < OPERAND_STACK_SIZE; i++) { stack[i] = 0u; }
    for (i = 0u; i < CALL_STACK_SIZE; i++) { callstack[i] = 0u; }

    uint pc = entry_pc;
    uint sp = 0u;
    uint csp = 0u;
    uint seq = 0u;
    uint record_count = 0u;
    uint steps_remaining = step_budget;
    bool halted = false;

    uint dbg_flags = a_u32(DBG_FLAGS_OFFSET);
    bool dbg_on = (dbg_flags & DBG_FLAG_ENABLED) != 0u;
    bool single_step = dbg_on && ((dbg_flags & DBG_FLAG_SINGLE_STEP) != 0u);
    bool resumed = false;
    uint step_count = 0u;
    uint dbg_break_count = 0u;
    uint dbg_breaks[16];
    for (i = 0u; i < DBG_MAX_BREAKPOINTS; i++) { dbg_breaks[i] = 0u; }

    if (dbg_on) {
        dbg_break_count = a_u32(DBG_BREAK_COUNT_OFFSET);
        if (dbg_break_count > DBG_MAX_BREAKPOINTS) { dbg_break_count = DBG_MAX_BREAKPOINTS; }
        for (i = 0u; i < dbg_break_count; i++) {
            dbg_breaks[i] = a_u32(DBG_BREAK_PCS_OFFSET + i * 4u);
        }
        step_count = a_u32(DBG_STEP_COUNT_OFFSET);
        if ((dbg_flags & DBG_FLAG_RESUME) != 0u) {
            resumed = true;
            seq          = a_u32(DBG_SAVED_SEQ_OFFSET);
            record_count = a_u32(DBG_SAVED_RECORD_COUNT_OFFSET);
            pc  = a_u32(DBG_SAVED_PC_OFFSET);
            sp  = a_u32(DBG_SAVED_SP_OFFSET);
            csp = a_u32(DBG_SAVED_CSP_OFFSET);
            for (i = 0u; i < OPERAND_STACK_SIZE; i++) {
                stack[i] = a_u32(DBG_SAVED_STACK_OFFSET + i * 4u);
            }
            for (i = 0u; i < CALL_STACK_SIZE; i++) {
                callstack[i] = a_u32(DBG_SAVED_CALLS_OFFSET + i * 4u);
            }
        }
    }

    bool first_instruction = true;

    while (!halted) {
        if (steps_remaining == 0u) {
            a_w32(RAM_SENTINEL_OFFSET, SENTINEL_TIMEOUT);
            halted = true;
            break;
        }
        if (pc >= code_len) {
            a_w32(RAM_SENTINEL_OFFSET, SENTINEL_EXIT_MASK);
            seq++;
            halted = true;
            break;
        }
        if (dbg_on && !(first_instruction && resumed)) {
            bool hit = false;
            for (i = 0u; i < dbg_break_count; i++) {
                if (dbg_breaks[i] == pc) { hit = true; }
            }
            if (hit) {
                a_w32(RAM_SENTINEL_OFFSET, SENTINEL_DEBUG_BREAK);
                halted = true;
                break;
            }
        }
        steps_remaining--;

        uint opcode  = a_u8(code_off + pc);
        uint oplen   = operand_len_of(opcode);
        uint pc_next = pc + 1u + oplen;
        bool did_trap = false;
        uint trap_value = 0u;

        if (opcode == OP_NOP) {
            pc = pc_next;
        } else if (opcode == OP_HALT) {
            a_w32(RAM_SENTINEL_OFFSET,
                  SENTINEL_EXIT_MASK | (a_u8(code_off + pc + 1u) & 0xFFFFu));
            seq++;
            halted = true;
        } else if (opcode == OP_TRAP) {
            did_trap = true;
            trap_value = a_u8(code_off + pc + 1u);
        } else if (opcode == OP_PUSHI || opcode == OP_PUSHF) {
            stack[sp & 255u] = a_u32(code_off + pc + 1u);
            sp++;
            pc = pc_next;
        } else if (opcode == OP_DUP) {
            uint v = stack[(sp - 1u) & 255u];
            stack[sp & 255u] = v;
            sp++;
            pc = pc_next;
        } else if (opcode == OP_DROP) {
            sp--;
            pc = pc_next;
        } else if (opcode == OP_SWAP) {
            uint y = stack[(sp - 1u) & 255u];
            uint x = stack[(sp - 2u) & 255u];
            stack[(sp - 2u) & 255u] = y;
            stack[(sp - 1u) & 255u] = x;
            pc = pc_next;
        } else if (opcode >= OP_ADD && opcode <= OP_REM) {
            uint b = stack[(sp - 1u) & 255u];
            uint a = stack[(sp - 2u) & 255u];
            sp -= 2u;
            uint r = 0u;
            if (opcode == OP_ADD) {
                r = a + b;
            } else if (opcode == OP_SUB) {
                r = a - b;
            } else if (opcode == OP_MUL) {
                r = a * b;
            } else {
                int ia = asint(a);
                int ib = asint(b);
                if (ib == 0) {
                    did_trap = true;
                    trap_value = TRAP_DIV0;
                } else if (a == 0x80000000u && ib == -1) {
                    r = (opcode == OP_DIV) ? 0x80000000u : 0u;
                } else {
                    r = asuint((opcode == OP_DIV) ? (ia / ib) : (ia % ib));
                }
            }
            if (!did_trap) {
                stack[sp & 255u] = r;
                sp++;
                pc = pc_next;
            }
        } else if (opcode >= OP_FADD && opcode <= OP_FDIV) {
            float b = asfloat(stack[(sp - 1u) & 255u]);
            float a = asfloat(stack[(sp - 2u) & 255u]);
            sp -= 2u;
            float r = (opcode == OP_FADD) ? (a + b)
                    : (opcode == OP_FSUB) ? (a - b)
                    : (opcode == OP_FMUL) ? (a * b)
                                          : (a / b);
            stack[sp & 255u] = asuint(r);
            sp++;
            pc = pc_next;
        } else if (opcode >= OP_AND && opcode <= OP_SAR) {
            uint b = stack[(sp - 1u) & 255u];
            uint a = stack[(sp - 2u) & 255u];
            sp -= 2u;
            uint sh = b & 31u;
            uint r = (opcode == OP_AND) ? (a & b)
                   : (opcode == OP_OR)  ? (a | b)
                   : (opcode == OP_XOR) ? (a ^ b)
                   : (opcode == OP_SHL) ? (a << sh)
                   : (opcode == OP_SHR) ? (a >> sh)
                                        : asuint(asint(a) >> sh);
            stack[sp & 255u] = r;
            sp++;
            pc = pc_next;
        } else if (opcode >= OP_EQ && opcode <= OP_GE) {
            int b = asint(stack[(sp - 1u) & 255u]);
            int a = asint(stack[(sp - 2u) & 255u]);
            sp -= 2u;
            bool c = (opcode == OP_EQ) ? (a == b)
                   : (opcode == OP_NE) ? (a != b)
                   : (opcode == OP_LT) ? (a <  b)
                   : (opcode == OP_LE) ? (a <= b)
                   : (opcode == OP_GT) ? (a >  b)
                                       : (a >= b);
            stack[sp & 255u] = c ? 1u : 0u;
            sp++;
            pc = pc_next;
        } else if (opcode >= OP_FEQ && opcode <= OP_FGE) {
            float b = asfloat(stack[(sp - 1u) & 255u]);
            float a = asfloat(stack[(sp - 2u) & 255u]);
            sp -= 2u;
            bool c = (opcode == OP_FEQ) ? (a == b)
                   : (opcode == OP_FNE) ? (a != b)
                   : (opcode == OP_FLT) ? (a <  b)
                   : (opcode == OP_FLE) ? (a <= b)
                   : (opcode == OP_FGT) ? (a >  b)
                                        : (a >= b);
            stack[sp & 255u] = c ? 1u : 0u;
            sp++;
            pc = pc_next;
        } else if (opcode == OP_LOAD32) {
            uint offset = stack[(sp - 1u) & 255u];
            sp--;
            if (!bounds_ok(offset, 4u)) {
                did_trap = true;
                trap_value = TRAP_OOB;
            } else {
                stack[sp & 255u] = a_u32(offset);
                sp++;
                pc = pc_next;
            }
        } else if (opcode == OP_STORE32) {
            uint value  = stack[(sp - 1u) & 255u];
            uint offset = stack[(sp - 2u) & 255u];
            sp -= 2u;
            if (!bounds_ok(offset, 4u)) {
                did_trap = true;
                trap_value = TRAP_OOB;
            } else {
                a_w32(offset, value);
                pc = pc_next;
            }
        } else if (opcode == OP_LOAD8) {
            uint offset = stack[(sp - 1u) & 255u];
            sp--;
            if (!bounds_ok(offset, 1u)) {
                did_trap = true;
                trap_value = TRAP_OOB;
            } else {
                stack[sp & 255u] = a_u8(offset);
                sp++;
                pc = pc_next;
            }
        } else if (opcode == OP_STORE8) {
            uint value  = stack[(sp - 1u) & 255u];
            uint offset = stack[(sp - 2u) & 255u];
            sp -= 2u;
            if (!bounds_ok(offset, 1u)) {
                did_trap = true;
                trap_value = TRAP_OOB;
            } else {
                a_w8(offset, value);
                pc = pc_next;
            }
        } else if (opcode == OP_JMP) {
            pc = (uint)((int)pc_next + a_i16(code_off + pc + 1u));
        } else if (opcode == OP_JZ || opcode == OP_JNZ) {
            int rel = a_i16(code_off + pc + 1u);
            uint cond = stack[(sp - 1u) & 255u];
            sp--;
            bool take = (opcode == OP_JZ) ? (cond == 0u) : (cond != 0u);
            pc = take ? (uint)((int)pc_next + rel) : pc_next;
        } else if (opcode == OP_CALL) {
            uint target = a_u16(code_off + pc + 1u);
            if (csp >= CALL_STACK_SIZE) {
                did_trap = true;
                trap_value = TRAP_CALLOF;
            } else {
                callstack[csp] = pc_next;
                csp++;
                pc = target;
            }
        } else if (opcode == OP_RET) {
            if (csp == 0u) {
                a_w32(RAM_SENTINEL_OFFSET, SENTINEL_EXIT_MASK);
                seq++;
                halted = true;
            } else {
                csp--;
                pc = callstack[csp];
            }
        } else if (opcode == OP_SYS_PUTC) {
            uint ch = stack[(sp - 1u) & 255u];
            sp--;
            if (log_cap > 0u) {
                uint head = a_u32(LOG_HEAD_OFFSET);
                a_w8(LOG_DATA_OFFSET + (head % log_cap), ch);
                a_w32(LOG_HEAD_OFFSET, head + 1u);
            }
            seq++;
            pc = pc_next;
        } else if (opcode == OP_SYS_EXIT) {
            uint code_val = stack[(sp - 1u) & 255u];
            sp--;
            a_w32(RAM_SENTINEL_OFFSET, SENTINEL_EXIT_MASK | (code_val & 0xFFFFu));
            seq++;
            halted = true;
        } else if (opcode == OP_SYS_RESULT) {
            uint value    = stack[(sp - 1u) & 255u];
            uint pass_val = stack[(sp - 2u) & 255u];
            sp -= 2u;
            uint off = rec_base + record_count * RECORD_SIZE;
            a_w32(off,      seq);
            a_w32(off + 4u, pass_val);
            a_w32(off + 8u, value);
            record_count++;
            seq++;
            pc = pc_next;
        } else if (opcode == OP_TID) {
            stack[sp & 255u] = 0u; sp++; pc = pc_next;
        } else if (opcode == OP_NTID) {
            stack[sp & 255u] = 1u; sp++; pc = pc_next;
        } else if (opcode == OP_PARFOR) {
            pc = pc_next;
        } else {
            did_trap = true;
            trap_value = TRAP_OOB;
        }

        if (did_trap) {
            uint off = rec_base + record_count * RECORD_SIZE;
            a_w32(off,      seq);
            a_w32(off + 4u, 0u);
            a_w32(off + 8u, trap_value);
            record_count++;
            seq++;
            a_w32(RAM_SENTINEL_OFFSET, SENTINEL_EXIT_MASK | TRAP_OOB_EXIT_CODE);
            halted = true;
        }

        if (dbg_on) {
            step_count++;
            if (single_step && !halted) {
                a_w32(RAM_SENTINEL_OFFSET, SENTINEL_DEBUG_BREAK);
                halted = true;
            }
        }
        first_instruction = false;
    }

    if (dbg_on) {
        a_w32(DBG_SAVED_PC_OFFSET, pc);
        a_w32(DBG_SAVED_SP_OFFSET, sp);
        a_w32(DBG_SAVED_CSP_OFFSET, csp);
        a_w32(DBG_STEP_COUNT_OFFSET, step_count);
        a_w32(DBG_SAVED_SEQ_OFFSET, seq);
        a_w32(DBG_SAVED_RECORD_COUNT_OFFSET, record_count);
        for (i = 0u; i < OPERAND_STACK_SIZE; i++) {
            a_w32(DBG_SAVED_STACK_OFFSET + i * 4u, stack[i]);
        }
        for (i = 0u; i < CALL_STACK_SIZE; i++) {
            a_w32(DBG_SAVED_CALLS_OFFSET + i * 4u, callstack[i]);
        }
    }
}
