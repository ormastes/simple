/* Self-contained C11 SPIR-V 1.3 binary emitter for `lexical_vulkan_kernel.comp`.
 *
 * Host builds (Windows/Linux/macOS) may lack `glslc` / `glslangValidator`.
 * This generator emits a deterministic SPIR-V 1.3 compute shader (`LocalSize 64 1 1`)
 * with 3 StorageBuffer bindings (set 0: binding 0 `src_words[]`, binding 1
 * `block_desc[]`, binding 2 `out_words[]`) and 4-byte PushConstant `total_blocks`,
 * plus its SHA-256 sidecar and C header (`simple_gpu_lexical_spv_words[]`).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SPV_MAGIC 0x07230203u
#define SPV_VERSION_1_3 0x00010300u

enum {
    OP_EXT_INST_IMPORT = 11u,
    OP_MEMORY_MODEL = 14u,
    OP_ENTRY_POINT = 15u,
    OP_EXECUTION_MODE = 16u,
    OP_CAPABILITY = 17u,
    OP_TYPE_VOID = 19u,
    OP_TYPE_BOOL = 20u,
    OP_TYPE_INT = 21u,
    OP_TYPE_VECTOR = 23u,
    OP_TYPE_RUNTIME_ARRAY = 29u,
    OP_TYPE_STRUCT = 30u,
    OP_TYPE_POINTER = 32u,
    OP_TYPE_FUNCTION = 33u,
    OP_CONSTANT = 43u,
    OP_FUNCTION = 54u,
    OP_FUNCTION_END = 56u,
    OP_VARIABLE = 59u,
    OP_LOAD = 61u,
    OP_STORE = 62u,
    OP_ACCESS_CHAIN = 65u,
    OP_DECORATE = 71u,
    OP_MEMBER_DECORATE = 72u,
    OP_COMPOSITE_EXTRACT = 81u,
    OP_I_ADD = 128u,
    OP_I_MUL = 132u,
    OP_LOGICAL_OR = 166u,
    OP_SELECT = 169u,
    OP_I_EQUAL = 170u,
    OP_U_LESS_THAN = 176u,
    OP_SHIFT_RIGHT_LOGICAL = 194u,
    OP_SHIFT_LEFT_LOGICAL = 196u,
    OP_BITWISE_OR = 197u,
    OP_BITWISE_AND = 199u,
    OP_BIT_COUNT = 205u,
    OP_LOOP_MERGE = 246u,
    OP_SELECTION_MERGE = 247u,
    OP_LABEL = 248u,
    OP_BRANCH = 249u,
    OP_BRANCH_CONDITIONAL = 250u,
    OP_RETURN = 253u
};

enum {
    SC_INPUT = 1u,
    SC_FUNCTION = 7u,
    SC_PUSH_CONSTANT = 9u,
    SC_STORAGE_BUFFER = 12u
};

enum {
    DECO_BLOCK = 2u,
    DECO_ARRAY_STRIDE = 6u,
    DECO_BUILTIN = 11u,
    DECO_BINDING = 33u,
    DECO_DESCRIPTOR_SET = 34u,
    DECO_OFFSET = 35u
};

typedef struct {
    uint32_t *words;
    size_t len;
    size_t cap;
} WordBuf;

static void wb_push(WordBuf *b, uint32_t w) {
    if (b->len >= b->cap) {
        size_t ncap = b->cap ? b->cap * 2u : 256u;
        uint32_t *nw = (uint32_t *)realloc(b->words, ncap * sizeof(uint32_t));
        if (!nw) {
            fprintf(stderr, "gen_lexical_vulkan_spv: out of memory\n");
            exit(1);
        }
        b->words = nw;
        b->cap = ncap;
    }
    b->words[b->len++] = w;
}

static void wb_append(WordBuf *dst, const WordBuf *src) {
    for (size_t i = 0; i < src->len; i++) {
        wb_push(dst, src->words[i]);
    }
}

static void wb_inst(WordBuf *b, uint32_t op, const uint32_t *ops, size_t n) {
    wb_push(b, ((uint32_t)(n + 1u) << 16u) | (op & 0xFFFFu));
    for (size_t i = 0; i < n; i++) {
        wb_push(b, ops[i]);
    }
}

static void wb_inst0(WordBuf *b, uint32_t op) { wb_inst(b, op, NULL, 0u); }
static void wb_inst1(WordBuf *b, uint32_t op, uint32_t a) {
    uint32_t ops[1] = {a};
    wb_inst(b, op, ops, 1u);
}
static void wb_inst2(WordBuf *b, uint32_t op, uint32_t a, uint32_t c) {
    uint32_t ops[2] = {a, c};
    wb_inst(b, op, ops, 2u);
}
static void wb_inst3(WordBuf *b, uint32_t op, uint32_t a, uint32_t c, uint32_t d) {
    uint32_t ops[3] = {a, c, d};
    wb_inst(b, op, ops, 3u);
}
static void wb_inst4(WordBuf *b, uint32_t op, uint32_t a, uint32_t c, uint32_t d, uint32_t e) {
    uint32_t ops[4] = {a, c, d, e};
    wb_inst(b, op, ops, 4u);
}
static void wb_inst5(WordBuf *b, uint32_t op, uint32_t a, uint32_t c, uint32_t d, uint32_t e, uint32_t f) {
    uint32_t ops[5] = {a, c, d, e, f};
    wb_inst(b, op, ops, 5u);
}

static void wb_push_str(WordBuf *b, const char *s) {
    size_t len = strlen(s);
    size_t nwords = (len + 4u) / 4u;
    for (size_t wi = 0; wi < nwords; wi++) {
        uint32_t w = 0u;
        for (size_t bi = 0; bi < 4u; bi++) {
            size_t idx = wi * 4u + bi;
            uint32_t ch = (idx <= len) ? (uint8_t)s[idx] : 0u;
            w |= (ch << (bi * 8u));
        }
        wb_push(b, w);
    }
}

typedef struct {
    uint32_t next_id;
    WordBuf caps;
    WordBuf imports;
    WordBuf memmodel;
    WordBuf entry;
    WordBuf modes;
    WordBuf annot;
    WordBuf types;
    WordBuf code;

    uint32_t t_void;
    uint32_t t_bool;
    uint32_t t_u32;
    uint32_t t_uvec3;
    uint32_t t_rt_arr;
    uint32_t t_ssbo;
    uint32_t t_pc;
    uint32_t t_fn_void;

    uint32_t p_in_uvec3;
    uint32_t p_pc_struct;
    uint32_t p_pc_u32;
    uint32_t p_ssbo_struct;
    uint32_t p_ssbo_u32;
    uint32_t p_fn_u32;
} SpvGen;

static uint32_t spv_id(SpvGen *g) { return g->next_id++; }

static uint32_t spv_const_u32(SpvGen *g, uint32_t val) {
    uint32_t id = spv_id(g);
    wb_inst3(&g->types, OP_CONSTANT, g->t_u32, id, val);
    return id;
}

static uint32_t spv_r2(SpvGen *g, uint32_t op, uint32_t ty, uint32_t a, uint32_t b) {
    uint32_t id = spv_id(g);
    wb_inst4(&g->code, op, ty, id, a, b);
    return id;
}

static uint32_t spv_load(SpvGen *g, uint32_t ty, uint32_t ptr) {
    uint32_t id = spv_id(g);
    wb_inst3(&g->code, OP_LOAD, ty, id, ptr);
    return id;
}

static void spv_store(SpvGen *g, uint32_t ptr, uint32_t val) {
    wb_inst2(&g->code, OP_STORE, ptr, val);
}

static uint32_t spv_ac1(SpvGen *g, uint32_t ptr_ty, uint32_t base, uint32_t i0) {
    uint32_t id = spv_id(g);
    wb_inst4(&g->code, OP_ACCESS_CHAIN, ptr_ty, id, base, i0);
    return id;
}

static uint32_t spv_ac2(SpvGen *g, uint32_t ptr_ty, uint32_t base, uint32_t i0, uint32_t i1) {
    uint32_t id = spv_id(g);
    wb_inst5(&g->code, OP_ACCESS_CHAIN, ptr_ty, id, base, i0, i1);
    return id;
}

static void emit_accum(SpvGen *g, uint32_t cond, uint32_t bit, uint32_t c_0, uint32_t v_mask) {
    uint32_t add_v = spv_id(g);
    wb_inst5(&g->code, OP_SELECT, g->t_u32, add_v, cond, bit, c_0);
    uint32_t cur_v = spv_load(g, g->t_u32, v_mask);
    uint32_t nxt_v = spv_r2(g, OP_BITWISE_OR, g->t_u32, cur_v, add_v);
    spv_store(g, v_mask, nxt_v);
}

static void build_spv(WordBuf *out) {
    SpvGen g;
    memset(&g, 0, sizeof(g));
    g.next_id = 1u;

    uint32_t glsl_id = spv_id(&g);
    wb_inst1(&g.caps, OP_CAPABILITY, 1u); /* Shader */

    {
        WordBuf tmp = {0};
        wb_push(&tmp, glsl_id);
        wb_push_str(&tmp, "GLSL.std.450");
        wb_inst(&g.imports, OP_EXT_INST_IMPORT, tmp.words, tmp.len);
        free(tmp.words);
    }

    wb_inst2(&g.memmodel, OP_MEMORY_MODEL, 0u, 1u); /* Logical, GLSL450 */

    /* Types */
    g.t_void = spv_id(&g);
    wb_inst1(&g.types, OP_TYPE_VOID, g.t_void);

    g.t_bool = spv_id(&g);
    wb_inst1(&g.types, OP_TYPE_BOOL, g.t_bool);

    g.t_u32 = spv_id(&g);
    wb_inst3(&g.types, OP_TYPE_INT, g.t_u32, 32u, 0u);

    g.t_uvec3 = spv_id(&g);
    wb_inst3(&g.types, OP_TYPE_VECTOR, g.t_uvec3, g.t_u32, 3u);

    g.t_rt_arr = spv_id(&g);
    wb_inst2(&g.types, OP_TYPE_RUNTIME_ARRAY, g.t_rt_arr, g.t_u32);
    wb_inst3(&g.annot, OP_DECORATE, g.t_rt_arr, DECO_ARRAY_STRIDE, 4u);

    g.t_ssbo = spv_id(&g);
    wb_inst2(&g.types, OP_TYPE_STRUCT, g.t_ssbo, g.t_rt_arr);
    wb_inst2(&g.annot, OP_DECORATE, g.t_ssbo, DECO_BLOCK);
    wb_inst4(&g.annot, OP_MEMBER_DECORATE, g.t_ssbo, 0u, DECO_OFFSET, 0u);

    g.t_pc = spv_id(&g);
    wb_inst2(&g.types, OP_TYPE_STRUCT, g.t_pc, g.t_u32);
    wb_inst2(&g.annot, OP_DECORATE, g.t_pc, DECO_BLOCK);
    wb_inst4(&g.annot, OP_MEMBER_DECORATE, g.t_pc, 0u, DECO_OFFSET, 0u);

    g.t_fn_void = spv_id(&g);
    wb_inst2(&g.types, OP_TYPE_FUNCTION, g.t_fn_void, g.t_void);

    g.p_in_uvec3 = spv_id(&g);
    wb_inst3(&g.types, OP_TYPE_POINTER, g.p_in_uvec3, SC_INPUT, g.t_uvec3);

    g.p_pc_struct = spv_id(&g);
    wb_inst3(&g.types, OP_TYPE_POINTER, g.p_pc_struct, SC_PUSH_CONSTANT, g.t_pc);

    g.p_pc_u32 = spv_id(&g);
    wb_inst3(&g.types, OP_TYPE_POINTER, g.p_pc_u32, SC_PUSH_CONSTANT, g.t_u32);

    g.p_ssbo_struct = spv_id(&g);
    wb_inst3(&g.types, OP_TYPE_POINTER, g.p_ssbo_struct, SC_STORAGE_BUFFER, g.t_ssbo);

    g.p_ssbo_u32 = spv_id(&g);
    wb_inst3(&g.types, OP_TYPE_POINTER, g.p_ssbo_u32, SC_STORAGE_BUFFER, g.t_u32);

    g.p_fn_u32 = spv_id(&g);
    wb_inst3(&g.types, OP_TYPE_POINTER, g.p_fn_u32, SC_FUNCTION, g.t_u32);

    /* Constants */
    uint32_t c_0 = spv_const_u32(&g, 0u);
    uint32_t c_1 = spv_const_u32(&g, 1u);
    uint32_t c_2 = spv_const_u32(&g, 2u);
    uint32_t c_3 = spv_const_u32(&g, 3u);
    uint32_t c_4 = spv_const_u32(&g, 4u);
    uint32_t c_5 = spv_const_u32(&g, 5u);
    uint32_t c_6 = spv_const_u32(&g, 6u);
    uint32_t c_7 = spv_const_u32(&g, 7u);
    uint32_t c_8 = spv_const_u32(&g, 8u);
    uint32_t c_9 = spv_const_u32(&g, 9u);
    uint32_t c_10 = spv_const_u32(&g, 10u);
    uint32_t c_11 = spv_const_u32(&g, 11u);
    uint32_t c_12 = spv_const_u32(&g, 12u);
    uint32_t c_32 = spv_const_u32(&g, 32u);
    uint32_t c_255 = spv_const_u32(&g, 255u);

    uint32_t c_sq = spv_const_u32(&g, 0x27u);
    uint32_t c_dq = spv_const_u32(&g, 0x22u);
    uint32_t c_bs = spv_const_u32(&g, 0x5Cu);
    uint32_t c_hash = spv_const_u32(&g, 0x23u);
    uint32_t c_nl = spv_const_u32(&g, 0x0Au);
    uint32_t c_slash = spv_const_u32(&g, 0x2Fu);
    uint32_t c_star = spv_const_u32(&g, 0x2Au);
    uint32_t c_lbrace = spv_const_u32(&g, 0x7Bu);
    uint32_t c_rbrace = spv_const_u32(&g, 0x7Du);
    uint32_t c_lparen = spv_const_u32(&g, 40u);
    uint32_t c_rparen = spv_const_u32(&g, 41u);
    uint32_t c_lbrack = spv_const_u32(&g, 91u);
    uint32_t c_rbrack = spv_const_u32(&g, 93u);
    uint32_t c_comma = spv_const_u32(&g, 44u);
    uint32_t c_colon = spv_const_u32(&g, 58u);

    /* Global variables */
    uint32_t var_gid = spv_id(&g);
    wb_inst3(&g.types, OP_VARIABLE, g.p_in_uvec3, var_gid, SC_INPUT);
    wb_inst3(&g.annot, OP_DECORATE, var_gid, DECO_BUILTIN, 28u); /* GlobalInvocationId */

    uint32_t var_pc = spv_id(&g);
    wb_inst3(&g.types, OP_VARIABLE, g.p_pc_struct, var_pc, SC_PUSH_CONSTANT);

    uint32_t var_src = spv_id(&g);
    wb_inst3(&g.types, OP_VARIABLE, g.p_ssbo_struct, var_src, SC_STORAGE_BUFFER);
    wb_inst3(&g.annot, OP_DECORATE, var_src, DECO_DESCRIPTOR_SET, 0u);
    wb_inst3(&g.annot, OP_DECORATE, var_src, DECO_BINDING, 0u);

    uint32_t var_desc = spv_id(&g);
    wb_inst3(&g.types, OP_VARIABLE, g.p_ssbo_struct, var_desc, SC_STORAGE_BUFFER);
    wb_inst3(&g.annot, OP_DECORATE, var_desc, DECO_DESCRIPTOR_SET, 0u);
    wb_inst3(&g.annot, OP_DECORATE, var_desc, DECO_BINDING, 1u);

    uint32_t var_out = spv_id(&g);
    wb_inst3(&g.types, OP_VARIABLE, g.p_ssbo_struct, var_out, SC_STORAGE_BUFFER);
    wb_inst3(&g.annot, OP_DECORATE, var_out, DECO_DESCRIPTOR_SET, 0u);
    wb_inst3(&g.annot, OP_DECORATE, var_out, DECO_BINDING, 2u);

    /* Entry point */
    uint32_t main_id = spv_id(&g);
    {
        WordBuf tmp = {0};
        wb_push(&tmp, 5u); /* GLCompute */
        wb_push(&tmp, main_id);
        wb_push_str(&tmp, "main");
        wb_push(&tmp, var_gid);
        wb_inst(&g.entry, OP_ENTRY_POINT, tmp.words, tmp.len);
        free(tmp.words);
    }
    wb_inst5(&g.modes, OP_EXECUTION_MODE, main_id, 17u, 64u, 1u, 1u); /* LocalSize 64 1 1 */

    /* Function body */
    uint32_t lbl_entry = spv_id(&g);
    uint32_t lbl_work = spv_id(&g);
    uint32_t lbl_loop_hdr = spv_id(&g);
    uint32_t lbl_loop_cond = spv_id(&g);
    uint32_t lbl_loop_body = spv_id(&g);
    uint32_t lbl_loop_cont = spv_id(&g);
    uint32_t lbl_loop_merge = spv_id(&g);
    uint32_t lbl_exit = spv_id(&g);

    wb_inst4(&g.code, OP_FUNCTION, g.t_void, main_id, 0u, g.t_fn_void);
    wb_inst1(&g.code, OP_LABEL, lbl_entry);

    uint32_t v_i = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_i, SC_FUNCTION);
    uint32_t v_sq = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_sq, SC_FUNCTION);
    uint32_t v_dq = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_dq, SC_FUNCTION);
    uint32_t v_bs = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_bs, SC_FUNCTION);
    uint32_t v_hash = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_hash, SC_FUNCTION);
    uint32_t v_nl = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_nl, SC_FUNCTION);
    uint32_t v_slash = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_slash, SC_FUNCTION);
    uint32_t v_star = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_star, SC_FUNCTION);
    uint32_t v_braces = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_braces, SC_FUNCTION);
    uint32_t v_struct = spv_id(&g); wb_inst3(&g.code, OP_VARIABLE, g.p_fn_u32, v_struct, SC_FUNCTION);

    uint32_t gid_vec = spv_load(&g, g.t_uvec3, var_gid);
    uint32_t gid = spv_id(&g);
    wb_inst4(&g.code, OP_COMPOSITE_EXTRACT, g.t_u32, gid, gid_vec, 0u);

    uint32_t pc_ptr = spv_ac1(&g, g.p_pc_u32, var_pc, c_0);
    uint32_t total_blocks = spv_load(&g, g.t_u32, pc_ptr);
    uint32_t in_bounds = spv_r2(&g, OP_U_LESS_THAN, g.t_bool, gid, total_blocks);
    wb_inst2(&g.code, OP_SELECTION_MERGE, lbl_exit, 0u);
    wb_inst3(&g.code, OP_BRANCH_CONDITIONAL, in_bounds, lbl_work, lbl_exit);

    /* Work block */
    wb_inst1(&g.code, OP_LABEL, lbl_work);
    uint32_t desc_base = spv_r2(&g, OP_I_MUL, g.t_u32, gid, c_4);
    uint32_t desc_i1 = spv_r2(&g, OP_I_ADD, g.t_u32, desc_base, c_1);
    uint32_t desc_i2 = spv_r2(&g, OP_I_ADD, g.t_u32, desc_base, c_2);
    uint32_t byte_off = spv_load(&g, g.t_u32, spv_ac2(&g, g.p_ssbo_u32, var_desc, c_0, desc_base));
    uint32_t vb_raw = spv_load(&g, g.t_u32, spv_ac2(&g, g.p_ssbo_u32, var_desc, c_0, desc_i1));
    uint32_t file_idx = spv_load(&g, g.t_u32, spv_ac2(&g, g.p_ssbo_u32, var_desc, c_0, desc_i2));
    uint32_t vb_lt = spv_r2(&g, OP_U_LESS_THAN, g.t_bool, vb_raw, c_32);
    uint32_t valid_bytes = spv_id(&g);
    wb_inst5(&g.code, OP_SELECT, g.t_u32, valid_bytes, vb_lt, vb_raw, c_32);

    spv_store(&g, v_i, c_0);
    spv_store(&g, v_sq, c_0);
    spv_store(&g, v_dq, c_0);
    spv_store(&g, v_bs, c_0);
    spv_store(&g, v_hash, c_0);
    spv_store(&g, v_nl, c_0);
    spv_store(&g, v_slash, c_0);
    spv_store(&g, v_star, c_0);
    spv_store(&g, v_braces, c_0);
    spv_store(&g, v_struct, c_0);
    wb_inst1(&g.code, OP_BRANCH, lbl_loop_hdr);

    /* Loop header */
    wb_inst1(&g.code, OP_LABEL, lbl_loop_hdr);
    wb_inst3(&g.code, OP_LOOP_MERGE, lbl_loop_merge, lbl_loop_cont, 0u);
    wb_inst1(&g.code, OP_BRANCH, lbl_loop_cond);

    /* Loop condition */
    wb_inst1(&g.code, OP_LABEL, lbl_loop_cond);
    uint32_t i_cur = spv_load(&g, g.t_u32, v_i);
    uint32_t loop_cond = spv_r2(&g, OP_U_LESS_THAN, g.t_bool, i_cur, valid_bytes);
    wb_inst3(&g.code, OP_BRANCH_CONDITIONAL, loop_cond, lbl_loop_body, lbl_loop_merge);

    /* Loop body */
    wb_inst1(&g.code, OP_LABEL, lbl_loop_body);
    uint32_t pos = spv_r2(&g, OP_I_ADD, g.t_u32, byte_off, i_cur);
    uint32_t widx = spv_r2(&g, OP_SHIFT_RIGHT_LOGICAL, g.t_u32, pos, c_2);
    uint32_t boff = spv_r2(&g, OP_BITWISE_AND, g.t_u32, pos, c_3);
    uint32_t shamt = spv_r2(&g, OP_SHIFT_LEFT_LOGICAL, g.t_u32, boff, c_3);
    uint32_t src_ptr = spv_ac2(&g, g.p_ssbo_u32, var_src, c_0, widx);
    uint32_t word = spv_load(&g, g.t_u32, src_ptr);
    uint32_t shifted = spv_r2(&g, OP_SHIFT_RIGHT_LOGICAL, g.t_u32, word, shamt);
    uint32_t b = spv_r2(&g, OP_BITWISE_AND, g.t_u32, shifted, c_255);
    uint32_t bit = spv_r2(&g, OP_SHIFT_LEFT_LOGICAL, g.t_u32, c_1, i_cur);

    emit_accum(&g, spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_sq), bit, c_0, v_sq);
    emit_accum(&g, spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_dq), bit, c_0, v_dq);
    emit_accum(&g, spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_bs), bit, c_0, v_bs);
    emit_accum(&g, spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_hash), bit, c_0, v_hash);
    emit_accum(&g, spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_nl), bit, c_0, v_nl);
    emit_accum(&g, spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_slash), bit, c_0, v_slash);
    emit_accum(&g, spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_star), bit, c_0, v_star);

    uint32_t c_lb = spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_lbrace);
    uint32_t c_rb = spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_rbrace);
    uint32_t c_braces = spv_r2(&g, OP_LOGICAL_OR, g.t_bool, c_lb, c_rb);
    emit_accum(&g, c_braces, bit, c_0, v_braces);

    uint32_t c_lp = spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_lparen);
    uint32_t c_rp = spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_rparen);
    uint32_t c_lk = spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_lbrack);
    uint32_t c_rk = spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_rbrack);
    uint32_t c_cm = spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_comma);
    uint32_t c_cl = spv_r2(&g, OP_I_EQUAL, g.t_bool, b, c_colon);
    uint32_t c_s0 = spv_r2(&g, OP_LOGICAL_OR, g.t_bool, c_braces, c_lp);
    uint32_t c_s1 = spv_r2(&g, OP_LOGICAL_OR, g.t_bool, c_rp, c_lk);
    uint32_t c_s2 = spv_r2(&g, OP_LOGICAL_OR, g.t_bool, c_rk, c_cm);
    uint32_t c_s01 = spv_r2(&g, OP_LOGICAL_OR, g.t_bool, c_s0, c_s1);
    uint32_t c_s2c = spv_r2(&g, OP_LOGICAL_OR, g.t_bool, c_s2, c_cl);
    uint32_t c_struct = spv_r2(&g, OP_LOGICAL_OR, g.t_bool, c_s01, c_s2c);
    emit_accum(&g, c_struct, bit, c_0, v_struct);
    wb_inst1(&g.code, OP_BRANCH, lbl_loop_cont);

    /* Loop continue */
    wb_inst1(&g.code, OP_LABEL, lbl_loop_cont);
    uint32_t i_cur2 = spv_load(&g, g.t_u32, v_i);
    uint32_t i_next = spv_r2(&g, OP_I_ADD, g.t_u32, i_cur2, c_1);
    spv_store(&g, v_i, i_next);
    wb_inst1(&g.code, OP_BRANCH, lbl_loop_hdr);

    /* Loop merge: write 12 output words */
    wb_inst1(&g.code, OP_LABEL, lbl_loop_merge);
    uint32_t m_sq = spv_load(&g, g.t_u32, v_sq);
    uint32_t m_dq = spv_load(&g, g.t_u32, v_dq);
    uint32_t m_bs = spv_load(&g, g.t_u32, v_bs);
    uint32_t m_hash = spv_load(&g, g.t_u32, v_hash);
    uint32_t m_nl = spv_load(&g, g.t_u32, v_nl);
    uint32_t m_slash = spv_load(&g, g.t_u32, v_slash);
    uint32_t m_star = spv_load(&g, g.t_u32, v_star);
    uint32_t m_braces = spv_load(&g, g.t_u32, v_braces);
    uint32_t m_struct = spv_load(&g, g.t_u32, v_struct);

    uint32_t str_cnt = spv_id(&g);
    wb_inst3(&g.code, OP_BIT_COUNT, g.t_u32, str_cnt, m_struct);

    uint32_t out_base = spv_r2(&g, OP_I_MUL, g.t_u32, gid, c_12);
    const uint32_t c_offs[12] = {c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11};
    const uint32_t vals[12] = {
        valid_bytes, m_sq, m_dq, m_bs, m_hash, m_nl,
        m_slash, m_star, m_braces, m_struct, str_cnt, file_idx
    };
    for (int k = 0; k < 12; k++) {
        uint32_t idx = (k == 0) ? out_base : spv_r2(&g, OP_I_ADD, g.t_u32, out_base, c_offs[k]);
        spv_store(&g, spv_ac2(&g, g.p_ssbo_u32, var_out, c_0, idx), vals[k]);
    }
    wb_inst1(&g.code, OP_BRANCH, lbl_exit);

    /* Exit */
    wb_inst1(&g.code, OP_LABEL, lbl_exit);
    wb_inst0(&g.code, OP_RETURN);
    wb_inst0(&g.code, OP_FUNCTION_END);

    /* Assemble final SPIR-V 1.3 binary */
    wb_push(out, SPV_MAGIC);
    wb_push(out, SPV_VERSION_1_3);
    wb_push(out, 0u);
    wb_push(out, g.next_id);
    wb_push(out, 0u);
    wb_append(out, &g.caps);
    wb_append(out, &g.imports);
    wb_append(out, &g.memmodel);
    wb_append(out, &g.entry);
    wb_append(out, &g.modes);
    wb_append(out, &g.annot);
    wb_append(out, &g.types);
    wb_append(out, &g.code);

    free(g.caps.words);
    free(g.imports.words);
    free(g.memmodel.words);
    free(g.entry.words);
    free(g.modes.words);
    free(g.annot.words);
    free(g.types.words);
    free(g.code.words);
}

/* Minimal self-contained SHA-256 (FIPS 180-4) for .spv.sha256 sidecar. */
static uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }

static void sha256_bytes(const uint8_t *data, size_t len, uint8_t digest[32]) {
    static const uint32_t K[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    uint32_t H[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    size_t padded_len = ((len + 9u + 63u) / 64u) * 64u;
    uint8_t *buf = (uint8_t *)calloc(1u, padded_len);
    if (!buf) exit(1);
    if (len > 0u) memcpy(buf, data, len);
    buf[len] = 0x80u;
    uint64_t bit_len = (uint64_t)len * 8ULL;
    for (int i = 0; i < 8; i++) {
        buf[padded_len - 1u - (size_t)i] = (uint8_t)((bit_len >> (i * 8)) & 0xFFu);
    }
    for (size_t off = 0; off < padded_len; off += 64u) {
        uint32_t W[64];
        for (int i = 0; i < 16; i++) {
            const uint8_t *p = buf + off + (size_t)i * 4u;
            W[i] = ((uint32_t)p[0] << 24u) | ((uint32_t)p[1] << 16u) |
                   ((uint32_t)p[2] << 8u) | (uint32_t)p[3];
        }
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr32(W[i - 15], 7u) ^ rotr32(W[i - 15], 18u) ^ (W[i - 15] >> 3u);
            uint32_t s1 = rotr32(W[i - 2], 17u) ^ rotr32(W[i - 2], 19u) ^ (W[i - 2] >> 10u);
            W[i] = W[i - 16] + s0 + W[i - 7] + s1;
        }
        uint32_t a = H[0], b = H[1], c = H[2], d = H[3];
        uint32_t e = H[4], f = H[5], g = H[6], h = H[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t temp1 = h + S1 + ch + K[i] + W[i];
            uint32_t S0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t temp2 = S0 + maj;
            h = g; g = f; f = e; e = d + temp1;
            d = c; c = b; b = a; a = temp1 + temp2;
        }
        H[0] += a; H[1] += b; H[2] += c; H[3] += d;
        H[4] += e; H[5] += f; H[6] += g; H[7] += h;
    }
    free(buf);
    for (int i = 0; i < 8; i++) {
        digest[i * 4 + 0] = (uint8_t)((H[i] >> 24u) & 0xFFu);
        digest[i * 4 + 1] = (uint8_t)((H[i] >> 16u) & 0xFFu);
        digest[i * 4 + 2] = (uint8_t)((H[i] >> 8u) & 0xFFu);
        digest[i * 4 + 3] = (uint8_t)(H[i] & 0xFFu);
    }
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s <out.spv> <out_spv.h>\n", argv[0]);
        return 2;
    }
    const char *spv_path = argv[1];
    const char *hdr_path = argv[2];

    WordBuf spv = {0};
    build_spv(&spv);

    /* Write little-endian .spv binary */
    size_t byte_len = spv.len * 4u;
    uint8_t *bytes = (uint8_t *)malloc(byte_len);
    if (!bytes) return 1;
    for (size_t i = 0; i < spv.len; i++) {
        uint32_t w = spv.words[i];
        bytes[i * 4u + 0u] = (uint8_t)(w & 0xFFu);
        bytes[i * 4u + 1u] = (uint8_t)((w >> 8u) & 0xFFu);
        bytes[i * 4u + 2u] = (uint8_t)((w >> 16u) & 0xFFu);
        bytes[i * 4u + 3u] = (uint8_t)((w >> 24u) & 0xFFu);
    }

    FILE *fspv = fopen(spv_path, "wb");
    if (!fspv || fwrite(bytes, 1u, byte_len, fspv) != byte_len) {
        fprintf(stderr, "failed to write %s\n", spv_path);
        return 1;
    }
    fclose(fspv);

    uint8_t digest[32];
    sha256_bytes(bytes, byte_len, digest);
    char sha_hex[65];
    for (int i = 0; i < 32; i++) {
        snprintf(sha_hex + i * 2, 3u, "%02x", digest[i]);
    }
    sha_hex[64] = '\0';

    size_t spv_path_len = strlen(spv_path);
    char *sha_path = (char *)malloc(spv_path_len + 8u);
    if (!sha_path) return 1;
    snprintf(sha_path, spv_path_len + 8u, "%s.sha256", spv_path);
    FILE *fsha = fopen(sha_path, "wb");
    if (!fsha) {
        fprintf(stderr, "failed to write %s\n", sha_path);
        return 1;
    }
    fprintf(fsha, "%s\n", sha_hex);
    fclose(fsha);
    free(sha_path);

    FILE *fhdr = fopen(hdr_path, "wb");
    if (!fhdr) {
        fprintf(stderr, "failed to write %s\n", hdr_path);
        return 1;
    }
    fprintf(fhdr, "/* Auto-generated SPIR-V 1.3 binary from lexical_vulkan_kernel.comp (sha256=%s). */\n", sha_hex);
    fprintf(fhdr, "#ifndef SIMPLE_GPU_LEXICAL_VULKAN_SPV_H\n");
    fprintf(fhdr, "#define SIMPLE_GPU_LEXICAL_VULKAN_SPV_H\n\n");
    fprintf(fhdr, "#include <stddef.h>\n#include <stdint.h>\n\n");
    fprintf(fhdr, "static const uint32_t simple_gpu_lexical_spv_words[%zu] = {\n", spv.len);
    for (size_t i = 0; i < spv.len; i++) {
        if (i % 8u == 0u) fprintf(fhdr, "    ");
        fprintf(fhdr, "0x%08Xu%s", spv.words[i], (i + 1u < spv.len) ? "," : "");
        if ((i % 8u == 7u) || (i + 1u == spv.len)) fprintf(fhdr, "\n");
        else fprintf(fhdr, " ");
    }
    fprintf(fhdr, "};\n\n");
    fprintf(fhdr, "static const size_t simple_gpu_lexical_spv_word_count = %zuu;\n\n", spv.len);
    fprintf(fhdr, "#endif\n");
    fclose(fhdr);

    free(bytes);
    free(spv.words);
    return 0;
}
