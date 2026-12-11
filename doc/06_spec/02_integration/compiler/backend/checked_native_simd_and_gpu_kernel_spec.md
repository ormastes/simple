# checked_native_simd_and_gpu_kernel_spec

> Integration specification covering Track 3 parallel edge-move cycle resolution, x86-64 SysV

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# checked_native_simd_and_gpu_kernel_spec

Integration specification covering Track 3 parallel edge-move cycle resolution, x86-64 SysV

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/backend/checked_native_simd_and_gpu_kernel_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Integration specification covering Track 3 parallel edge-move cycle resolution, x86-64 SysV
ABI classification, post-regalloc machine verification, two-stage semantic origin PC maps,
masked u32 SIMD legalization across 4 ISAs, and the worked u32 odd+1 GPU kernel and staged
lease lifecycle.

Scope: compiler.backend.native.checked_native_pilot_v1, std.common.rt_base.codegen_contracts_v1
Requirements: REQ-CG-004, REQ-CG-007, REQ-CG-008, REQ-CG-010, REQ-CG-011, REQ-CG-012, REQ-CG-013, REQ-CG-017, REQ-CG-018, REQ-CG-019, REQ-CG-020, REQ-CG-021, REQ-CG-022, REQ-CG-023
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/02_integration/compiler/backend/checked_native_simd_and_gpu_kernel_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### resolves parallel edge-move swap/3-cycles and classifies x86-64 SysV ABI with hidden sret and 8 args

_Section: Primary workflow_

- Simulate 2-register swap and 3-register cycle across 0..8 iterations and classify 8-arg SysV calls
   - Expected: swap0[1] equals `10) # explained: 0 swap steps leaves r1 at initial value 10`
   - Expected: swap1[1] equals `20) # explained: 1 swap step moves initial r2=20 into r1`
   - Expected: swap1[2] equals `10) # explained: 1 swap step moves initial r1=10 into r2 via scratch r99`
   - Expected: swap2[1] equals `10) # explained: 2 swap steps restore r1 to initial value 10`
   - Expected: swap8[1] equals `10) # explained: even 8 swap steps restore r1 to initial value 10`
   - Expected: swap8[2] equals `20) # explained: even 8 swap steps restore r2 to initial value 20`
   - Expected: rot1[1] equals `200) # explained: 1 rotation shifts r2=200 into r1`
   - Expected: rot1[2] equals `300) # explained: 1 rotation shifts r3=300 into r2`
   - Expected: rot1[3] equals `100) # explained: 1 rotation shifts r1=100 into r3`
   - Expected: rot3[1] equals `100) # explained: 3-cycle returns r1 to initial 100 after 3 steps`
   - Expected: rot7[1] equals `200) # explained: 7 mod 3 = 1 rotation places 200 in r1`
   - Expected: sret_slots.len() equals `9) # explained: hidden sret pointer plus 8 call arguments yield 9 slots`
   - Expected: sysv_arg_kind_name_v1(sret_slots[0].kind) equals `hidden_sret_ptr`
   - Expected: sret_slots[0].reg_name equals `rdi`
   - Expected: sret_slots[1].reg_name equals `rsi`
   - Expected: sret_slots[5].reg_name equals `r9`
   - Expected: sysv_arg_kind_name_v1(sret_slots[6].kind) equals `stack_slot`
   - Expected: sret_slots[6].stack_offset equals `0) # explained: first overflow arg starts at rsp+0`
   - Expected: sret_slots[8].stack_offset equals `16) # explained: third 8-byte stack arg sits at rsp+16`
   - Expected: sysv_outgoing_stack_bytes_v1(sret_slots) equals `32) # explained: 3 stack slots (24 bytes) rounded up to 16-byte SysV alignmen... (full value in folded executable source)`
   - Expected: norm_slots.len() equals `8) # explained: direct register-return 8-arg call produces 8 slots`
   - Expected: sysv_outgoing_stack_bytes_v1(norm_slots) equals `16) # explained: 2 overflow stack args occupy 16 aligned bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 57 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CG-017
# @req REQ-CG-018
step("Simulate 2-register swap and 3-register cycle across 0..8 iterations and classify 8-arg SysV calls")
val swap_moves = resolve_parallel_edge_moves_v1(
    [ParallelMovePairV1(dst_reg: 1, src_reg: 2), ParallelMovePairV1(dst_reg: 2, src_reg: 1)],
    99
)
val rot_moves = resolve_parallel_edge_moves_v1(
    [
        ParallelMovePairV1(dst_reg: 1, src_reg: 2),
        ParallelMovePairV1(dst_reg: 2, src_reg: 3),
        ParallelMovePairV1(dst_reg: 3, src_reg: 1)
    ],
    99
)
var init2: Dict<i64, i64> = {}
init2[1] = 10
init2[2] = 20
val swap0 = simulate_parallel_moves_v1(init2, swap_moves, 0)
val swap1 = simulate_parallel_moves_v1(init2, swap_moves, 1)
val swap2 = simulate_parallel_moves_v1(init2, swap_moves, 2)
val swap8 = simulate_parallel_moves_v1(init2, swap_moves, 8)
expect(swap0[1]).to_equal(10) # explained: 0 swap steps leaves r1 at initial value 10
expect(swap1[1]).to_equal(20) # explained: 1 swap step moves initial r2=20 into r1
expect(swap1[2]).to_equal(10) # explained: 1 swap step moves initial r1=10 into r2 via scratch r99
expect(swap2[1]).to_equal(10) # explained: 2 swap steps restore r1 to initial value 10
expect(swap8[1]).to_equal(10) # explained: even 8 swap steps restore r1 to initial value 10
expect(swap8[2]).to_equal(20) # explained: even 8 swap steps restore r2 to initial value 20

var init3: Dict<i64, i64> = {}
init3[1] = 100
init3[2] = 200
init3[3] = 300
val rot1 = simulate_parallel_moves_v1(init3, rot_moves, 1)
val rot3 = simulate_parallel_moves_v1(init3, rot_moves, 3)
val rot7 = simulate_parallel_moves_v1(init3, rot_moves, 7)
expect(rot1[1]).to_equal(200) # explained: 1 rotation shifts r2=200 into r1
expect(rot1[2]).to_equal(300) # explained: 1 rotation shifts r3=300 into r2
expect(rot1[3]).to_equal(100) # explained: 1 rotation shifts r1=100 into r3
expect(rot3[1]).to_equal(100) # explained: 3-cycle returns r1 to initial 100 after 3 steps
expect(rot7[1]).to_equal(200) # explained: 7 mod 3 = 1 rotation places 200 in r1

val sret_slots = classify_x86_64_sysv_args_v1(32, 8)
val norm_slots = classify_x86_64_sysv_args_v1(8, 8)
val capture_abi = "sret0={sysv_arg_kind_name_v1(sret_slots[0].kind)}:{sret_slots[0].reg_name}|arg0={sret_slots[1].reg_name}|stk={sysv_outgoing_stack_bytes_v1(sret_slots)}"
expect(sret_slots.len()).to_equal(9) # explained: hidden sret pointer plus 8 call arguments yield 9 slots
expect(sysv_arg_kind_name_v1(sret_slots[0].kind)).to_equal("hidden_sret_ptr")
expect(sret_slots[0].reg_name).to_equal("rdi")
expect(sret_slots[1].reg_name).to_equal("rsi")
expect(sret_slots[5].reg_name).to_equal("r9")
expect(sysv_arg_kind_name_v1(sret_slots[6].kind)).to_equal("stack_slot")
expect(sret_slots[6].stack_offset).to_equal(0) # explained: first overflow arg starts at rsp+0
expect(sret_slots[8].stack_offset).to_equal(16) # explained: third 8-byte stack arg sits at rsp+16
expect(sysv_outgoing_stack_bytes_v1(sret_slots)).to_equal(32) # explained: 3 stack slots (24 bytes) rounded up to 16-byte SysV alignment = 32
expect(norm_slots.len()).to_equal(8) # explained: direct register-return 8-arg call produces 8 slots
expect(sysv_outgoing_stack_bytes_v1(norm_slots)).to_equal(16) # explained: 2 overflow stack args occupy 16 aligned bytes
expect(capture_abi).to_contain("hidden_sret_ptr:rdi|arg0=rsi|stk=32")
```

</details>

#### verifies post-regalloc x86-64 machine IR, byte-identical encoding, and two-stage origin PC resolution

- Run post-regalloc verifier on valid and faulty MachFunctions and resolve two ASLR/inlined PC maps
   - Expected: ok_ver.ok is true
   - Expected: verify_mach_function_post_regalloc_v1(vreg_fn).ok is false
   - Expected: flag_ver.ok is false
   - Expected: call_ver.ok is false
   - Expected: encoded.len() equals `1) # explained: single-function MachModule encodes 1 function record`
   - Expected: byte_id is true
   - Expected: native_pc_lookup_status_name_v1(hit1.status) equals `resolved`
   - Expected: hit1.site_id equals `102) # explained: ASLR instance 1 offset 0x18 falls in fragment f2 (site 102`
   - Expected: native_pc_lookup_status_name_v1(hit2.status) equals `resolved`
   - Expected: hit2.site_id equals `101) # explained: ASLR instance 2 offset 0x04 falls in fragment f1 (site 101`
   - Expected: native_pc_lookup_status_name_v1(end_excl.status) equals `unmapped_end_exclusive`
   - Expected: native_pc_lookup_status_name_v1(retired_hit.status) equals `retired_mapping`
   - Expected: native_pc_lookup_status_name_v1(unknown_hit.status) equals `unknown_module`


<details>
<summary>Executable SSpec</summary>

Runnable source: 86 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CG-004
# @req REQ-CG-007
# @req REQ-CG-008
# @req REQ-CG-019
# @req REQ-CG-020
step("Run post-regalloc verifier on valid and faulty MachFunctions and resolve two ASLR/inlined PC maps")
var ok_blk = new_mach_block("entry", 0)
ok_blk = mach_block_add_inst(ok_blk, new_mach_inst(X86_OP_MOV_REG_REG, [op_phys(X86_RBX), op_phys(X86_RDI)]))
ok_blk = mach_block_add_inst(ok_blk, new_mach_inst(X86_OP_CALL, [op_sym("helper")]))
ok_blk = mach_block_add_inst(ok_blk, new_mach_inst(X86_OP_ADD, [op_phys(X86_RAX), op_phys(X86_RBX)]))
ok_blk = mach_block_add_inst(ok_blk, new_mach_inst(X86_OP_RET, []))
var ok_fn = new_mach_function("valid_pilot")
ok_fn = mach_func_add_block(ok_fn, ok_blk)
val ok_ver = verify_mach_function_post_regalloc_v1(ok_fn)
expect(ok_ver.ok).to_equal(true)

var vreg_blk = new_mach_block("bad_vreg", 0)
vreg_blk = mach_block_add_inst(vreg_blk, new_mach_inst(X86_OP_MOV_REG_IMM, [op_virt(5), op_imm(1)]))
vreg_blk = mach_block_add_inst(vreg_blk, new_mach_inst(X86_OP_RET, []))
var vreg_fn = new_mach_function("bad_vreg_fn")
vreg_fn = mach_func_add_block(vreg_fn, vreg_blk)
expect(verify_mach_function_post_regalloc_v1(vreg_fn).ok).to_equal(false)

var flag_blk = new_mach_block("bad_flags", 0)
flag_blk = mach_block_add_inst(flag_blk, new_mach_inst(X86_OP_CMP_IMM, [op_phys(X86_RAX), op_imm(0)]))
flag_blk = mach_block_add_inst(flag_blk, new_mach_inst(X86_OP_ADD, [op_phys(X86_RBX), op_phys(X86_RCX)]))
flag_blk = mach_block_add_inst(flag_blk, new_mach_inst(X86_OP_JE, [op_label(0)]))
flag_blk = mach_block_add_inst(flag_blk, new_mach_inst(X86_OP_RET, []))
var flag_fn = new_mach_function("bad_flags_fn")
flag_fn = mach_func_add_block(flag_fn, flag_blk)
val flag_ver = verify_mach_function_post_regalloc_v1(flag_fn)
expect(flag_ver.ok).to_equal(false)
expect(flag_ver.diagnostic).to_contain("flag-clobbering")

var call_blk = new_mach_block("bad_call", 0)
call_blk = mach_block_add_inst(call_blk, new_mach_inst(X86_OP_MOV_REG_IMM, [op_phys(X86_RCX), op_imm(7)]))
call_blk = mach_block_add_inst(call_blk, new_mach_inst(X86_OP_CALL, [op_sym("helper")]))
call_blk = mach_block_add_inst(call_blk, new_mach_inst(X86_OP_ADD, [op_phys(X86_RAX), op_phys(X86_RCX)]))
call_blk = mach_block_add_inst(call_blk, new_mach_inst(X86_OP_RET, []))
var call_fn = new_mach_function("bad_call_fn")
call_fn = mach_func_add_block(call_fn, call_blk)
val call_ver = verify_mach_function_post_regalloc_v1(call_fn)
expect(call_ver.ok).to_equal(false)
expect(call_ver.diagnostic).to_contain("caller-saved")

var mod0 = new_mach_module("pilot_mod")
mod0 = mach_module_add_func(mod0, ok_fn)
val build = SemanticBuildIdV1(digest: "sha256:pilot-v1")
val (encoded, mod_map) = encode_x86_64_with_origin_map_v1(mod0, build, 1, 1, 0x400000)
val byte_id = verify_unprepared_trace_off_byte_identical_v1(mod0, build, 1, 1, 0x400000)
expect(encoded.len()).to_equal(1) # explained: single-function MachModule encodes 1 function record
expect(byte_id).to_equal(true)

val o_site1 = SemanticOriginV1(
    build_id: build, module_name: "pilot_mod", canonical_fn: "read_slot",
    source_file: "pilot.spl", line: 12, column: 4, inline_parent_sites: [10],
    op_kind: MirCheckOpKindV1.PoolHandleRead, discriminator: 1, synthetic: false
)
val o_site2 = SemanticOriginV1(
    build_id: build, module_name: "pilot_mod", canonical_fn: "read_slot",
    source_file: "pilot.spl", line: 28, column: 4, inline_parent_sites: [20],
    op_kind: MirCheckOpKindV1.PoolHandleRead, discriminator: 2, synthetic: false
)
val frags = [
    NativeFragmentRangeV1(fragment_id: "f1", rel_start: 0, rel_end: 16, origin: o_site1, site_id: 101, inline_target_opt: Some(SiteIdValueV1(value: 10)), is_checked_variant: true),
    NativeFragmentRangeV1(fragment_id: "f2", rel_start: 16, rel_end: 32, origin: o_site2, site_id: 102, inline_target_opt: Some(SiteIdValueV1(value: 20)), is_checked_variant: true)
]
val m_inst1 = LinkedNativeModuleMapV1(build_id: build, module_instance: 1, code_generation: 2, image_base: 0x400000, retired: false, runtime_epoch_opt: Some(5), fragments: frags)
val m_inst2 = LinkedNativeModuleMapV1(build_id: build, module_instance: 2, code_generation: 2, image_base: 0x7f0000, retired: false, runtime_epoch_opt: Some(6), fragments: frags)
val m_retired = LinkedNativeModuleMapV1(build_id: build, module_instance: 1, code_generation: 1, image_base: 0x400000, retired: true, runtime_epoch_opt: Some(1), fragments: frags)
val maps = [m_retired, m_inst1, m_inst2]

val hit1 = resolve_native_pc_v1(maps, 1, 2, 0x400018)
val hit2 = resolve_native_pc_v1(maps, 2, 2, 0x7f0004)
val end_excl = resolve_native_pc_v1(maps, 1, 2, 0x400020)
val retired_hit = resolve_native_pc_v1(maps, 1, 1, 0x400004)
val unknown_hit = resolve_native_pc_v1(maps, 99, 1, 0x400004)
val capture_mir = "ok_ver={ok_ver.ok}|byte_id={byte_id}|hit1={hit1.site_id}|hit2={hit2.site_id}|unknown={native_pc_lookup_status_name_v1(unknown_hit.status)}"
expect(native_pc_lookup_status_name_v1(hit1.status)).to_equal("resolved")
expect(hit1.site_id).to_equal(102) # explained: ASLR instance 1 offset 0x18 falls in fragment f2 (site 102)
expect(native_pc_lookup_status_name_v1(hit2.status)).to_equal("resolved")
expect(hit2.site_id).to_equal(101) # explained: ASLR instance 2 offset 0x04 falls in fragment f1 (site 101)
expect(native_pc_lookup_status_name_v1(end_excl.status)).to_equal("unmapped_end_exclusive")
expect(native_pc_lookup_status_name_v1(retired_hit.status)).to_equal("retired_mapping")
expect(native_pc_lookup_status_name_v1(unknown_hit.status)).to_equal("unknown_module")
expect(capture_mir).to_contain("byte_id=true|hit1=102|hit2=101|unknown=unknown_module")
```

</details>

#### legalizes masked u32 SIMD reads/writes across lengths 0, 1, V-1, V, V+1, 2V+3 and ordered fault prefix

- Exercise AVX2, NEON, SVE, and RVV masked u32 oracles without touching masked-off page boundaries
   - Expected: res_avx.ok is true
   - Expected: res_neon.ok is true
   - Expected: res_sve.ok is true
   - Expected: res_rvv.ok is true
   - Expected: res_rvv.vtype_restored is true
   - Expected: pg_res.ok is true
   - Expected: pg_res.page_fault_avoided is true
   - Expected: pg_res.max_accessed_index equals `2) # explained: active mask 0b0111 stops at lane 2 and never touches page-bou... (full value in folded executable source)`
   - Expected: pg_res.dst[3] equals `99) # explained: masked-off lane 3 retains pre-fill sentinel 99`
   - Expected: f_res.ok is false
   - Expected: f_res.first_failing_lane equals `2) # explained: earliest active out-of-bounds lane under mask 0b10111 is lane 2`
   - Expected: f_res.prefix_stores_committed equals `2) # explained: valid active prefix lanes 0 and 1 commit before fault at lane 2`
   - Expected: f_res.dst[0] equals `10) # explained: prefix lane 0 stores base+0 = 10`
   - Expected: f_res.dst[1] equals `11) # explained: prefix lane 1 stores base+1 = 11`
   - Expected: f_res.dst[2] equals `88) # explained: faulting lane 2 leaves destination sentinel 88 untouched`
   - Expected: f_res.vtype_restored is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 42 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CG-010
# @req REQ-CG-011
# @req REQ-CG-021
step("Exercise AVX2, NEON, SVE, and RVV masked u32 oracles without touching masked-off page boundaries")
val v_lanes: i64 = 4
val lengths = [0, 1, v_lanes - 1, v_lanes, v_lanes + 1, 2 * v_lanes + 3]
for len in lengths:
    val src = _make_u32_seq(len, 10)
    val init_d = _make_filled_u32(len, 77)
    val res_avx = execute_masked_u32_simd_oracle_v1(SimdIsaKindV1.X86Avx2, v_lanes, src, init_d, 0x555, len, false)
    val res_neon = execute_masked_u32_simd_oracle_v1(SimdIsaKindV1.ArmNeon, v_lanes, src, init_d, 0x555, len, false)
    val res_sve = execute_masked_u32_simd_oracle_v1(SimdIsaKindV1.ArmSve, v_lanes, src, init_d, 0x555, len, false)
    val res_rvv = execute_masked_u32_simd_oracle_v1(SimdIsaKindV1.RiscvV, v_lanes, src, init_d, 0x555, len, true)
    expect(res_avx.ok).to_equal(true)
    expect(res_neon.ok).to_equal(true)
    expect(res_sve.ok).to_equal(true)
    expect(res_rvv.ok).to_equal(true)
    expect(res_rvv.vtype_restored).to_equal(true)

# Page boundary: accessible_len=3, lane 3 masked off (mask bit 3 = 0), lane 0,1,2 active (0b0111 = 7)
val pg_src = _make_u32_seq(4, 50)
val pg_init = _make_filled_u32(4, 99)
val pg_res = execute_masked_u32_simd_oracle_v1(SimdIsaKindV1.ArmSve, 4, pg_src, pg_init, 7, 3, false)
expect(pg_res.ok).to_equal(true)
expect(pg_res.page_fault_avoided).to_equal(true)
expect(pg_res.max_accessed_index).to_equal(2) # explained: active mask 0b0111 stops at lane 2 and never touches page-boundary lane 3
expect(pg_res.dst[3]).to_equal(99) # explained: masked-off lane 3 retains pre-fill sentinel 99

# CG21: accessible_len=2; lanes 0,1 valid active; lane 2 active invalid; lane 3 inactive invalid; lane 4 active invalid
# mask bits = 0b10111 = 23 -> earliest active failing lane must be 2, prefix_stores_committed = 2
val f_src = _make_u32_seq(5, 10)
val f_init = _make_filled_u32(5, 88)
val f_res = execute_masked_u32_simd_oracle_v1(SimdIsaKindV1.RiscvV, 4, f_src, f_init, 23, 2, true)
val capture_simd = "pg_max={pg_res.max_accessed_index}|pg_dst3={pg_res.dst[3]}|fail_lane={f_res.first_failing_lane}|prefix={f_res.prefix_stores_committed}"
expect(f_res.ok).to_equal(false)
expect(f_res.first_failing_lane).to_equal(2) # explained: earliest active out-of-bounds lane under mask 0b10111 is lane 2
expect(f_res.prefix_stores_committed).to_equal(2) # explained: valid active prefix lanes 0 and 1 commit before fault at lane 2
expect(f_res.dst[0]).to_equal(10) # explained: prefix lane 0 stores base+0 = 10
expect(f_res.dst[1]).to_equal(11) # explained: prefix lane 1 stores base+1 = 11
expect(f_res.dst[2]).to_equal(88) # explained: faulting lane 2 leaves destination sentinel 88 untouched
expect(f_res.vtype_restored).to_equal(true)
expect(capture_simd).to_contain("pg_max=2|pg_dst3=99|fail_lane=2|prefix=2")
```

</details>

#### executes worked u32 odd+1 GPU kernel, checks cold vs resident transfers, and enforces lease generation pin

- Run 5-element wraparound fixture, 131073-element cold/resident sizing, pre-enqueue rejections, and cancel/reuse pin
   - Expected: r5.ok is true
   - Expected: r5.dst[0] equals `99) # explained: even input 0 leaves dst[0] at pre-fill 99`
   - Expected: r5.dst[1] equals `2) # explained: odd input 1 increments to 2`
   - Expected: r5.dst[2] equals `0) # explained: odd input u32::MAX wraps to 0 on +1`
   - Expected: r5.dst[3] equals `99) # explained: even input 4 leaves dst[3] at pre-fill 99`
   - Expected: r5.dst[4] equals `6) # explained: odd input 5 increments to 6`
   - Expected: r_cold.ok is true
   - Expected: r_cold.workgroups equals `513) # explained: ceil(131073 / 256) = 513 workgroups`
   - Expected: r_cold.h2d_bytes equals `1048584) # explained: cold launch uploads 2 * 131073 * 4 = 1048584 bytes`
   - Expected: r_cold.d2h_bytes equals `524292) # explained: cold launch downloads 131073 * 4 = 524292 bytes`
   - Expected: r_res.ok is true
   - Expected: r_res.workgroups equals `513) # explained: resident launch dispatches the same 513 workgroups`
   - Expected: r_res.h2d_bytes equals `0) # explained: resident buffers skip host-to-device transfer`
   - Expected: r_res.d2h_bytes equals `0) # explained: resident dst skips device-to-host readback`
   - Expected: gpu_launch_status_name_v1(r_div.status) equals `rejected_divergent_barrier`
   - Expected: gpu_launch_status_name_v1(r_addr.status) equals `rejected_unsupported_addr_space`
   - Expected: gpu_launch_status_name_v1(r_len.status) equals `rejected_length_mismatch`
   - Expected: gpu_lease_phase_name_v1(lease_cancel.phase) equals `cancelled`
   - Expected: lease_cancel.published_to_active_object is false
   - Expected: lease_cancel.staged_value_discarded is true
   - Expected: lease_cancel.completion_count equals `1) # explained: duplicate cancellation completion collapses to 1`
   - Expected: lease_cancel.resources_drained is true
   - Expected: lease_stale.published_to_active_object is false
   - Expected: lease_ok.published_to_active_object is true
   - Expected: lease_ok.completion_count equals `1) # explained: valid matching-generation completion commits once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CG-012
# @req REQ-CG-013
# @req REQ-CG-022
# @req REQ-CG-023
step("Run 5-element wraparound fixture, 131073-element cold/resident sizing, pre-enqueue rejections, and cancel/reuse pin")
val five_src: [u64] = [0, 1, 4294967295, 4, 5]
val five_dst = _make_filled_u32(5, 99)
val r5 = execute_gpu_odd_inc_u32_kernel_v1(five_src, five_dst, 256, false, false, false, false, false)
expect(r5.ok).to_equal(true)
expect(r5.dst[0]).to_equal(99) # explained: even input 0 leaves dst[0] at pre-fill 99
expect(r5.dst[1]).to_equal(2) # explained: odd input 1 increments to 2
expect(r5.dst[2]).to_equal(0) # explained: odd input u32::MAX wraps to 0 on +1
expect(r5.dst[3]).to_equal(99) # explained: even input 4 leaves dst[3] at pre-fill 99
expect(r5.dst[4]).to_equal(6) # explained: odd input 5 increments to 6

val big_src = _make_u32_seq(131073, 0)
val big_dst = _make_filled_u32(131073, 99)
val r_cold = execute_gpu_odd_inc_u32_kernel_v1(big_src, big_dst, 256, false, false, false, false, false)
val r_res = execute_gpu_odd_inc_u32_kernel_v1(big_src, big_dst, 256, true, true, true, false, false)
expect(r_cold.ok).to_equal(true)
expect(r_cold.workgroups).to_equal(513) # explained: ceil(131073 / 256) = 513 workgroups
expect(r_cold.h2d_bytes).to_equal(1048584) # explained: cold launch uploads 2 * 131073 * 4 = 1048584 bytes
expect(r_cold.d2h_bytes).to_equal(524292) # explained: cold launch downloads 131073 * 4 = 524292 bytes
expect(r_res.ok).to_equal(true)
expect(r_res.workgroups).to_equal(513) # explained: resident launch dispatches the same 513 workgroups
expect(r_res.h2d_bytes).to_equal(0) # explained: resident buffers skip host-to-device transfer
expect(r_res.d2h_bytes).to_equal(0) # explained: resident dst skips device-to-host readback

val r_div = execute_gpu_odd_inc_u32_kernel_v1(five_src, five_dst, 256, false, false, false, true, false)
val r_addr = execute_gpu_odd_inc_u32_kernel_v1(five_src, five_dst, 256, false, false, false, false, true)
val r_len = execute_gpu_odd_inc_u32_kernel_v1(five_src, [99, 99], 256, false, false, false, false, false)
expect(gpu_launch_status_name_v1(r_div.status)).to_equal("rejected_divergent_barrier")
expect(gpu_launch_status_name_v1(r_addr.status)).to_equal("rejected_unsupported_addr_space")
expect(gpu_launch_status_name_v1(r_len.status)).to_equal("rejected_length_mismatch")

val lease_cancel = gpu_submit_cancel_and_complete_v1(10, 42, 1, 2, true, 2)
val lease_stale = gpu_submit_cancel_and_complete_v1(11, 42, 1, 2, false, 2)
val lease_ok = gpu_submit_cancel_and_complete_v1(12, 42, 3, 3, false, 2)
val capture_gpu = "wg={r_cold.workgroups}|h2d={r_cold.h2d_bytes}|cancel_pub={lease_cancel.published_to_active_object}|dup={lease_cancel.completion_count}"
expect(gpu_lease_phase_name_v1(lease_cancel.phase)).to_equal("cancelled")
expect(lease_cancel.published_to_active_object).to_equal(false)
expect(lease_cancel.staged_value_discarded).to_equal(true)
expect(lease_cancel.completion_count).to_equal(1) # explained: duplicate cancellation completion collapses to 1
expect(lease_cancel.resources_drained).to_equal(true)
expect(lease_stale.published_to_active_object).to_equal(false)
expect(lease_ok.published_to_active_object).to_equal(true)
expect(lease_ok.completion_count).to_equal(1) # explained: valid matching-generation completion commits once
expect(capture_gpu).to_contain("wg=513|h2d=1048584|cancel_pub=false|dup=1")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

## Provenance

Source: `test/02_integration/compiler/backend/checked_native_simd_and_gpu_kernel_spec.spl`; SHA-256: `34ca9fa36701fc3d661c4762f513689fed48f3c56bacb8e5a8ba8017893a638f`.
