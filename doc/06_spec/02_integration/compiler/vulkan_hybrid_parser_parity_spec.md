# Wave 9 Vulkan Hybrid Parser Live Parity Specification

> Builds the zero-SDK Vulkan 1.3 C11 lexical provider DSO `libsimple_vulkan_lexical_provider_v1.so` via `scripts/bootstrap/build-vulkan-lexical-provider.shs`, runs live multi-file scans on both host Vulkan device 0 (**NVIDIA GB10**, `wave32`) and host Vulkan device 1 (**Mesa llvmpipe**, `portable`) across 24 real `src/compiler/**/*.spl` sources, verifies bit-exact parity of all 9 `LexicalCandidateMasksV1` masks, per-file 22-state transition composition, structural delimiter offsets, `build_structural_index_vulkan_hybrid`, and `parse_request_vulkan_hybrid` (`parse_results_equal`), and checks warm resident reuse plus fail-closed unavailability handling.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Wave 9 Vulkan Hybrid Parser Live Parity Specification

Builds the zero-SDK Vulkan 1.3 C11 lexical provider DSO `libsimple_vulkan_lexical_provider_v1.so` via `scripts/bootstrap/build-vulkan-lexical-provider.shs`, runs live multi-file scans on both host Vulkan device 0 (**NVIDIA GB10**, `wave32`) and host Vulkan device 1 (**Mesa llvmpipe**, `portable`) across 24 real `src/compiler/**/*.spl` sources, verifies bit-exact parity of all 9 `LexicalCandidateMasksV1` masks, per-file 22-state transition composition, structural delimiter offsets, `build_structural_index_vulkan_hybrid`, and `parse_request_vulkan_hybrid` (`parse_results_equal`), and checks warm resident reuse plus fail-closed unavailability handling.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / Frontend |
| Status | Implemented |
| Requirements | REQ-W9-PAR-001, REQ-W9-PAR-002, REQ-W9-PAR-003, REQ-W9-PAR-004 |
| Plan | doc/03_plan/compiler/frontend/gpu_frontend_portable_simd_vulkan_carbon_plan_2026-12-07.md |
| Design | doc/05_design/compiler/frontend/gpu_parser_cpu_shared_interface_carbon_design_v1.md |
| Source | `test/02_integration/compiler/vulkan_hybrid_parser_parity_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Builds the zero-SDK Vulkan 1.3 C11 lexical provider DSO
`libsimple_vulkan_lexical_provider_v1.so` via `scripts/bootstrap/build-vulkan-lexical-provider.shs`,
runs live multi-file scans on both host Vulkan device 0 (**NVIDIA GB10**, `wave32`)
and host Vulkan device 1 (**Mesa llvmpipe**, `portable`) across 24 real
`src/compiler/**/*.spl` sources, verifies bit-exact parity of all 9
`LexicalCandidateMasksV1` masks, per-file 22-state transition composition,
structural delimiter offsets, `build_structural_index_vulkan_hybrid`, and
`parse_request_vulkan_hybrid` (`parse_results_equal`), and checks warm resident
reuse plus fail-closed unavailability handling.

## Syntax

```simple
val result = vulkan_hybrid_scan_batch_with_options_v1(files, opts).unwrap()
val parsed = parse_request_vulkan_hybrid(runtime, request, min_gpu_bytes).unwrap()
val index = build_structural_index_vulkan_hybrid(dialect, snapshot, min_gpu_bytes, policy).unwrap()
```

## Examples

Run live Vulkan parity across 24 real compiler `.spl` files on both NVIDIA GB10
(`wave32`) and Mesa `llvmpipe` (`portable`):

```simple
SIMPLE_LIB=src bin/simple test test/02_integration/compiler/vulkan_hybrid_parser_parity_spec.spl --mode=interpreter
```

## Scenarios

### Wave 9 Vulkan hybrid parser live parity

#### builds the Vulkan lexical provider DSO via build-vulkan-lexical-provider.shs

- Build libsimple_vulkan_lexical_provider_v1.so with validated Wave32/Wave64/Portable SPIR-V
   - Expected: rc equals `0`
   - Expected: file_exists(VK_PROVIDER_DSO_PATH) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build libsimple_vulkan_lexical_provider_v1.so with validated Wave32/Wave64/Portable SPIR-V")
val (_out, _err, rc) = process_run("sh", ["scripts/bootstrap/build-vulkan-lexical-provider.shs"])
expect(rc).to_equal(0)
expect(file_exists(VK_PROVIDER_DSO_PATH)).to_equal(true)
```

</details>

#### matches CPU scalar masks, 22-state composition, and delimiter offsets across 24 compiler .spl files on NVIDIA GB10 Wave32 and Mesa llvmpipe Portable

- Collect 24 real compiler .spl files and compute CPU reference oracle
   - Expected: files.len() equals `24`
   - Expected: cpu_res.receipt.gpu_executed is false
- Run live Vulkan scan on Device 0 (NVIDIA GB10, wave32) with advisory verification
   - Expected: gb10_res.receipt.gpu_executed is true
   - Expected: gb10_res.receipt.selected_mode equals `OffloadMode.HybridVectorGpu`
   - Expected: gb10_res.receipt.fallback_reason equals ``
   - Expected: gb10_res.receipt.vendor_id equals `4318`
   - Expected: gb10_res.receipt.subgroup_size equals `32`
   - Expected: gb10_res.receipt.variant equals `wave32`
   - Expected: gb10_res.receipt.transfer_mode equals `rebar-direct`
   - Expected: gb10_res.receipt.divergence_blocks equals `0`
   - Expected: gb10_res.receipt.first_divergence_bits equals `0u64`
   - Expected: gb10_res.receipt.files_scanned equals `24`
   - Expected: gb10_res.files.len() equals `cpu_res.files.len()`
   - Expected: gb10_res.blocks.len() equals `cpu_res.blocks.len()`
   - Expected: gb10_res.receipt.total_structural equals `cpu_res.receipt.total_structural`
   - Expected: gf.byte_count equals `cf.byte_count`
   - Expected: gf.block_count equals `cf.block_count`
   - Expected: gf.output_state equals `cf.output_state`
   - Expected: gf.fallback_bits equals `cf.fallback_bits`
   - Expected: gf.canonical_usable equals `cf.canonical_usable`
   - Expected: gf.structural_offsets equals `cf.structural_offsets`
   - Expected: block_mismatches equals `0`
- Run live Vulkan scan on Device 1 (Mesa llvmpipe, portable) with advisory verification
   - Expected: lp_res.receipt.gpu_executed is true
   - Expected: lp_res.receipt.selected_mode equals `OffloadMode.HybridVectorGpu`
   - Expected: lp_res.receipt.fallback_reason equals ``
   - Expected: lp_res.receipt.vendor_id equals `65541`
   - Expected: lp_res.receipt.subgroup_size equals `4`
   - Expected: lp_res.receipt.variant equals `portable`
   - Expected: lp_res.receipt.transfer_mode equals `rebar-direct`
   - Expected: lp_res.receipt.divergence_blocks equals `0`
   - Expected: lp_res.receipt.first_divergence_bits equals `0u64`
   - Expected: lp_res.receipt.files_scanned equals `24`
   - Expected: lp_res.receipt.total_structural equals `cpu_res.receipt.total_structural`
   - Expected: lf.output_state equals `cf.output_state`
   - Expected: lf.structural_offsets equals `cf.structural_offsets`


<details>
<summary>Executable SSpec</summary>

Runnable source: 84 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Collect 24 real compiler .spl files and compute CPU reference oracle")
vulkan_hybrid_reset_session_v1()
val files = _collect_vk_compiler_spl_files(24)
expect(files.len()).to_equal(24)

var cpu_opts = vulkan_hybrid_default_options_v1(
    OffloadMode.CpuReference, OffloadFallbackPolicy.AllowCpu, 0)
val cpu_res = vulkan_hybrid_scan_batch_with_options_v1(files, cpu_opts).unwrap()
expect(cpu_res.receipt.gpu_executed).to_equal(false)

step("Run live Vulkan scan on Device 0 (NVIDIA GB10, wave32) with advisory verification")
var gb10_opts = vulkan_hybrid_default_options_v1(
    OffloadMode.HybridVectorGpu, OffloadFallbackPolicy.RequireRequested, 0)
gb10_opts.verify_parity = true
gb10_opts.provider_path = VK_PROVIDER_DSO_PATH
gb10_opts.device_index = 0

val gb10_res = vulkan_hybrid_scan_batch_with_options_v1(files, gb10_opts).unwrap()
expect(gb10_res.receipt.gpu_executed).to_equal(true)
expect(gb10_res.receipt.selected_mode).to_equal(OffloadMode.HybridVectorGpu)
expect(gb10_res.receipt.fallback_reason).to_equal("")
expect(gb10_res.receipt.device_name).to_contain("NVIDIA")
expect(gb10_res.receipt.vendor_id).to_equal(4318)
expect(gb10_res.receipt.subgroup_size).to_equal(32)
expect(gb10_res.receipt.variant).to_equal("wave32")
expect(gb10_res.receipt.transfer_mode).to_equal("rebar-direct")
expect(gb10_res.receipt.divergence_blocks).to_equal(0)
expect(gb10_res.receipt.first_divergence_bits).to_equal(0u64)
expect(gb10_res.receipt.files_scanned).to_equal(24)
expect(gb10_res.files.len()).to_equal(cpu_res.files.len())
expect(gb10_res.blocks.len()).to_equal(cpu_res.blocks.len())
expect(gb10_res.receipt.total_structural).to_equal(cpu_res.receipt.total_structural)

var fi = 0
while fi < gb10_res.files.len():
    val gf = gb10_res.files[fi]
    val cf = cpu_res.files[fi]
    expect(gf.byte_count).to_equal(cf.byte_count)
    expect(gf.block_count).to_equal(cf.block_count)
    expect(gf.output_state).to_equal(cf.output_state)
    expect(gf.fallback_bits).to_equal(cf.fallback_bits)
    expect(gf.canonical_usable).to_equal(cf.canonical_usable)
    expect(gf.structural_offsets).to_equal(cf.structural_offsets)
    fi = fi + 1

var bi = 0
var block_mismatches = 0
while bi < gb10_res.blocks.len():
    val gb = gb10_res.blocks[bi]
    val cb = cpu_res.blocks[bi]
    if gb.masks != cb.masks or gb.structural_count != cb.structural_count or gb.summary != cb.summary:
        block_mismatches = block_mismatches + 1
    bi = bi + 1
expect(block_mismatches).to_equal(0)

step("Run live Vulkan scan on Device 1 (Mesa llvmpipe, portable) with advisory verification")
var llvmpipe_opts = vulkan_hybrid_default_options_v1(
    OffloadMode.HybridVectorGpu, OffloadFallbackPolicy.RequireRequested, 0)
llvmpipe_opts.verify_parity = true
llvmpipe_opts.retain_block_structs = false
llvmpipe_opts.provider_path = VK_PROVIDER_DSO_PATH
llvmpipe_opts.device_index = 1

val lp_res = vulkan_hybrid_scan_batch_with_options_v1(files, llvmpipe_opts).unwrap()
expect(lp_res.receipt.gpu_executed).to_equal(true)
expect(lp_res.receipt.selected_mode).to_equal(OffloadMode.HybridVectorGpu)
expect(lp_res.receipt.fallback_reason).to_equal("")
expect(lp_res.receipt.device_name).to_contain("llvmpipe")
expect(lp_res.receipt.vendor_id).to_equal(65541)
expect(lp_res.receipt.subgroup_size).to_equal(4)
expect(lp_res.receipt.variant).to_equal("portable")
expect(lp_res.receipt.transfer_mode).to_equal("rebar-direct")
expect(lp_res.receipt.divergence_blocks).to_equal(0)
expect(lp_res.receipt.first_divergence_bits).to_equal(0u64)
expect(lp_res.receipt.files_scanned).to_equal(24)
expect(lp_res.receipt.total_structural).to_equal(cpu_res.receipt.total_structural)

fi = 0
while fi < lp_res.files.len():
    val lf = lp_res.files[fi]
    val cf = cpu_res.files[fi]
    expect(lf.output_state).to_equal(cf.output_state)
    expect(lf.structural_offsets).to_equal(cf.structural_offsets)
    fi = fi + 1
```

</details>

#### isolates unclosed quotes and line comments across multi-file boundaries on live Vulkan

- Run live Vulkan Wave32 batch where file 0 has unclosed quote and file 2 has unclosed # comment
   - Expected: vk_res.receipt.gpu_executed is true
   - Expected: vk_res.receipt.variant equals `wave32`
   - Expected: vk_res.receipt.divergence_blocks equals `0`
   - Expected: vk_res.files[0].output_state.quote_kind equals `LexicalQuoteKindV1.Double`
   - Expected: vk_res.files[1].output_state.quote_kind equals `LexicalQuoteKindV1.None`
   - Expected: vk_res.files[1].structural_offsets.len() equals `7`
   - Expected: vk_res.files[2].output_state.in_line_comment is true
   - Expected: vk_res.files[3].output_state.in_line_comment is false
   - Expected: vk_res.files[3].structural_offsets.len() equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run live Vulkan Wave32 batch where file 0 has unclosed quote and file 2 has unclosed # comment")
var vk_opts = vulkan_hybrid_default_options_v1(
    OffloadMode.ResidentGpu, OffloadFallbackPolicy.RequireRequested, 0)
vk_opts.verify_parity = true
vk_opts.provider_path = VK_PROVIDER_DSO_PATH
vk_opts.device_index = 0
val sources = [
    "val unclosed = \"this quote never closes",
    "fn isolated(a, b): [a, b]",
    "# line comment without trailing newline",
    "val after = (10, 20)"
]
val vk_res = vulkan_hybrid_scan_texts_v1(sources, vk_opts).unwrap()
expect(vk_res.receipt.gpu_executed).to_equal(true)
expect(vk_res.receipt.variant).to_equal("wave32")
expect(vk_res.receipt.divergence_blocks).to_equal(0)
expect(vk_res.files[0].output_state.quote_kind).to_equal(LexicalQuoteKindV1.Double)
expect(vk_res.files[1].output_state.quote_kind).to_equal(LexicalQuoteKindV1.None)
expect(vk_res.files[1].structural_offsets.len()).to_equal(7)
expect(vk_res.files[2].output_state.in_line_comment).to_equal(true)
expect(vk_res.files[3].output_state.in_line_comment).to_equal(false)
expect(vk_res.files[3].structural_offsets.len()).to_equal(3)
```

</details>

#### preserves shared ParseRuntime/ParseResult and StructuralIndex parity on live Vulkan

- Verify parse_results_equal and build_structural_index_vulkan_hybrid with min_gpu_bytes=0
   - Expected: vulkan_hybrid_set_device_index_v1(VK_PROVIDER_DSO_PATH, 0).unwrap() equals `0`
   - Expected: parse_results_equal(cpu_ref, vk_res) is true
   - Expected: vk_res.receipt.candidate_backend equals `PARSE_MODE_HYBRID_VECTOR_GPU`
   - Expected: vk_res.receipt.backend equals `vulkan_spirv_wave32`
   - Expected: vk_res.receipt.fallback_count equals `0`
   - Expected: vk_res.receipt.submitted is true
   - Expected: vk_res.receipt.synchronized is true
   - Expected: vk_res.receipt.device_readback is true
   - Expected: vk_idx.positions equals `cpu_idx.positions`
   - Expected: vk_idx.kinds equals `cpu_idx.kinds`
   - Expected: vk_idx.blocks.len() equals `cpu_idx.blocks.len()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify parse_results_equal and build_structural_index_vulkan_hybrid with min_gpu_bytes=0")
expect(vulkan_hybrid_set_device_index_v1(VK_PROVIDER_DSO_PATH, 0).unwrap()).to_equal(0)
val dialect = _vk_parity_dialect()
val rt = parse_runtime(dialect).unwrap()
val src_text = "alpha 123 beta 456 gamma 789\ndelta 10 epsilon 20\n"
val req = parse_request(
    parse_source_blob_from_text(src_text),
    0u32,
    PARSE_OUTPUT_TOKENS | PARSE_OUTPUT_DIAGNOSTICS,
    PARSE_TAG_DEMAND_OFF,
    PARSE_MODE_HYBRID_VECTOR_GPU,
    parse_capacity_manifest(8192, 512, 64)
)
val cpu_ref = parse_request_cpu_reference(rt, req)
val vk_res = parse_request_vulkan_hybrid(rt, req, 0).unwrap()
expect(parse_results_equal(cpu_ref, vk_res)).to_equal(true)
expect(vk_res.receipt.candidate_backend).to_equal(PARSE_MODE_HYBRID_VECTOR_GPU)
expect(vk_res.receipt.backend).to_equal("vulkan_spirv_wave32")
expect(vk_res.receipt.fallback_count).to_equal(0)
expect(vk_res.receipt.submitted).to_equal(true)
expect(vk_res.receipt.synchronized).to_equal(true)
expect(vk_res.receipt.device_readback).to_equal(true)

val snap = SourceSnapshot(
    id: snapshot_id(artifact_id(hash128(3u64, 4u64), 1u32), 1u64),
    parent_id: nil,
    bytes: "fn pair(x, y): [x, y]\n".bytes(),
    newline_starts: [0]
)
val vk_idx = build_structural_index_vulkan_hybrid(dialect, snap, 0, FallbackPolicy.RequireRequested).unwrap()
val cpu_idx = build_structural_index_vulkan_hybrid(dialect, snap, 65536, FallbackPolicy.AllowScalar).unwrap()
expect(vk_idx.positions).to_equal(cpu_idx.positions)
expect(vk_idx.kinds).to_equal(cpu_idx.kinds)
expect(vk_idx.blocks.len()).to_equal(cpu_idx.blocks.len())
```

</details>

#### reuses resident Vulkan session and enforces C-side force_unavailable seam

- Verify warm_reuse on ResidentGpu and fail-closed C seam behavior
   - Expected: r1.receipt.gpu_executed is true
   - Expected: r1.receipt.warm_reuse is true
   - Expected: vulkan_hybrid_set_c_force_unavailable_v1(VK_PROVIDER_DSO_PATH, true).unwrap() equals `1`
   - Expected: forced_req.is_err() is true
   - Expected: forced_fb.receipt.gpu_executed is false
   - Expected: forced_fb.receipt.selected_mode equals `OffloadMode.CpuReference`
   - Expected: forced_fb.receipt.fallback_reason equals `VULKAN_HYBRID_FALLBACK_PROVIDER_UNAVAILABLE_V1`
   - Expected: forced_fb.receipt.variant equals ``
   - Expected: forced_fb.receipt.device_name equals ``
   - Expected: vulkan_hybrid_set_c_force_unavailable_v1(VK_PROVIDER_DSO_PATH, false).unwrap() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify warm_reuse on ResidentGpu and fail-closed C seam behavior")
var warm_opts = vulkan_hybrid_default_options_v1(
    OffloadMode.ResidentGpu, OffloadFallbackPolicy.RequireRequested, 0)
warm_opts.provider_path = VK_PROVIDER_DSO_PATH
warm_opts.device_index = 0
val r1 = vulkan_hybrid_scan_texts_v1(["val warm1 = [1, 2, 3]\n"], warm_opts).unwrap()
expect(r1.receipt.gpu_executed).to_equal(true)
expect(r1.receipt.warm_reuse).to_equal(true)

expect(vulkan_hybrid_set_c_force_unavailable_v1(VK_PROVIDER_DSO_PATH, true).unwrap()).to_equal(1)
val forced_req = vulkan_hybrid_scan_texts_v1(["val x = (1, 2)\n"], warm_opts)
expect(forced_req.is_err()).to_equal(true)
expect(forced_req.unwrap_err()).to_contain(VULKAN_HYBRID_PROVIDER_UNAVAILABLE_ERR_V1)

var allow_opts = vulkan_hybrid_default_options_v1(
    OffloadMode.ResidentGpu, OffloadFallbackPolicy.AllowCpu, 0)
allow_opts.provider_path = VK_PROVIDER_DSO_PATH
allow_opts.device_index = 0
val forced_fb = vulkan_hybrid_scan_texts_v1(["val x = (1, 2)\n"], allow_opts).unwrap()
expect(forced_fb.receipt.gpu_executed).to_equal(false)
expect(forced_fb.receipt.selected_mode).to_equal(OffloadMode.CpuReference)
expect(forced_fb.receipt.fallback_reason).to_equal(VULKAN_HYBRID_FALLBACK_PROVIDER_UNAVAILABLE_V1)
expect(forced_fb.receipt.variant).to_equal("")
expect(forced_fb.receipt.device_name).to_equal("")

expect(vulkan_hybrid_set_c_force_unavailable_v1(VK_PROVIDER_DSO_PATH, false).unwrap()).to_equal(0)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `REQ-W9-PAR-001, REQ-W9-PAR-002, REQ-W9-PAR-003, REQ-W9-PAR-004`
- **Plan:** `doc/03_plan/compiler/frontend/gpu_frontend_portable_simd_vulkan_carbon_plan_2026-12-07.md`
- **Design:** `doc/05_design/compiler/frontend/gpu_parser_cpu_shared_interface_carbon_design_v1.md`


</details>
