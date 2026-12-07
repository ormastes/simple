# Wave 8 GPU Hybrid Parser Live CUDA Parity Specification

> Builds the zero-SDK CUDA Driver API lexical provider DSO `libsimple_gpu_lexical_provider_v1.so` via `scripts/bootstrap/build-gpu-lexical-provider.shs`, runs live multi-file scans on the host NVIDIA GB10 GPU across real `src/compiler/**/*.spl` sources, verifies bit-exact parity of all 9 `LexicalCandidateMasksV1` masks, per-file 22-state transition composition, structural delimiter offsets, `build_structural_index_gpu_hybrid`, and `parse_request_gpu_hybrid` (`parse_results_equal`), and checks warm resident reuse plus fail-closed unavailability handling.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Wave 8 GPU Hybrid Parser Live CUDA Parity Specification

Builds the zero-SDK CUDA Driver API lexical provider DSO `libsimple_gpu_lexical_provider_v1.so` via `scripts/bootstrap/build-gpu-lexical-provider.shs`, runs live multi-file scans on the host NVIDIA GB10 GPU across real `src/compiler/**/*.spl` sources, verifies bit-exact parity of all 9 `LexicalCandidateMasksV1` masks, per-file 22-state transition composition, structural delimiter offsets, `build_structural_index_gpu_hybrid`, and `parse_request_gpu_hybrid` (`parse_results_equal`), and checks warm resident reuse plus fail-closed unavailability handling.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / Frontend |
| Status | Implemented |
| Requirements | REQ-W8-PAR-001, REQ-W8-PAR-002, REQ-W8-PAR-003, REQ-W8-PAR-004 |
| Plan | N/A (Wave 8 W8-GPU-PARSER) |
| Design | doc/05_design/compiler/frontend/gpu_frontend_offload_switch_design.md |
| Research | doc/01_research/compiler/parser/gpu_frontend_offload_switch_gap_2026-12-07.md |
| Source | `test/02_integration/compiler/gpu_hybrid_parser_parity_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Builds the zero-SDK CUDA Driver API lexical provider DSO
`libsimple_gpu_lexical_provider_v1.so` via `scripts/bootstrap/build-gpu-lexical-provider.shs`,
runs live multi-file scans on the host NVIDIA GB10 GPU across real `src/compiler/**/*.spl`
sources, verifies bit-exact parity of all 9 `LexicalCandidateMasksV1` masks,
per-file 22-state transition composition, structural delimiter offsets,
`build_structural_index_gpu_hybrid`, and `parse_request_gpu_hybrid` (`parse_results_equal`),
and checks warm resident reuse plus fail-closed unavailability handling.

## Syntax

```simple
val result = gpu_hybrid_scan_batch_with_options_v1(files, opts).unwrap()
val parsed = parse_request_gpu_hybrid(runtime, request, min_gpu_bytes).unwrap()
val index = build_structural_index_gpu_hybrid(dialect, snapshot, min_gpu_bytes, policy).unwrap()
```

## Examples

Run live CUDA parity across 24 real compiler `.spl` files and compare every
block mask, composed 22-state output, and structural delimiter offset against
the CPU reference oracle:

```simple
SIMPLE_LIB=src bin/simple test test/02_integration/compiler/gpu_hybrid_parser_parity_spec.spl --mode=interpreter
```

## Scenarios

### Wave 8 GPU hybrid parser live CUDA parity

#### builds the CUDA lexical provider DSO via build-gpu-lexical-provider.shs

- Build libsimple_gpu_lexical_provider_v1.so with nvcc PTX + C11 driver DSO
   - Expected: rc equals `0`
   - Expected: file_exists(PROVIDER_DSO_PATH) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build libsimple_gpu_lexical_provider_v1.so with nvcc PTX + C11 driver DSO")
val (_out, _err, rc) = process_run("sh", ["scripts/bootstrap/build-gpu-lexical-provider.shs"])
expect(rc).to_equal(0)
expect(file_exists(PROVIDER_DSO_PATH)).to_equal(true)
```

</details>

#### matches CPU scalar masks, 22-state composition, and delimiter offsets across real compiler .spl files on live CUDA

- Collect 24 real compiler .spl files and run live CUDA hybrid scan with advisory verification
   - Expected: gpu_res.receipt.gpu_executed is true
   - Expected: gpu_res.receipt.selected_mode equals `OffloadMode.HybridVectorGpu`
   - Expected: gpu_res.receipt.fallback_reason equals ``
   - Expected: gpu_res.receipt.divergence_blocks equals `0`
   - Expected: gpu_res.receipt.first_divergence_bits equals `0u64`
   - Expected: gpu_res.receipt.files_scanned equals `files.len()`
   - Expected: cpu_res.receipt.gpu_executed is false
   - Expected: gpu_res.files.len() equals `cpu_res.files.len()`
   - Expected: gpu_res.blocks.len() equals `cpu_res.blocks.len()`
   - Expected: gpu_res.receipt.total_structural equals `cpu_res.receipt.total_structural`
   - Expected: gf.byte_count equals `cf.byte_count`
   - Expected: gf.block_count equals `cf.block_count`
   - Expected: gf.output_state equals `cf.output_state`
   - Expected: gf.fallback_bits equals `cf.fallback_bits`
   - Expected: gf.canonical_usable equals `cf.canonical_usable`
   - Expected: gf.structural_offsets equals `cf.structural_offsets`
   - Expected: gb.masks equals `cb.masks`
   - Expected: gb.structural_count equals `cb.structural_count`
   - Expected: gb.summary equals `cb.summary`


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Collect 24 real compiler .spl files and run live CUDA hybrid scan with advisory verification")
gpu_hybrid_reset_session_v1()
val files = _collect_compiler_spl_files(24)
expect(files.len()).to_be_greater_than(15)

var gpu_opts = gpu_hybrid_default_options_v1(
    OffloadMode.HybridVectorGpu, OffloadFallbackPolicy.RequireRequested, 0)
gpu_opts.verify_parity = true
gpu_opts.provider_path = PROVIDER_DSO_PATH

val gpu_res = gpu_hybrid_scan_batch_with_options_v1(files, gpu_opts).unwrap()
expect(gpu_res.receipt.gpu_executed).to_equal(true)
expect(gpu_res.receipt.selected_mode).to_equal(OffloadMode.HybridVectorGpu)
expect(gpu_res.receipt.fallback_reason).to_equal("")
expect(gpu_res.receipt.device_name).to_contain("NVIDIA")
expect(gpu_res.receipt.divergence_blocks).to_equal(0)
expect(gpu_res.receipt.first_divergence_bits).to_equal(0u64)
expect(gpu_res.receipt.files_scanned).to_equal(files.len())
expect(gpu_res.receipt.blocks_scanned).to_be_greater_than(0)

var cpu_opts = gpu_hybrid_default_options_v1(
    OffloadMode.CpuReference, OffloadFallbackPolicy.AllowCpu, 0)
val cpu_res = gpu_hybrid_scan_batch_with_options_v1(files, cpu_opts).unwrap()
expect(cpu_res.receipt.gpu_executed).to_equal(false)
expect(gpu_res.files.len()).to_equal(cpu_res.files.len())
expect(gpu_res.blocks.len()).to_equal(cpu_res.blocks.len())
expect(gpu_res.receipt.total_structural).to_equal(cpu_res.receipt.total_structural)

var fi = 0
while fi < gpu_res.files.len():
    val gf = gpu_res.files[fi]
    val cf = cpu_res.files[fi]
    expect(gf.byte_count).to_equal(cf.byte_count)
    expect(gf.block_count).to_equal(cf.block_count)
    expect(gf.output_state).to_equal(cf.output_state)
    expect(gf.fallback_bits).to_equal(cf.fallback_bits)
    expect(gf.canonical_usable).to_equal(cf.canonical_usable)
    expect(gf.structural_offsets).to_equal(cf.structural_offsets)
    fi = fi + 1

var bi = 0
while bi < gpu_res.blocks.len():
    val gb = gpu_res.blocks[bi]
    val cb = cpu_res.blocks[bi]
    expect(gb.masks).to_equal(cb.masks)
    expect(gb.structural_count).to_equal(cb.structural_count)
    expect(gb.summary).to_equal(cb.summary)
    bi = bi + 1
```

</details>

#### isolates unclosed quotes and line comments across multi-file boundaries on live CUDA

- Run live CUDA batch where file 0 has unclosed quote and file 2 has unclosed # comment
   - Expected: gpu_res.receipt.gpu_executed is true
   - Expected: gpu_res.receipt.divergence_blocks equals `0`
   - Expected: gpu_res.files[0].output_state.quote_kind equals `LexicalQuoteKindV1.Double`
   - Expected: gpu_res.files[1].output_state.quote_kind equals `LexicalQuoteKindV1.None`
   - Expected: gpu_res.files[1].structural_offsets.len() equals `7`
   - Expected: gpu_res.files[2].output_state.in_line_comment is true
   - Expected: gpu_res.files[3].output_state.in_line_comment is false
   - Expected: gpu_res.files[3].structural_offsets.len() equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run live CUDA batch where file 0 has unclosed quote and file 2 has unclosed # comment")
var gpu_opts = gpu_hybrid_default_options_v1(
    OffloadMode.ResidentGpu, OffloadFallbackPolicy.RequireRequested, 0)
gpu_opts.verify_parity = true
gpu_opts.provider_path = PROVIDER_DSO_PATH
val sources = [
    "val unclosed = \"this quote never closes",
    "fn isolated(a, b): [a, b]",
    "# line comment without trailing newline",
    "val after = (10, 20)"
]
val gpu_res = gpu_hybrid_scan_texts_v1(sources, gpu_opts).unwrap()
expect(gpu_res.receipt.gpu_executed).to_equal(true)
expect(gpu_res.receipt.divergence_blocks).to_equal(0)
expect(gpu_res.files[0].output_state.quote_kind).to_equal(LexicalQuoteKindV1.Double)
expect(gpu_res.files[1].output_state.quote_kind).to_equal(LexicalQuoteKindV1.None)
expect(gpu_res.files[1].structural_offsets.len()).to_equal(7)
expect(gpu_res.files[2].output_state.in_line_comment).to_equal(true)
expect(gpu_res.files[3].output_state.in_line_comment).to_equal(false)
expect(gpu_res.files[3].structural_offsets.len()).to_equal(3)
```

</details>

#### preserves shared ParseRuntime/ParseResult and StructuralIndex parity on live CUDA

- Verify parse_results_equal and build_structural_index_gpu_hybrid with min_gpu_bytes=0
   - Expected: parse_results_equal(cpu_ref, gpu_res) is true
   - Expected: gpu_res.receipt.candidate_backend equals `PARSE_MODE_HYBRID_VECTOR_GPU`
   - Expected: gpu_res.receipt.backend equals `cuda_gpu_lexical_v1`
   - Expected: gpu_res.receipt.fallback_count equals `0`
   - Expected: gpu_res.receipt.submitted is true
   - Expected: gpu_res.receipt.synchronized is true
   - Expected: gpu_res.receipt.device_readback is true
   - Expected: gpu_idx.positions equals `cpu_idx.positions`
   - Expected: gpu_idx.kinds equals `cpu_idx.kinds`
   - Expected: gpu_idx.blocks.len() equals `cpu_idx.blocks.len()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify parse_results_equal and build_structural_index_gpu_hybrid with min_gpu_bytes=0")
val dialect = _parity_dialect()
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
val gpu_res = parse_request_gpu_hybrid(rt, req, 0).unwrap()
expect(parse_results_equal(cpu_ref, gpu_res)).to_equal(true)
expect(gpu_res.receipt.candidate_backend).to_equal(PARSE_MODE_HYBRID_VECTOR_GPU)
expect(gpu_res.receipt.backend).to_equal("cuda_gpu_lexical_v1")
expect(gpu_res.receipt.fallback_count).to_equal(0)
expect(gpu_res.receipt.submitted).to_equal(true)
expect(gpu_res.receipt.synchronized).to_equal(true)
expect(gpu_res.receipt.device_readback).to_equal(true)

val snap = SourceSnapshot(
    id: snapshot_id(artifact_id(hash128(3u64, 4u64), 1u32), 1u64),
    parent_id: nil,
    bytes: "fn pair(x, y): [x, y]\n".bytes(),
    newline_starts: [0]
)
val gpu_idx = build_structural_index_gpu_hybrid(dialect, snap, 0, FallbackPolicy.RequireRequested).unwrap()
val cpu_idx = build_structural_index_gpu_hybrid(dialect, snap, 65536, FallbackPolicy.AllowScalar).unwrap()
expect(gpu_idx.positions).to_equal(cpu_idx.positions)
expect(gpu_idx.kinds).to_equal(cpu_idx.kinds)
expect(gpu_idx.blocks.len()).to_equal(cpu_idx.blocks.len())
```

</details>

#### reuses resident CUDA session and enforces C-side force_unavailable seam

- Verify warm_reuse on ResidentGpu and fail-closed C seam behavior
   - Expected: r1.receipt.gpu_executed is true
   - Expected: r1.receipt.warm_reuse is true
   - Expected: gpu_hybrid_set_c_force_unavailable_v1(PROVIDER_DSO_PATH, true).unwrap() equals `1`
   - Expected: forced_req.is_err() is true
   - Expected: forced_fb.receipt.gpu_executed is false
   - Expected: forced_fb.receipt.selected_mode equals `OffloadMode.CpuReference`
   - Expected: forced_fb.receipt.fallback_reason equals `GPU_HYBRID_FALLBACK_PROVIDER_UNAVAILABLE_V1`
   - Expected: gpu_hybrid_set_c_force_unavailable_v1(PROVIDER_DSO_PATH, false).unwrap() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify warm_reuse on ResidentGpu and fail-closed C seam behavior")
var warm_opts = gpu_hybrid_default_options_v1(
    OffloadMode.ResidentGpu, OffloadFallbackPolicy.RequireRequested, 0)
warm_opts.provider_path = PROVIDER_DSO_PATH
val r1 = gpu_hybrid_scan_texts_v1(["val warm1 = [1, 2, 3]\n"], warm_opts).unwrap()
expect(r1.receipt.gpu_executed).to_equal(true)
expect(r1.receipt.warm_reuse).to_equal(true)

expect(gpu_hybrid_set_c_force_unavailable_v1(PROVIDER_DSO_PATH, true).unwrap()).to_equal(1)
val forced_req = gpu_hybrid_scan_texts_v1(["val x = (1, 2)\n"], warm_opts)
expect(forced_req.is_err()).to_equal(true)
expect(forced_req.unwrap_err()).to_contain(GPU_HYBRID_PROVIDER_UNAVAILABLE_ERR_V1)

var allow_opts = gpu_hybrid_default_options_v1(
    OffloadMode.ResidentGpu, OffloadFallbackPolicy.AllowCpu, 0)
allow_opts.provider_path = PROVIDER_DSO_PATH
val forced_fb = gpu_hybrid_scan_texts_v1(["val x = (1, 2)\n"], allow_opts).unwrap()
expect(forced_fb.receipt.gpu_executed).to_equal(false)
expect(forced_fb.receipt.selected_mode).to_equal(OffloadMode.CpuReference)
expect(forced_fb.receipt.fallback_reason).to_equal(GPU_HYBRID_FALLBACK_PROVIDER_UNAVAILABLE_V1)

expect(gpu_hybrid_set_c_force_unavailable_v1(PROVIDER_DSO_PATH, false).unwrap()).to_equal(0)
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

- **Requirements:** `REQ-W8-PAR-001, REQ-W8-PAR-002, REQ-W8-PAR-003, REQ-W8-PAR-004`
- **Plan:** `N/A (Wave 8 W8-GPU-PARSER)`
- **Design:** `doc/05_design/compiler/frontend/gpu_frontend_offload_switch_design.md`
- **Research:** `doc/01_research/compiler/parser/gpu_frontend_offload_switch_gap_2026-12-07.md`


</details>
