# Wave 9 Native C11 22-State Lexical Compose & CUDA Parity Specification

> Builds the freestanding, zero-constructor, zero-TLS C11 lexical prefix composition DSO `libsimple_lexical_compose_v1.so` via `scripts/bootstrap/build-lexical-compose-provider.shs`, runs exhaustive differential parity across all 22 admitted `LexicalBlockStateV1` states and 24 real `src/compiler/**/*.spl` files against `lexical_block_summary_scalar_v1`, verifies combined CUDA candidate-mask + native C11 composition + `StructuralIndex` emission (`lexical_native_compose_and_index_cuda_v1`), and checks fail-closed `RequireRequested` vs honest scalar fallback.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Wave 9 Native C11 22-State Lexical Compose & CUDA Parity Specification

Builds the freestanding, zero-constructor, zero-TLS C11 lexical prefix composition DSO `libsimple_lexical_compose_v1.so` via `scripts/bootstrap/build-lexical-compose-provider.shs`, runs exhaustive differential parity across all 22 admitted `LexicalBlockStateV1` states and 24 real `src/compiler/**/*.spl` files against `lexical_block_summary_scalar_v1`, verifies combined CUDA candidate-mask + native C11 composition + `StructuralIndex` emission (`lexical_native_compose_and_index_cuda_v1`), and checks fail-closed `RequireRequested` vs honest scalar fallback.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / Frontend |
| Status | Implemented |
| Requirements | REQ-W9-CMP-001, REQ-W9-CMP-002, REQ-W9-CMP-003, REQ-W9-CMP-004 |
| Plan | N/A (Wave 9 W9-NATIVE-COMPOSE) |
| Design | N/A (Wave 9 W9-NATIVE-COMPOSE) |
| Research | doc/09_report/perf/w8_gpu_hybrid_parser_profile_2026-12-07.md |
| Source | `test/02_integration/compiler/lexical_native_compose_parity_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Builds the freestanding, zero-constructor, zero-TLS C11 lexical prefix
composition DSO `libsimple_lexical_compose_v1.so` via
`scripts/bootstrap/build-lexical-compose-provider.shs`, runs exhaustive
differential parity across all 22 admitted `LexicalBlockStateV1` states and 24
real `src/compiler/**/*.spl` files against `lexical_block_summary_scalar_v1`,
verifies combined CUDA candidate-mask + native C11 composition +
`StructuralIndex` emission (`lexical_native_compose_and_index_cuda_v1`), and
checks fail-closed `RequireRequested` vs honest scalar fallback.

## Syntax

```simple
val batch = lexical_native_compose_batch_v1(files, opts).unwrap()
val cuda_batch = lexical_native_compose_and_index_cuda_v1(files, opts).unwrap()
val idx = lexical_native_build_structural_index_v1(dialect, snap, policy, opts).unwrap()
```

## Examples

Run exhaustive 22-state differential parity and live CUDA + native C11 compose
verification:

```simple
SIMPLE_LIB=src bin/simple test test/02_integration/compiler/lexical_native_compose_parity_spec.spl --mode=interpreter
```

## Scenarios

### Wave 9 native C11 22-state lexical compose parity

#### builds libsimple_lexical_compose_v1.so with zero constructors and zero TLS

- Build libsimple_lexical_compose_v1.so via build-lexical-compose-provider.shs
   - Expected: rc equals `0`
   - Expected: file_exists(COMPOSE_DSO_PATH) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build libsimple_lexical_compose_v1.so via build-lexical-compose-provider.shs")
val (_out, _err, rc) = process_run("sh", ["scripts/bootstrap/build-lexical-compose-provider.shs"])
expect(rc).to_equal(0)
expect(file_exists(COMPOSE_DSO_PATH)).to_equal(true)
```

</details>

#### achieves zero mismatches across all 22 admitted input states and tricky lexical blocks

- Run exhaustive 22-state x 32-block differential comparison against lexical_block_summary_scalar_v1
   - Expected: states.len() equals `LEXICAL_TRANSITION_STATE_COUNT_V1 as i64`
   - Expected: checked equals `22 * blocks.len()`
   - Expected: mismatches equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run exhaustive 22-state x 32-block differential comparison against lexical_block_summary_scalar_v1")
lexical_native_compose_reset_session_v1()
val states = lexical_transition_admitted_states_v1()
expect(states.len()).to_equal(LEXICAL_TRANSITION_STATE_COUNT_V1 as i64)
val blocks = _tricky_blocks()
var mismatches = 0
var checked = 0
var si = 0
while si < states.len():
    val st = states[si]
    var bi = 0
    while bi < blocks.len():
        val blk = blocks[bi]
        val scalar_sum = lexical_block_summary_scalar_v1(blk, st).unwrap()
        val native_sum = lexical_native_compose_block_v1(blk, st, COMPOSE_DSO_PATH).unwrap()
        if native_sum != scalar_sum:
            mismatches = mismatches + 1
        checked = checked + 1
        bi = bi + 1
    si = si + 1
expect(checked).to_equal(22 * blocks.len())
expect(mismatches).to_equal(0)
```

</details>

#### matches scalar oracle on 24 real compiler .spl files, multi-file boundaries, and StructuralIndex

- Compare native C11 compose batch and StructuralIndex against scalar oracle
   - Expected: native_res.receipt.native_compose_executed is true
   - Expected: native_res.receipt.cuda_executed is false
   - Expected: native_res.receipt.files_scanned equals `files.len()`
   - Expected: scalar_res.receipt.native_compose_executed is false
   - Expected: native_res.files.len() equals `scalar_res.files.len()`
   - Expected: native_res.positions equals `scalar_res.positions`
   - Expected: native_res.kinds equals `scalar_res.kinds`
   - Expected: file_mismatches equals `0`
   - Expected: block_mismatches equals `0`
   - Expected: nat_idx.positions equals `sca_idx.positions`
   - Expected: nat_idx.kinds equals `sca_idx.kinds`
   - Expected: nat_idx.blocks equals `sca_idx.blocks`
   - Expected: b_res.files[0].output_state.quote_kind equals `LexicalQuoteKindV1.Double`
   - Expected: b_res.files[1].output_state.quote_kind equals `LexicalQuoteKindV1.None`
   - Expected: b_res.files[1].structural_count equals `7`
   - Expected: b_res.files[2].output_state.in_line_comment is true
   - Expected: b_res.files[3].block_count equals `0`
   - Expected: b_res.files[4].output_state.in_line_comment is false
   - Expected: b_res.files[4].structural_count equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 72 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compare native C11 compose batch and StructuralIndex against scalar oracle")
val files = _collect_compiler_spl_files(24)
expect(files.len()).to_be_greater_than(15)

var native_opts = lexical_native_compose_default_options_v1()
native_opts.provider_path = COMPOSE_DSO_PATH
native_opts.fallback = OffloadFallbackPolicy.RequireRequested
val native_res = lexical_native_compose_batch_v1(files, native_opts).unwrap()
expect(native_res.receipt.native_compose_executed).to_equal(true)
expect(native_res.receipt.cuda_executed).to_equal(false)
expect(native_res.receipt.files_scanned).to_equal(files.len())

var scalar_opts = lexical_native_compose_default_options_v1()
scalar_opts.force_compose_unavailable = true
scalar_opts.fallback = OffloadFallbackPolicy.AllowCpu
val scalar_res = lexical_native_compose_batch_v1(files, scalar_opts).unwrap()
expect(scalar_res.receipt.native_compose_executed).to_equal(false)

expect(native_res.files.len()).to_equal(scalar_res.files.len())
expect(native_res.positions).to_equal(scalar_res.positions)
expect(native_res.kinds).to_equal(scalar_res.kinds)

var file_mismatches = 0
var block_mismatches = 0
var fi = 0
while fi < native_res.files.len():
    val nf = native_res.files[fi]
    val sf = scalar_res.files[fi]
    if nf.output_state != sf.output_state or nf.fallback_bits != sf.fallback_bits or
       nf.canonical_usable != sf.canonical_usable or nf.structural_count != sf.structural_count or
       nf.structural_offset_start != sf.structural_offset_start or nf.blocks.len() != sf.blocks.len():
        file_mismatches = file_mismatches + 1
    var bi = 0
    while bi < nf.blocks.len():
        if nf.blocks[bi] != sf.blocks[bi]:
            block_mismatches = block_mismatches + 1
        bi = bi + 1
    fi = fi + 1
expect(file_mismatches).to_equal(0)
expect(block_mismatches).to_equal(0)

# Multi-file isolation + StructuralIndex parity
val dialect = _parity_dialect()
val snap = SourceSnapshot(
    id: snapshot_id(artifact_id(hash128(5u64, 6u64), 1u32), 1u64),
    parent_id: nil,
    bytes: "fn pair(x, y): [x, y] # cmt\nval s = \"(ignored)\"\n".bytes(),
    newline_starts: [0, 28]
)
val nat_idx = lexical_native_build_structural_index_v1(
    dialect, snap, FallbackPolicy.RequireRequested, native_opts).unwrap()
val sca_idx = lexical_native_build_structural_index_v1(
    dialect, snap, FallbackPolicy.AllowScalar, scalar_opts).unwrap()
expect(nat_idx.positions).to_equal(sca_idx.positions)
expect(nat_idx.kinds).to_equal(sca_idx.kinds)
expect(nat_idx.blocks).to_equal(sca_idx.blocks)

val boundary_sources = [
    "val unclosed = \"never closed".bytes(),
    "fn ok(a, b): [a, b]".bytes(),
    "# unclosed comment".bytes(),
    [],
    "val z = (1, 2)".bytes()
]
val b_res = lexical_native_compose_batch_v1(boundary_sources, native_opts).unwrap()
expect(b_res.files[0].output_state.quote_kind).to_equal(LexicalQuoteKindV1.Double)
expect(b_res.files[1].output_state.quote_kind).to_equal(LexicalQuoteKindV1.None)
expect(b_res.files[1].structural_count).to_equal(7)
expect(b_res.files[2].output_state.in_line_comment).to_equal(true)
expect(b_res.files[3].block_count).to_equal(0)
expect(b_res.files[4].output_state.in_line_comment).to_equal(false)
expect(b_res.files[4].structural_count).to_equal(3)
```

</details>

#### combines live CUDA mask scan with native C11 compose and matches scalar oracle

- Build CUDA DSO if needed and run lexical_native_compose_and_index_cuda_v1 on 24 compiler files
   - Expected: grc equals `0`
   - Expected: file_exists(CUDA_DSO_PATH) is true
   - Expected: cuda_res.receipt.cuda_executed is true
   - Expected: cuda_res.receipt.native_compose_executed is true
   - Expected: cuda_res.positions equals `cpu_res.positions`
   - Expected: cuda_res.kinds equals `cpu_res.kinds`
   - Expected: cuda_res.files.len() equals `cpu_res.files.len()`
   - Expected: cf.output_state equals `pf.output_state`
   - Expected: cf.fallback_bits equals `pf.fallback_bits`
   - Expected: cf.canonical_usable equals `pf.canonical_usable`
   - Expected: cf.structural_count equals `pf.structural_count`
   - Expected: cf.blocks equals `pf.blocks`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build CUDA DSO if needed and run lexical_native_compose_and_index_cuda_v1 on 24 compiler files")
val (_gout, _gerr, grc) = process_run("sh", ["scripts/bootstrap/build-gpu-lexical-provider.shs"])
expect(grc).to_equal(0)
expect(file_exists(CUDA_DSO_PATH)).to_equal(true)

val files = _collect_compiler_spl_files(24)
var opts = lexical_native_compose_default_options_v1()
opts.provider_path = COMPOSE_DSO_PATH
opts.cuda_provider_path = CUDA_DSO_PATH
opts.min_cuda_bytes = 0
opts.fallback = OffloadFallbackPolicy.RequireRequested

val cuda_res = lexical_native_compose_and_index_cuda_v1(files, opts).unwrap()
expect(cuda_res.receipt.cuda_executed).to_equal(true)
expect(cuda_res.receipt.native_compose_executed).to_equal(true)
expect(cuda_res.receipt.fast_skipped_blocks).to_be_greater_than(0)

var cpu_opts = lexical_native_compose_default_options_v1()
cpu_opts.provider_path = COMPOSE_DSO_PATH
cpu_opts.fallback = OffloadFallbackPolicy.RequireRequested
val cpu_res = lexical_native_compose_batch_v1(files, cpu_opts).unwrap()

expect(cuda_res.positions).to_equal(cpu_res.positions)
expect(cuda_res.kinds).to_equal(cpu_res.kinds)
expect(cuda_res.files.len()).to_equal(cpu_res.files.len())
var fi = 0
while fi < cuda_res.files.len():
    val cf = cuda_res.files[fi]
    val pf = cpu_res.files[fi]
    expect(cf.output_state).to_equal(pf.output_state)
    expect(cf.fallback_bits).to_equal(pf.fallback_bits)
    expect(cf.canonical_usable).to_equal(pf.canonical_usable)
    expect(cf.structural_count).to_equal(pf.structural_count)
    expect(cf.blocks).to_equal(pf.blocks)
    fi = fi + 1
```

</details>

#### fails closed under RequireRequested and falls back honestly under AllowCpu when DSO unavailable

- Verify forced compose and CUDA unavailability behavior
   - Expected: req_res.is_err() is true
   - Expected: allow_res.receipt.native_compose_executed is false
   - Expected: allow_res.receipt.cuda_executed is false
   - Expected: allow_res.receipt.fallback_reason equals `LEXICAL_COMPOSE_PROVIDER_UNAVAILABLE_ERR_V1`
   - Expected: allow_res.positions.len() equals `6`
   - Expected: cuda_req_res.is_err() is true
   - Expected: cuda_allow_res.receipt.cuda_executed is false
   - Expected: cuda_allow_res.receipt.native_compose_executed is true
   - Expected: cuda_allow_res.receipt.fallback_reason equals `LEXICAL_COMPOSE_CUDA_UNAVAILABLE_ERR_V1`
   - Expected: cuda_allow_res.positions.len() equals `6`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify forced compose and CUDA unavailability behavior")
val files = ["fn demo(x): [x, 1]\n".bytes()]

var req_opts = lexical_native_compose_default_options_v1()
req_opts.force_compose_unavailable = true
req_opts.fallback = OffloadFallbackPolicy.RequireRequested
val req_res = lexical_native_compose_batch_v1(files, req_opts)
expect(req_res.is_err()).to_equal(true)
expect(req_res.unwrap_err()).to_contain(LEXICAL_COMPOSE_PROVIDER_UNAVAILABLE_ERR_V1)

var allow_opts = lexical_native_compose_default_options_v1()
allow_opts.force_compose_unavailable = true
allow_opts.fallback = OffloadFallbackPolicy.AllowCpu
val allow_res = lexical_native_compose_batch_v1(files, allow_opts).unwrap()
expect(allow_res.receipt.native_compose_executed).to_equal(false)
expect(allow_res.receipt.cuda_executed).to_equal(false)
expect(allow_res.receipt.fallback_reason).to_equal(LEXICAL_COMPOSE_PROVIDER_UNAVAILABLE_ERR_V1)
expect(allow_res.positions.len()).to_equal(6)

var cuda_req = lexical_native_compose_default_options_v1()
cuda_req.provider_path = COMPOSE_DSO_PATH
cuda_req.force_cuda_unavailable = true
cuda_req.min_cuda_bytes = 0
cuda_req.fallback = OffloadFallbackPolicy.RequireRequested
val cuda_req_res = lexical_native_compose_and_index_cuda_v1(files, cuda_req)
expect(cuda_req_res.is_err()).to_equal(true)
expect(cuda_req_res.unwrap_err()).to_contain(LEXICAL_COMPOSE_CUDA_UNAVAILABLE_ERR_V1)

var cuda_allow = cuda_req
cuda_allow.fallback = OffloadFallbackPolicy.AllowCpu
val cuda_allow_res = lexical_native_compose_and_index_cuda_v1(files, cuda_allow).unwrap()
expect(cuda_allow_res.receipt.cuda_executed).to_equal(false)
expect(cuda_allow_res.receipt.native_compose_executed).to_equal(true)
expect(cuda_allow_res.receipt.fallback_reason).to_equal(LEXICAL_COMPOSE_CUDA_UNAVAILABLE_ERR_V1)
expect(cuda_allow_res.positions.len()).to_equal(6)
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

- **Requirements:** `REQ-W9-CMP-001, REQ-W9-CMP-002, REQ-W9-CMP-003, REQ-W9-CMP-004`
- **Plan:** `N/A (Wave 9 W9-NATIVE-COMPOSE)`
- **Design:** `N/A (Wave 9 W9-NATIVE-COMPOSE)`
- **Research:** `doc/09_report/perf/w8_gpu_hybrid_parser_profile_2026-12-07.md`


</details>
