# search_and_tile_boundaries_spec

> Verifies three-byte SIMD search selectivity, uniform-needle O(N) run scanning,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# search_and_tile_boundaries_spec

Verifies three-byte SIMD search selectivity, uniform-needle O(N) run scanning,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/05_perf/qualification/search_and_tile_boundaries_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

Verifies three-byte SIMD search selectivity, uniform-needle O(N) run scanning,
Two-Way high-density fallback, page-boundary safety, and Appendix A search corpora
for `src/runtime/providers/vector/text_level_kernels.c` and the Simple FFI search
surface.

## Scenarios

### PERF-Q5A-SIMD text search selectivity and boundaries

#### kernel source contract and ISA preservation

#### preserves all SIMD ISA kernels and implements selective filter and O(N) fallbacks

- Verify SIMD text kernel preserves all ISA levels and implements three-byte filter and O(N) fallbacks


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5A-SIMD
step("Verify SIMD text kernel preserves all ISA levels and implements three-byte filter and O(N) fallbacks")
val src = file_read(KERNEL_SRC)
expect(src).to_contain("__AVX512BW__")
expect(src).to_contain("__AVX2__")
expect(src).to_contain("__SSE2__")
expect(src).to_contain("__ARM_NEON")
expect(src).to_contain("__ARM_FEATURE_SVE")
expect(src).to_contain("utf8_find_invalid")
expect(src).to_contain("utf8_count")
expect(src).to_contain("ascii_check")
expect(src).to_contain("ascii_case")
expect(src).to_contain("pick_mid")
expect(src).to_contain("eq3_mask")
expect(src).to_contain("find_first_same")
expect(src).to_contain("find_last_same")
expect(src).to_contain("twoway_find")
```

</details>

#### compiled C kernel oracle and Appendix A corpora

#### passes C oracle across nlen 0..128, page boundaries, uniform needles, Two-Way fallback, and Appendix A

- Verify Appendix A distinctive and repetitive search corpora plus page-boundary and GPU tile crossovers
   - Expected: probe_exit equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5A-SIMD
step("Verify Appendix A distinctive and repetitive search corpora plus page-boundary and GPU tile crossovers")
val probe_exit = build_and_run_c_kernel_probe()
expect(probe_exit).to_equal(0)
```

</details>

#### Simple FFI search parity on Appendix A and boundary needles

#### matches expected offsets for distinctive, repetitive-end, and uniform-byte needles

- Verify Simple runtime SIMD search FFI on Appendix A patterns and uniform needles
   - Expected: rt_simd_str_search(hay_distinctive, "needle-at-end-xy") equals `512`
   - Expected: rt_simd_str_search(hay_repetitive, "aaaaaaaaaaaaaaxa") equals `512`
   - Expected: rt_simd_str_search(hay_uniform, "aaaaaaaaaaaaaaaa") equals `16`
   - Expected: rt_simd_str_last_index_of(hay_repetitive + hay_repetitive, "aaaaaaaaaaaaaaxa") equals `1040`
   - Expected: rt_simd_str_search(pad_a, "aaaaaaaaaaaaaaxa") equals `-1`
   - Expected: rt_simd_str_last_index_of(pad_a, "aaaaaaaaaaaaaaxa") equals `-1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-Q5A-SIMD
step("Verify Simple runtime SIMD search FFI on Appendix A patterns and uniform needles")
val pad_a = repeat_text("a", 512)
val hay_distinctive = pad_a + "needle-at-end-xy"
val hay_repetitive = pad_a + "aaaaaaaaaaaaaaxa"
val hay_uniform = repeat_text("a", 15) + "x" + repeat_text("a", 64)

expect(rt_simd_str_search(hay_distinctive, "needle-at-end-xy")).to_equal(512)
expect(rt_simd_str_search(hay_repetitive, "aaaaaaaaaaaaaaxa")).to_equal(512)
expect(rt_simd_str_search(hay_uniform, "aaaaaaaaaaaaaaaa")).to_equal(16)
expect(rt_simd_str_last_index_of(hay_repetitive + hay_repetitive, "aaaaaaaaaaaaaaxa")).to_equal(1040)
expect(rt_simd_str_search(pad_a, "aaaaaaaaaaaaaaxa")).to_equal(-1)
expect(rt_simd_str_last_index_of(pad_a, "aaaaaaaaaaaaaaxa")).to_equal(-1)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
