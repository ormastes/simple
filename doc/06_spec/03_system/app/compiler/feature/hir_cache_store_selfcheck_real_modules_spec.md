# HIR Cache Store Self-Check Acceptance Specification

> Exercises the real driver-level HIR cache store gate (`hir_cache_selfcheck_blob` and `hir_cache_first_difference`) on real repository modules (`src/lib/common/traceability/schema.spl`, `src/lib/common/plugin/iface_id.spl`) and proves damaged or drifted blobs are refused with exact diagnostics.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# HIR Cache Store Self-Check Acceptance Specification

Exercises the real driver-level HIR cache store gate (`hir_cache_selfcheck_blob` and `hir_cache_first_difference`) on real repository modules (`src/lib/common/traceability/schema.spl`, `src/lib/common/plugin/iface_id.spl`) and proves damaged or drifted blobs are refused with exact diagnostics.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application (Compiler) |
| Status | Active |
| Requirements | `stage3_hir_cache_reencode_selfcheck_and_low_store_rate_2026_10_19` |
| Coverage | `src/compiler/80.driver/driver_hir_cache.spl` (80%), `src/compiler/20.hir/hir_codec.spl` (80%) |
| Bug Record | `doc/08_tracking/bug/stage3_hir_cache_reencode_selfcheck_and_low_store_rate_2026_10_19.md` |
| Source | `test/03_system/app/compiler/feature/hir_cache_store_selfcheck_real_modules_spec.spl` |
| Updated | 2026-12-13 |
| Stubs | 0 |

## Overview

The HIR cache publishes a lowered module only when the store-side self-check (`hir_cache_selfcheck_blob`: decode, then re-encode byte-for-byte) returns an empty verdict. Stage 3 previously logged `[hir-cache] SELFCHECK FAILED ... reason=reencode line=34858 field=1 expected=10 got=0` and stored only 25 of 771 modules (fixed in `4bfbdd605f0` by preserving `SymbolId` key identity in `hc_order_symbol_id_keys_v1`), and an RC68 Windows build refused `src/lib/common/traceability/schema.spl` with `reader kind=malformed detail=truncated`. This acceptance specification runs the exact store gate on real repository modules and verifies that damaged or drifted blobs are still rejected with actionable diagnostics.

## Examples

```simple
val blob = store_gate_blob("src/lib/common/traceability/schema.spl")
expect(hir_cache_selfcheck_blob(blob)).to_equal("")
```

**Requirements:** `stage3_hir_cache_reencode_selfcheck_and_low_store_rate_2026_10_19`
**Bug Record:** `doc/08_tracking/bug/stage3_hir_cache_reencode_selfcheck_and_low_store_rate_2026_10_19.md`

## Scenarios

### Store gate admits real modules

#### admits the traceability schema module that RC68 refused

- Lower `src/lib/common/traceability/schema.spl` and encode it
   - Expected: `blob.len()` is greater than `0`
- Verify: the store self-check verdict is empty (entry would be stored)
   - Expected: `hir_cache_selfcheck_blob(blob)` equals `""`

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower src/lib/common/traceability/schema.spl and encode it")
val blob = store_gate_blob("src/lib/common/traceability/schema.spl")
step("Verify: the store self-check verdict is empty (entry would be stored)")
expect(hir_cache_selfcheck_blob(blob)).to_equal("")
```

</details>

#### admits a structs-only module whose values were once written absent

- Lower `src/lib/common/plugin/iface_id.spl` and encode it
   - Expected: `blob.len()` is greater than `0`
- Verify: no reencode `got=0` drift; verdict is empty
   - Expected: `hir_cache_selfcheck_blob(blob)` equals `""`

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower src/lib/common/plugin/iface_id.spl and encode it")
val blob = store_gate_blob("src/lib/common/plugin/iface_id.spl")
step("Verify: no reencode got=0 drift; verdict is empty")
expect(hir_cache_selfcheck_blob(blob)).to_equal("")
```

</details>

### Store gate still refuses damaged blobs

#### names a truncated blob as a decode refusal

- Cut a real blob in half and run the store self-check
   - Expected: `blob.len()` is greater than `0`
- Verify: the verdict starts with `reason=decode`, so it is never stored
   - Expected: `verdict` starts with `"reason=decode"`

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Cut a real blob in half and run the store self-check")
val blob = store_gate_blob("src/lib/common/plugin/iface_id.spl")
val damaged = blob.substring(0, blob.len() / 2)
val verdict = hir_cache_selfcheck_blob(damaged)
step("Verify: the verdict starts with reason=decode, so it is never stored")
expect(verdict).to_start_with("reason=decode")
```

</details>

#### locates the first differing line and field of a drifted re-encode

- Compare an expected frame with a `got=0` drift in field 1 of line 2
   - Expected: `diff` equals `"line=2 field=1 expected=10 got=0"`

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compare an expected frame with a got=0 drift in field 1 of line 2")
val diff = hir_cache_first_difference("hdr\n10\tx\n", "hdr\n0\tx\n")
expect(diff).to_equal("line=2 field=1 expected=10 got=0")
```

</details>

</details>
