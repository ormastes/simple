# checked_ops_arith_spec

> Validates pre-effect exact-integer extent bounds, fixed-width arithmetic overflow/shift

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# checked_ops_arith_spec

Validates pre-effect exact-integer extent bounds, fixed-width arithmetic overflow/shift

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/rt_base/checked_ops_arith_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and Audience
Validates pre-effect exact-integer extent bounds, fixed-width arithmetic overflow/shift
classification, and multi-module inlined semantic identity resolution for compiler and runtime engineers.

Scope: std.common.rt_base.{checked_ops_v1, semantic_origin_v1}
Requirements: REQ-SAN-003, REQ-SAN-005, REQ-SPY-003
Research: doc/01_research/local/spy_sessions_and_sanitizers_carbon.md
Plan: doc/03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md
Architecture: doc/04_architecture/spy_sessions_and_sanitizers_carbon_v1.md
Design: doc/05_design/spy_sessions_and_sanitizers_carbon_design_2026-12-11.md

## Assumptions and preconditions
Run from the repository root. No hardware, network or deployed service is needed.
## Operator workflow
Run `bin/simple test test/01_unit/lib/rt_base/checked_ops_arith_spec.spl`; every scenario is expected to pass.
## Evidence
Each scenario builds a capture string from the values it observed and asserts on that string, so a failure shows the observed values.
## Limitations
Interpreter-mode evidence. Native behaviour is qualified separately by the probes under test/fixtures/spy.
## Verification guidance and troubleshooting
A failing scenario prints the expected and the observed value; fix the module named in the failing step and re-run this spec.
## Generation history
The manual under doc/06_spec is generated from this file by spipe-docgen; change the spec, not the manual.

## Scenarios

#### captures I64_MIN divided by -1 and zero divisor before host trap (boundary negative case)

_Section: Primary workflow_

- Evaluate check_i64_div_v1 on CHECKED_I64_MIN / -1 and 42 / 0
   - Expected: min_div.ok is false
   - Expected: checked_op_error_name_v1(min_div.error) equals `signed_min_div_neg_one`
   - Expected: zero_div.ok is false
   - Expected: checked_op_error_name_v1(zero_div.error) equals `divide_by_zero`
   - Expected: ok_div.ok is true
   - Expected: ok_div.value equals `-42) # explained: -84 / 2 verified mathematical quotient`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-003
# @req REQ-SAN-005
step("Evaluate check_i64_div_v1 on CHECKED_I64_MIN / -1 and 42 / 0")
val min_div = check_i64_div_v1(CHECKED_I64_MIN, -1)
val zero_div = check_i64_div_v1(42, 0)
val ok_div = check_i64_div_v1(-84, 2)
val capture_arith = "{checked_op_error_name_v1(min_div.error)}|{checked_op_error_name_v1(zero_div.error)}|{ok_div.value}"
expect(min_div.ok).to_equal(false)
expect(checked_op_error_name_v1(min_div.error)).to_equal("signed_min_div_neg_one")
expect(zero_div.ok).to_equal(false)
expect(checked_op_error_name_v1(zero_div.error)).to_equal("divide_by_zero")
expect(ok_div.ok).to_equal(true)
expect(ok_div.value).to_equal(-42) # explained: -84 / 2 verified mathematical quotient
expect(capture_arith).to_contain("signed_min_div_neg_one")
```

</details>

#### computes shifted output cleanly and rejects out-of-range shift counts (negative case)

- Invoke check_i64_shl_v1 across valid shift 4 and invalid shifts -1 and 64
   - Expected: shifted.ok is true
   - Expected: shifted.value equals `48) # explained: 3 << 4 == 48 (fixes input-return defect`
   - Expected: neg_sh.ok is false
   - Expected: wide_sh.ok is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-005
step("Invoke check_i64_shl_v1 across valid shift 4 and invalid shifts -1 and 64")
val shifted = check_i64_shl_v1(3, 4)
val neg_sh = check_i64_shl_v1(3, -1)
val wide_sh = check_i64_shl_v1(3, 64)
val capture_shift = "{shifted.value}:{checked_op_error_name_v1(wide_sh.error)}"
expect(shifted.ok).to_equal(true)
expect(shifted.value).to_equal(48) # explained: 3 << 4 == 48 (fixes input-return defect)
expect(neg_sh.ok).to_equal(false)
expect(wide_sh.ok).to_equal(false)
expect(capture_shift).to_contain("shift_out_of_range")
```

</details>

#### rejects negative offsets and one-past accesses without subtraction overflow (boundary negative case)

- Test adjacent allocation extent 16 against valid last-byte, huge-width, and negative offset
   - Expected: checked_op_error_name_v1(last_byte) equals `none`
   - Expected: checked_op_error_name_v1(one_past) equals `out_of_bounds`
   - Expected: checked_op_error_name_v1(huge_width) equals `out_of_bounds`
   - Expected: checked_op_error_name_v1(neg_off) equals `negative_offset_or_width`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SAN-003
step("Test adjacent allocation extent 16 against valid last-byte, huge-width, and negative offset")
val last_byte = check_extent_bounds_v1(15, 1, 16)
val one_past = check_extent_bounds_v1(15, 2, 16)
val huge_width = check_extent_bounds_v1(1, CHECKED_I64_MAX, 16)
val neg_off = check_extent_bounds_v1(-4, 4, 16)
val capture_bounds = "{checked_op_error_name_v1(last_byte)}/{checked_op_error_name_v1(one_past)}/{checked_op_error_name_v1(huge_width)}"
expect(checked_op_error_name_v1(last_byte)).to_equal("none")
expect(checked_op_error_name_v1(one_past)).to_equal("out_of_bounds")
expect(checked_op_error_name_v1(huge_width)).to_equal("out_of_bounds")
expect(checked_op_error_name_v1(neg_off)).to_equal("negative_offset_or_width")
expect(capture_bounds).to_contain("out_of_bounds")
```

</details>

#### distinguishes multi-module and inlined site copies and rejects stale manifest incarnations

- Build two module manifests sharing local site IDs and resolve active vs stale selectors
   - Expected: active_hits.len() equals `2) # explained: two distinct emitted/inlined site entries matched`
   - Expected: stale_hits.len() equals `0) # explained: stale manifest incarnation refused cleanly`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SPY-003
step("Build two module manifests sharing local site IDs and resolve active vs stale selectors")
val build = SemanticBuildIdV1(digest: "sha256:identity-v1")
val o1 = SemanticOriginV1(
    build_id: build, module_name: "mod.alpha", canonical_fn: "read_slot",
    source_file: "alpha.spl", line: 10, column: 5, inline_parent_sites: [],
    op_kind: MirCheckOpKindV1.PoolHandleRead, discriminator: 1, synthetic: false
)
val o2 = SemanticOriginV1(
    build_id: build, module_name: "mod.alpha", canonical_fn: "read_slot",
    source_file: "alpha.spl", line: 22, column: 5, inline_parent_sites: [10],
    op_kind: MirCheckOpKindV1.PoolHandleRead, discriminator: 2, synthetic: false
)
val manifest = BuildCheckManifestV1(
    build_id: build, manifest_incarnation: 3, mir_schema_version: 1,
    target_triple: "x86_64-linux-gnu", backend_name: "mir_interpreter",
    abi_name: "sysv", module_name: "mod.alpha",
    module_instance: ModuleInstanceIdV1(value: 101),
    entries: [
        BuildSiteEntryV1(desc: MirCheckOpDescV1(origin: o1, site_id: 7, width_bits: 64, alignment_bytes: 8, addr_space: 0, wrapping: false, has_lane_mask: false), disposition: FoldedSiteDispositionKindV1.Emitted, inlined_target_site: None),
        BuildSiteEntryV1(desc: MirCheckOpDescV1(origin: o2, site_id: 8, width_bits: 64, alignment_bytes: 8, addr_space: 0, wrapping: false, has_lane_mask: false), disposition: FoldedSiteDispositionKindV1.InlinedInto, inlined_target_site: Some(SiteIdValueV1(value: 7)))
    ]
)
val sel_ok = ExecutionSelectorV1(build_id: build, module_instance: ModuleInstanceIdV1(value: 101), manifest_incarnation: 3, module_filter: "mod.alpha", function_filter: "read_slot", site_ids: [], op_kind_filter: None)
val sel_stale = ExecutionSelectorV1(build_id: build, module_instance: ModuleInstanceIdV1(value: 101), manifest_incarnation: 2, module_filter: "mod.alpha", function_filter: "read_slot", site_ids: [], op_kind_filter: None)
val active_hits = build_manifest_resolve_selector_v1(manifest, sel_ok)
val stale_hits = build_manifest_resolve_selector_v1(manifest, sel_stale)
val k1 = semantic_origin_normalized_key_v1(o1)
val k2 = semantic_origin_normalized_key_v1(o2)
val capture_id = "{k1} != {k2}"
expect(active_hits.len()).to_equal(2) # explained: two distinct emitted/inlined site entries matched
expect(stale_hits.len()).to_equal(0) # explained: stale manifest incarnation refused cleanly
expect(k1).to_contain("pool_handle_read#1") # explained: discriminator 1 names the first inlined copy
expect(k2).to_contain("pool_handle_read#2") # explained: discriminator 2 names the second inlined copy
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

Source: `test/01_unit/lib/rt_base/checked_ops_arith_spec.spl`; SHA-256: `0846932247370ca7bac07efe48e8dcd11ea6f4cca4cab83eb7bb31f4a76e5d25`.
