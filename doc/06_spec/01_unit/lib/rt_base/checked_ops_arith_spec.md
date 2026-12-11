# Checked Pre-Effect Predicates & Semantic Origin Specification

- **Source Spec:** [checked_ops_arith_spec.spl](../../../../test/01_unit/lib/rt_base/checked_ops_arith_spec.spl)
- **Source Hash (SHA-256):** `765dfdaf6be50276952ed71994648e62cf75ff90e15c97badc5dad83d3bf50e9`
- **Status:** Active

## Purpose & Audience

This manual documents pre-effect mathematical bounds, overflow/shift classification, and multi-module semantic site resolution in `std.common.rt_base` for Simple compiler, interpreter, and sanitizer runtime engineers.

## Scope & Preconditions

- Modules covered: `src/lib/common/rt_base/checked_ops_v1.spl`, `src/lib/common/rt_base/semantic_origin_v1.spl`.
- Preconditions: pure no-allocation `std-rt-base` execution without LLVM or OS dependencies.

## Primary Workflow

1. Assign each checkable MIR operation a `SemanticOriginV1` before lowering erases width or signedness.
2. Invoke `check_i64_div_v1`, `check_i64_shl_v1`, and `check_extent_bounds_v1` prior to performing any memory access or host machine integer instruction.
3. Resolve runtime selectors against `BuildCheckManifestV1` requiring exact `(build_id, module_instance, manifest_incarnation)` matches.

## Scenarios

- Step 1: Evaluate `check_i64_div_v1` on `CHECKED_I64_MIN / -1` and `42 / 0`, classifying `signed_min_div_neg_one` and `divide_by_zero` without trapping.
- Step 2: Invoke `check_i64_shl_v1` on valid shift `3 << 4` (`48`) and out-of-range shifts `-1` and `64` (`shift_out_of_range`).
- Step 3: Validate `check_extent_bounds_v1` on adjacent last-byte (`15, 1, 16`), one-past (`15, 2, 16`), huge `CHECKED_I64_MAX` width, and negative offset boundaries.
- Step 4: Resolve `BuildCheckManifestV1` with active vs stale `manifest_incarnation`, keeping multi-module and inlined sites distinct.

## Verification & Expected Outcomes

All arithmetic traps (`SignedMinDivNegOne`, `DivideByZero`, `ShiftOutOfRange`) and spatial overflow edges return structured `CheckedOpErrorKindV1` outcomes before touching payload memory; stale manifest incarnations return zero resolved sites.

## Evidence & Provenance

```text
CHECKED_I64_MIN/-1 -> signed_min_div_neg_one (ok=false)
3 << 4 -> 48; shift 64 -> shift_out_of_range
one-past(15, 2, 16) -> out_of_bounds; huge_width -> out_of_bounds
active_manifest_hits=2; stale_manifest_hits=0
```

## Requirements Traceability

- `REQ-SAN-003` · `REQ-SAN-005` · `REQ-SPY-003`

## Unsupported Modes & Limitations

- Raw integer checks do not fabricate heap provenance; object lifetime checks require `ObjectDirectoryV1` or `BuildCheckManifestV1` binding.

## Troubleshooting & Recovery

- On `out_of_bounds` or `shift_out_of_range`, inspect the attached `SemanticOriginV1` key (`module::fn@line:col|op#disc`) and verify caller width normalization before effect execution.

## Generation History

- Generated and verified against SHA-256 `765dfdaf6be50276952ed71994648e62cf75ff90e15c97badc5dad83d3bf50e9` on 2026-12-11.
