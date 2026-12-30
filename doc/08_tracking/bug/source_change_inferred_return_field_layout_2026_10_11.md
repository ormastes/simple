# SourceChangeShape returned text field is corrupted under the retained native producer

**Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)

Producer: admitted historical Stage 2 SHA-256 `a4e44d0999f5cb0a50882c0e3b828e65e98351a541bef81c93892de0cfd1b5c6`. Source base: `7f445e481c2e2ebdff3ef7e1b0aa70a49beca45b` plus the owned contracts/cases. Three native builds succeeded with no stub fallback, closed process-tree receipts, and preserved producer/entry caches.

The empty valid event case must return `SourceChangeShapeV1(valid: true, reason: "well_formed_change_batch")`. The first probe exits 1 before any case passes. Instrumentation observes valid=true, but reason prints `1`. Importing the return type and annotating the receiving value still produces valid=true with an empty reason; its additional inferred control remains broken. Thus this is not repaired by the explicit nominal control. Root cause remains unresolved across constructor/return metadata, transport and field projection; do not assert a caller-inference-only fix.

Evidence: `build/native_probe/source-contracts-v1/cycle1/`, `cycle2/`, final `run.log`, `cycle3-run-counts.json` and `cycle3-identity.json`. All have zero observed case passes. The independent `test/fixtures/compiler/source_change_return_field_inference_probe.spl` is an authored reproducer, UNRUN separately; the observed failing call is retained in the shared native probe.

The native harness marks its explicit type/import control as a workaround diagnostic and remains failing. Common contracts and five SSpec scenarios are not qualified. Fix or requalify field transport on a current immutable producer, then execute the actual cases once. Do not change record widths or result semantics merely to make this historical producer pass.

## Retained HIR symbol metadata inspection

The historical producer's retained contracts entry
`d8429deef61f247ca820718d5c123b2c946c963839b93fe19bdc75d893a487a4.hir`
has 11,490 lines, zero integer `3` tokens and 105 `N` tokens. The scope
symbol maps encode `SourceChangeShapeV1` followed by `N` at lines
2488/2489, 2959/2960 and 3123/3124. The struct declaration encodes a present
symbol with ID `N` at line 10248, immediately before its name and two-field
list. The generated codec writes scope symbol IDs through put_i64 and
decodes `N` as nil; these are not optional text/documentation fields.

This matches the documented old staged-native serializer defect in
[hir_codec_put_i64_three_encoded_as_nil_native_2026-10-10.md](hir_codec_put_i64_three_encoded_as_nil_native_2026-10-10.md), whose source
fix is already present in current release. The historical producer also
writes the old W-only cache frame rather than the current checksum envelope.
A newer source tree does not repair that frozen producer's own serializer.

This proves malformed persisted symbol metadata in the retained artifact.
It does not prove that a cache load caused the returned-field failure, or
that fixing the codec alone fixes constructor/return/projection behavior.
No source widths, exports or result semantics were changed; no fourth native
retry was performed. Inspection provenance is retained in
`build/native_probe/source-contracts-v1/retained-hir-symbol-inspection.json`.

Next qualification must use a newly admitted producer with the codec fix and
intact symbol IDs, retain fresh/warm cache identities, then establish actual
returned fields and real case counts. Full CLI/TestRunner qualification and
authenticated review admission remain required before this draft can land.

## Verification pending (n88_b, 2026-11-04)

The retained-HIR inspection above ties the failure to the frozen producer's old codec (fixed in source). Re-qualify on a stage3 producer:

```
bin/simple native-build --entry test/fixtures/compiler/source_change_contract_native.spl -o build/source_change_contract.exe && build/source_change_contract.exe
```

Expect SOURCE_CONTRACT_RETURN_INFERRED_OK and 16 SOURCE_CONTRACT_CASE_PASS. Source shape pinned by `bin/simple.exe test test/01_unit/compiler/80.driver/n88b_native_workaround_shapes_spec.spl`.

## Re-qualified 2026-11-06 (WP2 reconcile lane)

`source_change_contract_native.spl` native-built from current `release/1.0.0`
with the seed (`bin/simple.exe native-build`, llc from `C:/msys64/clang64/bin`,
`CC` = llvm-mingw clang) and ran clean: `SOURCE_CONTRACT_RETURN_INFERRED_OK`,
16 x `SOURCE_CONTRACT_CASE_PASS`, `SOURCE_CONTRACT_RESULTS_PASS_16`, exit 0.
The probe and `contracts_v1.spl` were correct; the historical failure was the
frozen producer's old HIR codec (`put_i64` 3 encoded as nil), as the retained-HIR
inspection above concluded. A fresh build on a sparse worktree additionally needs
`llc` on PATH, `CC` set to the bootstrap clang, and `/tools/counterpart/` plus
`/src/compositions/` checked out; without them the failures are `llc not found`,
`Windows GNU linking requires bootstrap-owned clang through CC` and a missing
`simple_counterpart_abi.h`, none of which are source-change defects.

## WA-W2-3 Fixtures Audit (2026-11-26)
- **Classification:** `ROOT-FIXED+RETIRED` (stale `# @workaround` tag on `test/fixtures/compiler/source_change_contract_native.spl:1`).
- `source_change_contract_native.spl` already asserts `val inferred = source_contract_case_v1(0)` unconditionally alongside the `SourceChangeShapeV1` typed control, and `#7142` (`e61eb9c4a48` / `b6b3c251caa`) landed in `src/compiler`.
- Retired the stale `# @workaround` marker on line 1 while preserving `SourceChangeShapeV1`, `SOURCE_CONTRACT_RETURN_INFERRED_OK`, and the paired inferred-vs-explicit contract checks (`n88b_native_workaround_shapes_spec.spl` compatibility preserved); verified clean HIR/MIR/LLVM lowering (`hir=0 mir=0 llvm=0 void=0`) on inferred two-module `source_contract_case_v1` and `b05_d.spl`.

## 2026-12-22 verification (linux_x86_64)

Closed. SOURCE_CONTRACT_RETURN_INFERRED_OK, 16 SOURCE_CONTRACT_CASE_PASS, SOURCE_CONTRACT_RESULTS_PASS_16, exit 0; contracts_v1_spec.spl 5/5, n88b_native_workaround_shapes_spec.spl 8/8 PASS. This is the native re-qualification the 2026-11-04 note asked for.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
