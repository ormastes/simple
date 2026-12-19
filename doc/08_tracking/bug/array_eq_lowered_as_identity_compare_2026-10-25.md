# Array `==` / `!=` lowered as an identity compare (Stage-2 native codegen)

- Date: 2026-10-25
- Status: CLOSED (2026-12-19) — root fix in `expr_dispatch.spl`, all `@workaround` sites removed, Stage-2 native `STAGE2_TIP` verified
- Found by: Phase 3 broad sweep (run-28s)

## Symptom
The Stage 3 self-build (parse sharding on) stops after about 98 s with
`error: parse-shard closure selector mapping mismatch`
(src/app/cli/native_build_parse_closure_owner.spl, `selected_roots != canonical.unwrap()`).
The Stage 2 build of the same source passes that check.

## Reproduction (Stage-2 native)
The following programs were built by the Stage 2 compiler and then run:
- `[text]` lists built separately with equal content print `!= true`, `== false`.
- `[i64] [1,2] != [1,2]` prints `true`.
- `[u8] [1,2,3] == [1,2,3]` prints `false`.

The spec is test/01_unit/app/cli/array_eq_identity_compare_spec.spl. It shows red only when built natively by an affected compiler.

## Root cause (suspected routing gap)
In the Stage 3 binary, `native_build_parse_closure_write_v1` calls `unwrap` on both Results and then goes straight to
`file_hash_sha256`, with no `rt_native_eq` call. The array comparison is therefore a raw word (pointer)
compare. The runtime's `rt_native_eq` already compares registered arrays element-wise
(runtime_native.c), and MIR has `emit_runtime_word_eq` for it. Array-typed Eq/NotEq is apparently
not routed there. This is inferred from the emitted calls; the MIR lowering path itself has not been traced.
The same wrong result also appears in programs built by the Stage 3 compiler, so the defect is in the compiler source and not only in the Stage 2 binary.

## Fix / workaround
- Compiler fix (open): route array-typed `Eq`/`NotEq` through `emit_runtime_word_eq` in MIR lowering.
- Workaround (@workaround, this bug): `_parse_closure_text_list_eq_v1`, an element-wise compare, in
  native_build_parse_closure_owner.spl. Delete it once the compiler fix is in the producing compiler.
- Workaround site 2 (blocking the next step of the sharded self-build, where every parse-shard child failed with `entry-closure-request-identity-mismatch`): `_entry_closure_text_list_eq_v1` in
  src/compiler/80.driver/driver_build/native_entry_closure_owner.spl (`actual_roots == expected_roots`).
- Env alternative: `SIMPLE_PARSE_SHARDING=0`. However, the unsharded parent parse then OOMs at an 80G cap.

Other array-comparison sites that would be affected (INFERRED; not observed failing):
`src/compiler/70.backend/linker/managed_link_toolchain_closure_v1.spl:1389`,
`src/compiler/70.backend/linker/_LinkerWrapper/native_linking.spl:486` and `:488`.
Further candidates from a heuristic grep (not yet observed failing): driver_hir_archive_inventory_v1.spl:176 (`ordered_modules`),
cold_hir_compiler_publication_v1.spl:166/168 (`source_digests`), smf/package_image_v1.spl:121, 90.tools/verify/compare_features.spl:99.

## Status 2026-11-25 — all 4 workarounds removed from `src/`
- Root fix landed in `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:6837-6860` (`bin_is_array_eq` routes array `==`/`!=` through `emit_runtime_word_eq` -> `rt_native_eq`, already present in `rb5` `0285176e3a7b`).
- Removed `_parse_closure_text_list_eq_v1` in `src/app/cli/native_build_parse_closure_owner.spl` and `_entry_closure_text_list_eq_v1` in `src/compiler/80.driver/driver_build/native_entry_closure_owner.spl`, restoring direct `!=` and `==`.

## Wave C W3 Verification (2026-12-19)

- Host: `linux_aarch64`, checkout `0900435d3f85`, pinned `SEED_TIP` (`59dced1d2b11`) & `STAGE2_TIP` (`7c97737256b9`) from `c1f6d40415a5`.
- `SEED_TIP test --mode=interpreter` `test/01_unit/app/cli/array_eq_identity_compare_spec.spl`: `3 total, 3 passed, 0 failed` (`rc=0`).
- `SIMPLE_BIN="$STAGE2_TIP" "$SEED_TIP" run test/01_unit/compiler/codegen/native_array_eq_compares_contents_spec.spl`: `1 example, 0 failures`, `outcome=OK` (`rc=0`).
- Direct `STAGE2_TIP native-build --backend llvm` on `array_eq_repro.spl`: built (`rc=0`) and printed `BEGIN\ntrue\nfalse\nfalse\ntrue\ntrue\ntrue\ntrue\nfalse\nfalse\nEND` (`rc=0`).
- **Status:** `CLOSED (2026-12-19)`.
