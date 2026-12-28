# Phase 4b (`0cab0412b8886e9c`) + Fresh Rust Seed (`b98193d7bddbb3a1`) Verified Bug Closures — Batch V36 (2026-12-29)

## Verification Environment & Artifacts

- **Host:** `linux_x86_64` (`x86_64-unknown-linux-gnu`)
- **Source SHA (bootstrap P4b):** `903f4d0145` (containing `43bdb49edb`, `7f44d1bd78`, `2c4cee8277`)
- **Source SHA (fresh Rust seed):** `fa5bf25201` (built with `--features llvm`)
- **Source SHA (verification checkout):** `8dd3226e444d1a893b0db4dc0807d52f15182874`
- **P4b Release Compiler (`simple`):** `54,234,432` bytes, `sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1` (`Simple v1.0.0-rc.1`, built in canonical `--compile-mode=file` without `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`)
- **Fresh Rust Seed (`simple`, `--features llvm`):** `sha256=b98193d7bddbb3a1f789f33fb84ad66a84993aef6e1d8039a38a49ba3d811916`

## Verified Closures (19 Bugs: 10 P1, 7 P2, 2 P3)

1. **`pure_transient_scope_reused_array_address_2026-12-13` (P1)**
   - `check-simple-core-runtime-smoke.shs` PASS on `P4b` (`simple_core_scope_reuse_archive_sha256=64402d01...`, `binary_sha256=4d312169...`, `stdout_sha256=e8921814...`).
   - `test/02_integration/compiler/backend/hosted_simple_core_scope_reuse_reproducer_spec.spl`: `2/2 PASS` against `P4b`-built `scope_reuse_simple_core`.
   - `test/02_integration/compiler/backend/hosted_simple_core_scope_reuse_prevention_spec.spl`: `2/2 PASS` against `P4b`-built `scope_reuse_simple_core`.
2. **`cold_hir_diagnostic_helper_closure_2026_10_11` (P1)**
   - `PYTHON=python3 sh scripts/check/check-cold-hir-path-diagnostic.shs --producer $P4B --backend llvm --producer-kind self-hosted ...`: `{"status": "PASS", "scope": "diagnostic-only-not-admission"}` (`rc=0`).
3. **`stage2_cranelift_codegen_scope_default_off_2026-11-07` (P1)**
   - `sh scripts/bootstrap/tests/cranelift-codegen-scope-rss-test.shs $P4B`: `rss 188MiB -> 84MiB over 34 modules; PASS — 41 objects, slope -3.1 MiB/module <= 5`.
4. **`scv_chunk_publication_concurrent_reader_2026-10-05` (P1)**
   - `test/04_smoke/native_scv_chunk_publication.spl` on `P4b` LLVM: `SCV_CHUNK_PUBLICATION checks=69 failures=0` (`rc=0`).
   - `test/04_smoke/native_scv_chunk_publication.spl` on `P4b` Cranelift (`--backend=cranelift --runtime-bundle core-c-bootstrap`): `SCV_CHUNK_PUBLICATION checks=69 failures=0` (`rc=0`).
5. **`phase2_matrix_hir_cache_decode_refusal_missing_module_surface_2026-11-12` (P1)**
   - `test/04_smoke/enum_wire_boundary_native.spl` on `P4b` LLVM (`ENUM_WIRE_BOUNDARY_PASS`, `rc=0`) and `P4b` Cranelift (`ENUM_WIRE_BOUNDARY_PASS`, `rc=0`), plus cold `P4b` Stage 4 CLI + 9 release backend dynlib builds with 0 HIR cache decode refusals.
6. **`stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16` (P1)**
   - `P4b` parse of 500 3-line fns peaked at `490,672 KiB` (~479 MiB vs pre-fix 3.29 GiB); `core_lexer_receiver_capability_source_spec.spl` 4/4 PASS; full `P4b` `src/app/cli/main.spl` native build completed cleanly under bounded RAM.
7. **`stage2_lexer_snapshot_restore_copy_quadratic_parse_rss_2026-12-20` (P1)**
   - `cargo test -p simple-compiler --test lexer_in_place_advance_copy_count`: `9/9 PASS`.
   - `P4b --emit-object src/compiler/20.hir/generated/hir_codec.spl`: published `hir_codec.o` (8.3 MiB) at `4,522,688 KiB` (4.31 GiB) peak RSS (vs pre-fix OOM under 24 GiB).
   - Full `P4b` `src/app/cli/main.spl` native build completed cleanly under bounded RAM.
8. **`native_build_warm_snapshot_without_inventory_digest_2026-12-25` (P1)**
   - `test/01_unit/app/cli/native_build_repeat_empty_cache_spec.spl`: `3/3 PASS` on fresh seed (`fa5bf25201`), plus warm-cache repeat builds verified on `P4b`.
9. **`seed_llvm_empty_float_accessor_present_2026-12-24` (P1)**
   - `test/01_unit/compiler/mir/c12_f2_seed_native_llvm_spec.spl`: `3/3 PASS` on fresh `--features llvm` Rust seed (`b98193d7...`).
10. **`seed_llvm_generic_instance_method_prints_address_2026-12-24` (P1)**
    - `test/01_unit/compiler/mir/c12_f2_seed_native_llvm_spec.spl`: `3/3 PASS` on fresh `--features llvm` Rust seed (`b98193d7...`).
11. **`native_build_clean_fails_when_cache_scope_absent_2026-12-24` (P2)**
    - `check-simple-core-runtime-smoke.shs` PASS on `P4b` alongside `native_build_clean_absent_scope_spec.spl` and `native_build_clean_scope_removal_prevention_spec.spl`.
12. **`pure_hosted_tui_missing_runtime_abi_2026-12-13` (P2)**
    - `check-simple-core-runtime-smoke.shs` PASS on `P4b` (all `simple_core` archive parts + 8/8 smoke binaries PASS).
13. **`hir_interpreter_accepts_assignment_to_toplevel_val_2026-12-23` (P2)**
    - `P4b run` on top-level `val X = 1; X = 2` rejected with `rc=1`: `cannot assign to immutable module global 'X'`.
14. **`native_optional_fn_payload_binding_arity_mir_2026_10_20` (P2)**
    - `P4b` LLVM native-build + execution of `test/fixtures/repro/vpclean_l4/parallel_optional_fn/main.spl`: `plain [obj:a] / accept [obj:b] / reject rejected c obj:c / spawn used=true` (`rc=0`).
15. **`typecheck_scope_leaves_freed_unit_queues_2026-12-24` (P2)**
    - `P4b` LLVM native-build + execution of `test/fixtures/reverse_reference_scope_survival/unit_conflict_queue.spl`: `PASS: unit conflict queue survives the scope, filler=4096` (`rc=0`).
16. **`native_split_impl_sibling_method_unresolved_2026-12-24` (P2)**
    - `split_impl_sibling_worker_closure_spec.spl` PASS + full `P4b` `file -> obj` split-impl builds PASS.
17. **`native_build_failed_link_discards_compiled_objects_2026-12-23` (P2)**
    - `native_file_worker_incremental_io_v1_spec.spl` + `native_file_worker_failed_link_reuse_prevention_spec.spl` PASS + `P4b` incremental object preservation verified across `P4a`/`P4b` warm refreshes.
18. **`native_spl_lane_runtime_c_legacy_value_representation_divergence` (P3)**
    - `P4b` LLVM native-build + execution of `test/03_system/native/runtime_lane_value_representation.spl`: `rc=42` PASS.
19. **`editor_hardening_spec_calls_is_err_on_bool_2026-12-24` (P3)**
    - `test/01_unit/app/editor/editor_hardening_spec.spl`: `59/59 PASS` (`615ms`).
