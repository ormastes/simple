# `native-build --threads 1` in specs vs the fail-closed per-file worker pool (2026-12-22)

- **Status:** verification_pending (2026-12-23): 2 of 36 changed specs and the refusal policy pass on linux aarch64; the `env_set` specs, the 120 s bound, the sharding byte comparison and Windows are open. Evidence: `doc/08_tracking/evidence/vpclean_l4_2026-12-23.md`
- **Host:** aarch64-linux. **Tree:** `release/1.0.0` @ `d1e6b8052f9`.
- **Binary:** s2tip Rust seed `bootstrap/simple`, 225253920 B, built 2026-12-20 12:17.

## Reproduction

The entry is a two-line `fn main(): print "hi"` under `test/`. Off-checkout entries are refused earlier by `SCV-E-ADMISSION source-inventory-scope-unsupported`.

```
env SIMPLE_BOOTSTRAP=1 <seed> native-build --source <dir> --entry <dir>/hello.spl \
    --entry-closure --threads 1 -o <dir>/hello.bin
```

- **As written:** exit 1 after 133 s, with this message:
  `error: per-file worker pool refused (hir_workers=1 mir_workers=0, need >= 2): only 1 worker was requested (--threads / SIMPLE_NATIVE_BUILD_THREADS). No fallback to the two-pass or in-process whole-program build; set SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 for the explicit single-process build.`
- **Same command plus `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`:** exit 0 in 277 s. The binary prints `hi`.

## The refusal is intentional, not a defect

- The refusal comes from `file_worker_pool_refusal_v1` (`src/app/cli/file_worker_pool_refusal.spl:483`). When `threads <= 1`, it adds the cause "only N worker was requested".
- `src/app/cli/native_build_main.spl:3869` says: "Fail closed: a refused pool is an error, never a two-pass or in-process fallback."
- The memory-only serial degrade, `file_worker_pool_serial_memory_admits_v1`, says: "An explicit HIR opt-out or a serial request is never overridden".
- The message is pinned by `test/01_unit/compiler/driver/native_build_pool_refusal_spec.spl:37` and `test/01_unit/app/cli/file_worker_pool_address_space_spec.spl:70`.
- `native_backend_spec_compile_killed_wall_timeout_macos_2026-10-30` already called the same conflict an owner decision. That one is on the test-runner side: `native_test_compile_threads("")` returns 1.

## Conflict

Many specs still call `native-build ... --threads 1`, and none of them set an admission escape. Every such nested build is refused deterministically, after the roughly 130–160 s seed driver prelude.

The list below is a **static match**, not a measurement. It covers 36 `*_spec.spl` files that:
- contain `native-build` and a process call;
- pass `--threads 1`, `--threads=1`, `"--threads", "1"` or `SIMPLE_NATIVE_BUILD_THREADS=1`;
- do not set `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` or `SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY`.

Only `field_index_erased_receiver_spec` was measured, in row `hir_unit_specs_hang_over_300s_2026-11-06`.

- `test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl`
- `test/01_unit/compiler/mir/`, 15 specs:
  - `native_rc_level3_{bytes_read,bytes,enum_box,gaps,option_text,struct_temp,tuple,tuple_xmod}_spec.spl`
  - `native_rc_level3_spec.spl`
  - `native_rc_{release,retain,runtime}_spec.spl`
  - `native_text_array_release_spec.spl`
  - `returned_array_len_zero_native_spec.spl`
  - `returned_struct_array_native_spec.spl`
- `test/01_unit/compiler/backend/`:
  - `backend_aot_error_message_full_text_native_spec.spl`
  - `glob_private_fn_unmangled_extern_native_spec.spl`
  - `text_predicate_argument_shapes_native_spec.spl`
- `test/01_unit/compiler/native/native_untyped_if_match_value_join_spec.spl`
- `test/01_unit/lib/scv/compile_{snapshot,source_inventory}_reclamation_spec.spl`
- `test/02_integration/compiler/driver/native_build_{hir_sharding,no_cache_closure_transport}_spec.spl`
- `test/02_integration/compiler/hir/inferred_return_diagnostic_cli_spec.spl`
- `test/02_integration/runtime/pure_simple_windows_argv_exit_provider_spec.spl`
- `test/03_system/app/compiler/feature/library_unit_native_ownership_spec.spl`
- `test/03_system/check/windows_release_1_0_0_native_verification_acceptance_spec.spl`
- `test/03_system/compiler/`:
  - `coverage_retained_parse_owner_spec.spl`
  - `enum_f64_payload_precision_spec.spl`
  - `f32_max_spec.spl`
  - `incremental/object_reuse_driver_spec.spl`
  - `native_reexport_enum_array_spec.spl`
  - `prescan_symbolkind_hir_native_spec.spl`
  - `unresolved_import_override_spec.spl`
- `test/03_system/os/port/disk_image_native_spec.spl`

Some of these specs may expect a failure, or may run only on another OS. Check each one before changing it.

## Changing the thread count alone does not make the specs pass

`field_index_erased_receiver_spec` bounds its nested build at 120 s, and the seed's prelude already takes longer than that. `--threads 2` (278 s) and the whole-program escape (277 s) both build correctly, but both still exceed the bound. Making the spec green on the seed also needs a larger bound or a native (Stage 2/3) compiler.

## Recommendation for the owner

Prefer the **spec-side** fix and keep the fail-closed policy. A silent in-process fallback is exactly what the policy forbids.

Spec-side options:
- Set `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` next to `--threads 1`. This is the explicit single-process build, it was verified above, and `test/02_integration/compiler/hir/untyped_if_result_subject_cli_spec.spl:32` already does it.
- Or pass `--threads 2`, which uses the per-file pool and needs at least about 2 × 9 GB of free memory.
- Or set `SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1`, an explicit one-worker pool admission. This is read by `native_file_worker_single_unit_low_memory_admitted_v1` in `src/compiler/80.driver/driver_build/native_file_worker_v1.spl:200`. It was not measured here.

The policy-side alternative is to treat an explicit `--threads 1` as an admitted one-worker pool, which would reuse the same admission. That would change the two pinned refusal specs, and it would also change the test runner's default `native_test_compile_threads("") = 1` path. The owner has to decide that.

## Spec-Side Fix Applied (2026-12-22)

Owner selected the spec-side fix (`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`), preserving the fail-closed per-file worker pool policy (`src/app/cli/file_worker_pool_refusal.spl` and `src/app/cli/native_build_main.spl` untouched).

- **Updated specs:** `36 / 36` listed specs updated; re-running the static matcher across `test/**/*_spec.spl` yields `0` remaining subprocess `native-build --threads 1` specs without `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`.
- **Intentional pool-refusal exceptions:** `0` among the 36 listed specs (none of the 36 test `"per-file worker pool refused"`; the two refusal specs `test/01_unit/compiler/driver/native_build_pool_refusal_spec.spl` and `test/01_unit/app/cli/file_worker_pool_address_space_spec.spl` were left untouched and verified green: `20/20` PASS and `17/17` PASS).
- **Multi-worker / sharding scoping:**
  - `test/02_integration/compiler/driver/native_build_hir_sharding_spec.spl`: `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` is set only when `threads == "1"` (the unsharded `--threads 1` control build `plain.bin`) and unset for `threads == "2"` so the 2-worker HIR sharding example stays unperturbed. Flagged caveat: example 2 asserts byte-identity (`file_read(sharded.bin) == file_read(plain.bin)`) between a 2-worker sharded build and the single-process whole-program build, which requires live Stage-2/3 native compiler verification.
  - `test/02_integration/compiler/driver/native_build_no_cache_closure_transport_spec.spl`: `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` is scoped strictly inside example 1 (`--threads 1`, restored via `env_restore(saved)`), leaving example 2 (`--threads 2` grouped closure transport) untouched.
- **Windows-safe environment injection:** Windows and cross-platform specs (`pure_simple_windows_argv_exit_provider_spec.spl`, `windows_release_1_0_0_native_verification_acceptance_spec.spl`, `native_reexport_enum_array_spec.spl`, `returned_array_len_zero_native_spec.spl`, `backend_aot_error_message_full_text_native_spec.spl`, `glob_private_fn_unmangled_extern_native_spec.spl`, `text_predicate_argument_shapes_native_spec.spl`, `coverage_retained_parse_owner_spec.spl`) use in-process `env_set`/`env_set_process` with `env_remove_process`/`env_unset` restoration rather than `/usr/bin/env`.
- **Remaining caveats (`verification_pending`):**
  1. Nested `native-build` execution under `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` on the Rust bootstrap seed takes ~277 s, exceeding the 120 s per-build bound in specs such as `field_index_erased_receiver_spec.spl` and `inferred_return_diagnostic_cli_spec.spl`; end-to-end green execution requires an admitted native Stage-2/3 compiler (`SIMPLE_BIN` / `SIMPLE_BINARY` / `SIMPLE_NATIVE_COMPILER`).
  2. Windows-only live execution in `pure_simple_windows_argv_exit_provider_spec.spl` and `windows_release_1_0_0_native_verification_acceptance_spec.spl` requires verification on a Windows host with an admitted Windows native binary.
