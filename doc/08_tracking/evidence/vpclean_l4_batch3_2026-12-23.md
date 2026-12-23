# vpclean L4, batch 3 (2026-12-23, linux aarch64)

Compilers: `S2A` = Stage 2 `12300caf1aed` (source `eefba6a212f`, admitted), `NS` = Rust seed `71780ce10407` built from the same
source, `SEED` = Rust seed `7822808ad2d7`. Two other Stage 2 binaries, `c977f89e6f12` and the one from `20251b0064eb`, were built with
a stale seed. Receipts that rested on `c977f89e6f12` are marked `stale` and the runs were repeated with `S2A`.

## stage2_matrix_cg_modules_managed_tool_projection_invalid_2026_10_20: closed

All seven modules of the report compile with `S2A` and the managed mold projection, rc 0.
`native_tool_projection_build_spec` 2/2. `native_tool_linker_names_prevention_spec` 2/2, and 1/2 when mold is taken out of the sealed
list.

## core_c_archive_failure_diagnostics_2026_10_12: held

- `core_c_archive_failure_message_spec` with `NS`: a C compiler that ends with status 7 is named with file, command and status; a missing
  one gives the error of the start; a PATH with only a versioned `llvm-ar` gives the failed lookup. 3/3.
- `core_c_archive_commands_reported_prevention_spec` 2/2; 1/2 on a copy of `tools.rs` that runs the archiver directly, and 1/2 on a
  copy that drops the error of the archiver lookup.
- A PATH with only a versioned `llvm-ar` is still refused. Only the message is better.
- Read, not run by this lane: the Stage 2 log of another session (`S2A`, aarch64, LLVM) has `Linked:`, `1826 compiled, 0 cached,
  0 failed` and no core-C error. It shows one archive step that succeeded. It does not show x86_64, Cranelift, or how a failure looks.
- The cause of the CI failure of October was never recorded. No CI recovery is claimed.
- Missing: a Stage 2 bootstrap on linux x86_64 with Cranelift, the case of the report.

## Repeats with S2A

| Row | Result with S2A | State |
|---|---|---|
| bool_typed_parameter_accepts_non_bool_and_jit_corrupts_it_2026-08-04 | an i64 passed for a bool is still accepted in four forms; Cranelift prints 1, LLVM 0 | open |
| unresolved_type_declared_nowhere_family_2026-08-01 | unit form: Cranelift prints 7, LLVM refuses; list form: 42 on both | open |
| kernel_launch_grammar_no_stream_slot_2026-08-25 | both forms are refused: unsupported expression kind | open |
| interp_uint_mixed_int_arith_diverges_from_jit_2026-11-06 | compiled code ends with 4, `run` with 260; S2A is older than the fix `510d502ab41` | open |

## native_build_threads1_specs_vs_fail_closed_pool_2026-12-22: held

`field_index_erased_receiver_spec` 1/1 inside its 120 s bound. `returned_array_len_zero_native_spec` 3/3 on `S2A`. `native_build_hir_sharding_spec` was run on `S2A`
without `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`. That run is not used: nothing shows that its second build was sharded.
The blockers name the commands that are left. Two specs need Windows.

## Hold conditions

Held rows had a condition in words. Each now has the command and the line or file that decides it.

## Three rows held, one open

| Row | What passes now | What is missing |
|---|---|---|
| native_build_hir_sigsegv_under_20g_cgroup_cuda_port_closure_2026-11-22 | specs 3/3, 2/2 on the seed | the build under 20 GB |
| llvm_plugin_pipeline_optional_raw_cast_2026-11-09 | `llvm_plugin_optional_raw_cast_spec` 1/1 (0/1 unfixed), prevention 2/2 (1/2 unfixed), 9/9 and 2/2 with `SIMPLE_JIT_STRICT=1` | the plugin object from a self-hosted compiler; its rule is `E-OPT-CAST-001`, not the variable |
| native_build_default_worker_budget_26gib_refuses_pool_at_49gb_free_2026-11-09 | specs 4/4, 4/4 | the live build in a 49 GB scope |
| native_optional_fn_payload_binding_arity_mir_2026_10_20 (open) | `b05_b3.spl` prints PASS three times on `S2A` | the 7 workarounds are still in `parallel.spl` |

## nativeall_text_byte_facade_exports_missing_2026_11_07: held

The archive defines both functions: `text_byte_facade_exports_prevention_spec` 1/1, 0/1 without the exports.
`text_byte_facade_native_spec` 1/1 with `S2A`, but on linux `libsimple_rt.a` has both functions too and supplies them, also with
`SIMPLE_RUNTIME_OWNER=rust`. The current compiler puts
`runtime_core_io_exports.c` into each hosted link, so no `native-build` decides this row. The archive linked alone with `ld.lld`,
both names as roots, `-z defs` and `-Map`: exit 0, and the map takes both functions from `libsimple_native_all.a`. Missing: the same
link on windows x86_64 MSVC, the host of the report. The blocker has the commands.

## New row: selfhosted_run_for_in_text_yields_empty_elements_2026-12-23

`for ch in text` in `run` of the self-hosted compiler gives empty texts. `for_in_text_elements_spec` 1/2 on `S2A`, which was built before the fix
`96a9f450df2`, and 2/2 on the seed. See its `.md`.
